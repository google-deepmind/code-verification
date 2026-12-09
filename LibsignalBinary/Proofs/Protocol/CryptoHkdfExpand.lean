/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CryptoHmacInit -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.AEAD.HMACDefs
public import LibsignalBinary.Specifications.CryptoGames.AEAD.HKDFDefs
import LibsignalBinary.Proofs.Protocol.CryptoHkdf1
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Loop
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.ProtoHkdfExpandMultiDecomp

/-!
# `GenericHkdf<Hmac<Sha256>>::expand_multi_info` Proof (`Protocol.CryptoHkdfExpand`)

Proves `AbiCallOk` for `DefsSpecsHkdf.hkdfExpandMultiInfoSpec` (`hkdfExpandMultiInfoAtom`, `P127`,
`305` insns, `1 ≤ okmLen ≤ 8160`) via `ProofLib.VDec` (`GeneratedLean.VDec.ProtoHkdfExpandMultiDecomp`)
in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Entails Dfrac AbiCallOk CodeAtomLoaded
  bupd_mono bupd_frame_r bupd_intro
  ptsTo ptsToU8 ptsToU64 ptsToUninit
  ptsTo_nil ptsTo_append ptsToUninit_add ptsToUninit_zero
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_sepConj_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memsetUninitSpec)
open CryptoGames.HMAC (ShaState sha256IV chunks64 hmacWith)
open CryptoGames.HKDF (hkdfBlocks hkdfExpand)
open CryptoGames.LibsignalSession (ShaCompress)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolCryptoCtx sha256CompressSym)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (shaStateBytes sha256CompressBlocksCallSpec)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (hkdfExpandMultiInfoAtom hkdfExpandMultiInfoSpec)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (
  hmacIpadBlock hmacOpadBlock hmacSha256Bytes hmacSha256Bytes_length
  HmacSha256At HmacSha256Own hmacBytes_split hmacOwn_intro
  hmacFinalizeFixedAtom hmacFinalizeFixedSpecGen hmac_finalize_fixed_atom_ok_gen
  shaStateBytes_length hmacWith_length hmacIpadBlock_length hmacOpadBlock_length
  chunks64_of_length_lt bv_lsr6_eq bv_and_mod64_eq bv_and_align64_eq
  ptsTo_demote_eq ptsTo_merge_at
)
open LibsignalBinary.Proofs.Protocol.CryptoHkdf1 (
  hkdfBlocks_flatten_length hkdfBlocks_getLastD_succ hkdfBlocks_getLastD_length
  hkdfBlocks_step_flatten hkdfExpand_last_chunk hkdfExpand_le32
  hmacSha256Bytes_stream32_lt32 hmacSha256Bytes_stream32_ge32
  merge_hmac_parts7
)
open VDec.IR (
  AllocaId BlockId CalleeEnv IRFn IRFnOkAlloca AllocaBaseOk IRReaches Op Val
  wpOps wpOps_step wpOps_call0 wpOps_call1 wpOps_load64 wpOps_loadPair64_at
  wpOps_store64 wpOps_store8 wpOps_store8_uninit_at
  wpOps_storeQ_uninit_at wpOps_storePairQ_uninit_at allocasUninit envGet
)
open VDec.Lift (
  abiCallSpec abiCallPost calleeEnvOfList calleeAbiEnv_3 calleeEntryOk_abi calleeEntryOk_abi_atom
  irFnOkAlloca_abi4 liftFnAtom_abi_sound_withMaxCalleeStack_alloca sepPure_frame_intro
)
open GeneratedLean.VDec.ProtoHkdfExpandMultiDecomp (
  protoHkdfExpandMultiMachCFG protoHkdfExpandMultiHints protoHkdfExpandMultiIR
  protoHkdfExpandMulti_decompiled protoHkdfExpandMulti_all64
  protoHkdfExpandMulti_ir_0 protoHkdfExpandMulti_ir_1 protoHkdfExpandMulti_ir_2
  protoHkdfExpandMulti_ir_3 protoHkdfExpandMulti_ir_5 protoHkdfExpandMulti_ir_6
  protoHkdfExpandMulti_ir_7 protoHkdfExpandMulti_ir_8 protoHkdfExpandMulti_ir_9
  protoHkdfExpandMulti_ir_10 protoHkdfExpandMulti_ir_11 protoHkdfExpandMulti_ir_12
  protoHkdfExpandMulti_ir_13 protoHkdfExpandMulti_ir_14 protoHkdfExpandMulti_ir_15
  protoHkdfExpandMulti_ir_16 protoHkdfExpandMulti_ir_17 protoHkdfExpandMulti_ir_18
  protoHkdfExpandMulti_ir_19 protoHkdfExpandMulti_ir_21 protoHkdfExpandMulti_ir_22
  protoHkdfExpandMulti_ir_23 protoHkdfExpandMulti_ir_24 protoHkdfExpandMulti_ir_25
)

attribute [local simp]
  shaStateBytes_length hmacWith_length hmacIpadBlock_length hmacOpadBlock_length

/-! ## 1. Slice-Load, Framing, & Layout Helpers -/

private theorem ptsTo_focus_slice (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (off len : Nat) (h : off + len ≤ bs.length) (hbs : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs =
      (ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len) ∗
        (ptsTo base dq (bs.take off) ∗
          ptsTo (base + BitVec.ofNat 64 (off + len)) dq (bs.drop (off + len)))) := by
  have hsp : bs = bs.take off ++ (bs.drop off).take len ++ bs.drop (off + len) := by
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hl1 : (bs.take off).length = off := List.length_take_of_le (by omega)
  have hl2 : ((bs.drop off).take len).length = len := by simp; omega
  have hl12 : (bs.take off ++ (bs.drop off).take len).length = off + len := by
    rw [List.length_append, hl1, hl2]
  conv => lhs; rw [hsp]
  rw [ptsTo_append (by rw [hl12, List.length_drop]; omega), hl12,
      ptsTo_append (by rw [hl1, hl2]; omega), hl1]; sep_perm

private theorem wpOps_sub {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {ops : List Op} {env : List Val} {P A B R : SepProp} {k : List Val → SepProp → Prop}
    (hpull : P ⊢ A ∗ R) (hsub : A ⊢ B) (hnext : wpOps callees ab ops env (B ∗ R) k) :
    wpOps callees ab ops env P k :=
  wpOps.conseq (Entails.trans hpull (sepConj_mono_left _ hsub)) hnext

private theorem wpOps_bupd_sub {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {ops : List Op} {env : List Val} {P A B R : SepProp} {k : List Val → SepProp → Prop}
    (hpull : P ⊢ A ∗ R) (hsub : A ⊢ |==> B) (hnext : wpOps callees ab ops env (B ∗ R) k) :
    wpOps callees ab ops env P k :=
  wpOps.conseq (Entails.trans hpull (Entails.trans (sepConj_mono_left _ hsub) (bupd_frame_r _ _)))
    (wpOps.bupd hnext)

private theorem ir_bupd_sub {fn : IRFn} {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp} {b : BlockId} {args : List Val} {P A B R : SepProp}
    (hpull : P ⊢ A ∗ R) (hsub : A ⊢ |==> B)
    (hnext : IRReaches fn callees ab post b args (B ∗ R) (tailPost := tailPost)) :
    IRReaches fn callees ab post b args P (tailPost := tailPost) :=
  IRReaches.bupd (Entails.trans hpull (Entails.trans (sepConj_mono_left _ hsub) (bupd_frame_r _ _))) hnext

private theorem wpOps_loadQ_slice {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {addrIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat}
    {k : List Val → SepProp → Prop}
    (hoff : off + 16 ≤ bs.length) (hbs : bs.length ≤ 2 ^ 64)
    (hent : P ⊢ ptsTo base dq bs ∗ R) (haddr : (envGet env addrIdx).as64 = base + BitVec.ofNat 64 off)
    (hnext : wpOps callees ab rest (.v128 (word128OfBytesLE ((bs.drop off).take 16) 0) :: env)
      (ptsTo base dq bs ∗ R) k) :
    wpOps callees ab (.loadQ addrIdx :: rest) env P k := by
  have hf := ptsTo_focus_slice base dq bs off 16 hoff hbs
  refine wpOps.conseq hent (wpOps_step ⟨dq, (bs.drop off).take 16,
    (ptsTo base dq (bs.take off) ∗ ptsTo (base + BitVec.ofNat 64 (off + 16)) dq (bs.drop (off + 16))) ∗ R,
    by simp; omega, by rw [haddr, hf]; sep_perm, wpOps.conseq (by rw [haddr, hf]; sep_perm) hnext⟩)

private theorem wpOps_loadPairQ_slice {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {addrIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat}
    {k : List Val → SepProp → Prop}
    (hoff : off + 32 ≤ bs.length) (hbs : bs.length ≤ 2 ^ 64)
    (hent : P ⊢ ptsTo base dq bs ∗ R) (haddr : (envGet env addrIdx).as64 = base + BitVec.ofNat 64 off)
    (hnext : wpOps callees ab rest
      (.v128 (word128OfBytesLE ((bs.drop (off + 16)).take 16) 0) ::
        .v128 (word128OfBytesLE ((bs.drop off).take 16) 0) :: env)
      (ptsTo base dq bs ∗ R) k) :
    wpOps callees ab (.loadPairQ addrIdx :: rest) env P k := by
  have hf := ptsTo_focus_slice base dq bs off 32 hoff hbs
  have hsp32 : (bs.drop off).take 32 = (bs.drop off).take 16 ++ (bs.drop (off + 16)).take 16 := by
    have h1 : ((bs.drop off).take 32).take 16 = (bs.drop off).take 16 := by rw [List.take_take]; simp
    have h2 : ((bs.drop off).take 32).drop 16 = (bs.drop (off + 16)).take 16 := by
      rw [List.drop_take, List.drop_drop, Nat.add_comm]
    rw [← h1, ← h2, List.take_append_drop]
  have hp32 : ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take 32) =
      (ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take 16) ∗
        ptsTo ((base + BitVec.ofNat 64 off) + 16#64) dq ((bs.drop (off + 16)).take 16)) := by
    rw [hsp32, ptsTo_append (by simp; omega), show ((bs.drop off).take 16).length = 16 by simp; omega]
  refine wpOps.conseq hent (wpOps_step ⟨dq, (bs.drop off).take 16, (bs.drop (off + 16)).take 16,
    (ptsTo base dq (bs.take off) ∗ ptsTo (base + BitVec.ofNat 64 (off + 32)) dq (bs.drop (off + 32))) ∗ R,
    by simp; omega, by simp; omega, by rw [haddr, hf, hp32]; sep_perm,
    wpOps.conseq (by rw [haddr, hf, hp32]; sep_perm) hnext⟩)

private theorem wpOps_load64_slice_val {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {addrIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {v : BitVec 64}
    {k : List Val → SepProp → Prop}
    (hoff : off + 8 ≤ bs.length) (hbs : bs.length ≤ 2 ^ 64) (hslice : (bs.drop off).take 8 = leBytes64 v)
    (hent : P ⊢ ptsTo base dq bs ∗ R) (haddr : (envGet env addrIdx).as64 = base + BitVec.ofNat 64 off)
    (hnext : wpOps callees ab rest (.i64 v :: env) (ptsTo base dq bs ∗ R) k) :
    wpOps callees ab (.load .X64 false true addrIdx :: rest) env P k := by
  have hf := ptsTo_focus_slice base dq bs off 8 hoff hbs; rw [hslice] at hf
  refine wpOps.conseq hent (wpOps_step ⟨dq, leBytes64 v,
    (ptsTo base dq (bs.take off) ∗ ptsTo (base + BitVec.ofNat 64 (off + 8)) dq (bs.drop (off + 8))) ∗ R,
    by simp [AtomSep.Pure.leBytes64_length], by rw [haddr, hf]; sep_perm, ?_⟩)
  rw [show VDec.IR.decodeLoadVal .X64 false true (leBytes64 v) = .i64 v by
    simp [VDec.IR.decodeLoadVal, AtomSep.Pure.word64OfBytesLE_leBytes64]]
  exact wpOps.conseq (by rw [haddr, hf]; sep_perm) hnext

private theorem wpOps_load8_slice {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {addrIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat}
    {k : List Val → SepProp → Prop}
    (hoff : off < bs.length) (hbs : bs.length ≤ 2 ^ 64)
    (hent : P ⊢ ptsTo base dq bs ∗ R) (haddr : (envGet env addrIdx).as64 = base + BitVec.ofNat 64 off)
    (hnext : wpOps callees ab rest (.i32 (bs[off].zeroExtend 32) :: env) (ptsTo base dq bs ∗ R) k) :
    wpOps callees ab (.load .B8 false false addrIdx :: rest) env P k := by
  have hf := ptsTo_focus_slice base dq bs off 1 (by omega) hbs
  have htk : (bs.drop off).take 1 = [bs[off]] := by rw [List.drop_eq_getElem_cons hoff]; rfl
  rw [htk] at hf
  refine wpOps.conseq hent (wpOps_step ⟨dq, [bs[off]],
    (ptsTo base dq (bs.take off) ∗ ptsTo (base + BitVec.ofNat 64 (off + 1)) dq (bs.drop (off + 1))) ∗ R,
    rfl, by rw [haddr, hf]; sep_perm, wpOps.conseq (by rw [haddr, hf]; sep_perm) hnext⟩)

private theorem wpOps_load8_u8 {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {addrIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {addr : BitVec 64} {dq : Dfrac} {b : BitVec 8} {k : List Val → SepProp → Prop}
    (haddr : (envGet env addrIdx).as64 = addr) (hent : P ⊢ ptsToU8 addr dq b ∗ R)
    (hnext : wpOps callees ab rest (.i32 (b.zeroExtend 32) :: env) (ptsToU8 addr dq b ∗ R) k) :
    wpOps callees ab (.load .B8 false false addrIdx :: rest) env P k :=
  wpOps.conseq hent (wpOps_step ⟨dq, [b], R, rfl, by rw [haddr]; exact Entails.rfl, by rw [haddr]; exact hnext⟩)

private theorem wpOps_store64_uninit_at {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {addrIdx valIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {addr newV : BitVec 64} {k : List Val → SepProp → Prop}
    (haddr : (envGet env addrIdx).as64 = addr) (hval : (envGet env valIdx).as64 = newV)
    (hent : P ⊢ ptsToUninit addr 8 ∗ R)
    (hnext : wpOps callees ab rest env (ptsToU64 addr .full newV ∗ R) k) :
    wpOps callees ab (.store .X64 addrIdx valIdx :: rest) env P k :=
  wpOps.conseq hent (wpOps_step ⟨R, Or.inl (by rw [haddr]; exact Entails.rfl),
    by dsimp only [VDec.IR.encodeStoreVal]; rw [haddr, hval]; exact hnext⟩)

private theorem wpOps_storePairQ_full_at {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {addrIdx v1Idx v2Idx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {addr : BitVec 64} {oldBs : List (BitVec 8)} {new1 new2 : BitVec 128}
    {k : List Val → SepProp → Prop}
    (haddr : (envGet env addrIdx).as64 = addr)
    (hv1 : (envGet env v1Idx).as128 = new1) (hv2 : (envGet env v2Idx).as128 = new2)
    (hlen : oldBs.length = 32) (hent : P ⊢ ptsTo addr .full oldBs ∗ R)
    (hnext : wpOps callees ab rest env
      (ptsTo addr .full (leBytes128 new1) ∗ ptsTo (addr + 16#64) .full (leBytes128 new2) ∗ R) k) :
    wpOps callees ab (.storePairQ addrIdx v1Idx v2Idx :: rest) env P k :=
  wpOps.conseq hent (wpOps_step ⟨R,
    by rw [haddr]; exact Entails.trans (sepConj_mono_left _ (ptsTo_demote_eq addr oldBs hlen)) (bupd_frame_r _ _),
    by rw [haddr, hv1, hv2]; exact hnext⟩)

private theorem leBytes128_chunk {bs : List (BitVec 8)} {off : Nat} (h : off + 16 ≤ bs.length) :
    leBytes128 (word128OfBytesLE ((bs.drop off).take 16) 0) = (bs.drop off).take 16 := by
  have hl : ((bs.drop off).take 16).length = 16 := by simp; omega
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]; simp [hl]

private theorem drop_take_drop_take (bs : List (BitVec 8)) (a b c d : Nat) (h : b + c ≤ d) :
    (((bs.drop a).take d).drop b).take c = (bs.drop (a + b)).take c := by
  rw [List.drop_take, List.take_take, List.drop_drop, Nat.add_comm a b, min_eq_left (by omega)]

private theorem ptsTo_merge_32_leBytes (dst : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 32) :
    (ptsTo dst .full (leBytes128 (word128OfBytesLE ((bs.drop 0).take 16) 0)) ∗
      ptsTo (dst + 16#64) .full (leBytes128 (word128OfBytesLE ((bs.drop (0 + 16)).take 16) 0))) =
    ptsTo dst .full bs := by
  rw [leBytes128_chunk (by omega), leBytes128_chunk (by omega),
      ptsTo_merge_at dst .full _ _ 16 (by simp; omega) (by simp; omega)]
  congr 1; simp only [Nat.zero_add, List.drop_zero]
  have h1 : bs.take 16 ++ (bs.drop 16).take 16 = bs.take 32 := by
    have ha : (bs.take 32).take 16 = bs.take 16 := by rw [List.take_take]; simp
    have hb : (bs.take 32).drop 16 = (bs.drop 16).take 16 := by rw [List.drop_take]
    rw [← ha, ← hb, List.take_append_drop]
  rw [h1, List.take_of_length_le (by omega)]

private theorem ptsTo_merge_144_leBytes (dst : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 144) :
    (ptsTo dst .full (leBytes128 (word128OfBytesLE ((bs.drop 0).take 16) 0)) ∗
      ptsTo (dst + 16#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 16).take 16) 0)) ∗
      ptsTo (dst + 32#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 32).take 16) 0)) ∗
      ptsTo (dst + 48#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 48).take 16) 0)) ∗
      ptsTo (dst + 64#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 64).take 16) 0)) ∗
      ptsTo (dst + 80#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 80).take 16) 0)) ∗
      ptsTo (dst + 96#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 96).take 16) 0)) ∗
      ptsTo (dst + 112#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 112).take 16) 0)) ∗
      ptsTo (dst + 128#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 128).take 16) 0))) =
    ptsTo dst .full bs := by
  simp only [leBytes128_chunk (by omega : 0 + 16 ≤ bs.length), leBytes128_chunk (by omega : 16 + 16 ≤ bs.length),
    leBytes128_chunk (by omega : 32 + 16 ≤ bs.length), leBytes128_chunk (by omega : 48 + 16 ≤ bs.length),
    leBytes128_chunk (by omega : 64 + 16 ≤ bs.length), leBytes128_chunk (by omega : 80 + 16 ≤ bs.length),
    leBytes128_chunk (by omega : 96 + 16 ≤ bs.length), leBytes128_chunk (by omega : 112 + 16 ≤ bs.length),
    leBytes128_chunk (by omega : 128 + 16 ≤ bs.length)]
  have hm := fun (k : Nat) (hk : k + 16 ≤ 144) =>
    ptsTo_merge_at dst .full (bs.take k) ((bs.drop k).take 16) k (List.length_take_of_le (by omega)) (by simp; omega)
  have hcat : ∀ k, k + 16 ≤ 144 → bs.take k ++ (bs.drop k).take 16 = bs.take (k + 16) := fun k hk => by
    have h1 : (bs.take (k + 16)).take k = bs.take k := by rw [List.take_take]; simp
    have h2 : (bs.take (k + 16)).drop k = (bs.drop k).take 16 := by rw [List.drop_take]; simp
    rw [← h1, ← h2, List.take_append_drop]
  rw [show (bs.drop 0).take 16 = bs.take 16 by simp]
  rw [← sepConj_assoc, hm 16 (by decide), hcat 16 (by decide), ← sepConj_assoc, hm 32 (by decide), hcat 32 (by decide),
      ← sepConj_assoc, hm 48 (by decide), hcat 48 (by decide), ← sepConj_assoc, hm 64 (by decide), hcat 64 (by decide),
      ← sepConj_assoc, hm 80 (by decide), hcat 80 (by decide), ← sepConj_assoc, hm 96 (by decide), hcat 96 (by decide),
      ← sepConj_assoc, hm 112 (by decide), hcat 112 (by decide), hm 128 (by decide), hcat 128 (by decide),
      List.take_of_length_le (by omega)]

private theorem ptsTo_merge_tail40 (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 144) :
    (ptsTo p .full ((bs.drop 104).take 16) ∗ ptsTo (p + 16#64) .full ((bs.drop 120).take 16) ∗
      ptsTo (p + 32#64) .full ((bs.drop 136).take 8)) =
    ptsTo p .full ((bs.drop 104).take 40) := by
  have h1 : (bs.drop 104).take 32 = (bs.drop 104).take 16 ++ (bs.drop 120).take 16 := by
    rw [← show ((bs.drop 104).take 32).take 16 = (bs.drop 104).take 16 by rw [List.take_take]; simp,
        ← show ((bs.drop 104).take 32).drop 16 = (bs.drop 120).take 16 by rw [List.drop_take, List.drop_drop],
        List.take_append_drop]
  have h2 : (bs.drop 104).take 40 = (bs.drop 104).take 32 ++ (bs.drop 136).take 8 := by
    rw [← show ((bs.drop 104).take 40).take 32 = (bs.drop 104).take 32 by rw [List.take_take]; simp,
        ← show ((bs.drop 104).take 40).drop 32 = (bs.drop 136).take 8 by rw [List.drop_take, List.drop_drop],
        List.take_append_drop]
  rw [← sepConj_assoc, ptsTo_merge_at p .full _ _ 16 (by simp; omega) (by simp; omega), ← h1,
      ptsTo_merge_at p .full _ _ 32 (by simp; omega) (by simp; omega), ← h2]

private theorem ptsTo_merge_tail48 (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 144) :
    (ptsTo p .full ((bs.drop 96).take 8) ∗ ptsTo (p + 8#64) .full ((bs.drop 104).take 40)) =
    ptsTo p .full ((bs.drop 96).take 48) := by
  have h1 : (bs.drop 96).take 48 = (bs.drop 96).take 8 ++ (bs.drop 104).take 40 := by
    rw [← show ((bs.drop 96).take 48).take 8 = (bs.drop 96).take 8 by rw [List.take_take]; simp,
        ← show ((bs.drop 96).take 48).drop 8 = (bs.drop 104).take 40 by rw [List.drop_take, List.drop_drop],
        List.take_append_drop]
  rw [ptsTo_merge_at p .full _ _ 8 (by simp; omega) (by simp; omega), ← h1]

private theorem bs0_u64_96 (F : ShaCompress) (prk bufPad0 : List (BitVec 8)) (hpad0 : bufPad0.length = 63) :
    ((hmacSha256Bytes F prk [] bufPad0).drop 96).take 8 = leBytes64 1#64 := by
  unfold hmacSha256Bytes; dsimp only
  simp only [List.length_nil, Nat.zero_div, Nat.zero_mod, Nat.mul_zero, List.drop_nil, List.nil_append, List.append_assoc]
  rw [List.drop_append, hpad0, List.drop_eq_nil_of_le (by omega), List.nil_append,
      List.drop_append, List.length_singleton, show ([0#8] : List (BitVec 8)).drop (96 - 63) = [] from rfl,
      List.nil_append, List.drop_append, shaStateBytes_length, List.drop_eq_nil_of_le (by simp)]
  simp [List.take_append_of_le_length (show 8 ≤ (leBytes64 1#64).length by simp [AtomSep.Pure.leBytes64_length]),
    List.take_of_length_le (show (leBytes64 1#64).length ≤ 8 by simp [AtomSep.Pure.leBytes64_length])]

private theorem bs0_u64_136 (F : ShaCompress) (prk bufPad0 : List (BitVec 8)) (hpad0 : bufPad0.length = 63) :
    ((hmacSha256Bytes F prk [] bufPad0).drop 136).take 8 = leBytes64 1#64 := by
  unfold hmacSha256Bytes; dsimp only
  simp only [List.length_nil, Nat.zero_div, Nat.zero_mod, Nat.mul_zero, List.drop_nil, List.nil_append, List.append_assoc]
  rw [List.drop_append, hpad0, List.drop_eq_nil_of_le (by omega), List.nil_append,
      List.drop_append, List.length_singleton, show ([0#8] : List (BitVec 8)).drop (136 - 63) = [] from rfl,
      List.nil_append, List.drop_append, shaStateBytes_length, List.drop_eq_nil_of_le (by simp),
      List.nil_append, List.drop_append, AtomSep.Pure.leBytes64_length,
      List.drop_eq_nil_of_le (by simp [AtomSep.Pure.leBytes64_length]),
      List.nil_append, List.drop_append, shaStateBytes_length, List.drop_eq_nil_of_le (by simp)]
  simp [AtomSep.Pure.leBytes64_length]

private theorem bs0_byte_63 (F : ShaCompress) (prk bufPad0 : List (BitVec 8)) (hpad0 : bufPad0.length = 63) :
    (((hmacSha256Bytes F prk [] bufPad0).drop 48).take 16)[15]'(by
      have := hmacSha256Bytes_length F prk [] bufPad0 (by simpa using hpad0); simp; omega) = 0#8 := by
  simp only [hmacSha256Bytes, List.length_nil, Nat.zero_div, Nat.zero_mod, Nat.mul_zero,
    List.drop_nil, List.nil_append, List.getElem_take, List.getElem_drop, List.append_assoc]
  rw [List.getElem_append_right (by omega)]; simp [hpad0]

private theorem demote_take_at (base : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
    (hn : n ≤ bs.length) (hbs : bs.length ≤ 2 ^ 64) :
    ptsTo base .full bs ⊢ |==> (ptsToUninit base n ∗ ptsTo (base + BitVec.ofNat 64 n) .full (bs.drop n)) := by
  conv_lhs =>
    rw [← List.take_append_drop n bs,
        ptsTo_append (by rw [List.length_take_of_le hn, List.length_drop]; omega), List.length_take_of_le hn]
  exact Entails.trans (sepConj_mono (ptsTo_demote_eq base _ (List.length_take_of_le hn)) Entails.rfl) (bupd_frame_r _ _)

private theorem ptsTo_split_at (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (n : Nat)
    (hn : n ≤ bs.length) (hbs : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs = (ptsTo base dq (bs.take n) ∗ ptsTo (base + BitVec.ofNat 64 n) dq (bs.drop n)) := by
  conv_lhs =>
    rw [← List.take_append_drop n bs,
        ptsTo_append (by rw [List.length_take_of_le hn, List.length_drop]; omega), List.length_take_of_le hn]

private theorem csel_min32 {n : Nat} (hn : n ≤ 8160) :
    (if ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 n) 32#64) = true
     then BitVec.ofNat 64 n else BitVec.zeroExtend 64 32#32) = BitVec.ofNat 64 (min n 32) := by
  rw [VDec.IR.conditionHolds_CC_subPState_toNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), show (32#64 : BitVec 64).toNat = 32 from rfl]
  by_cases hlt : n < 32
  · simp [hlt, Nat.min_eq_left (Nat.le_of_lt hlt)]
  · simp [hlt, Nat.min_eq_right (Nat.le_of_not_lt hlt)]

private theorem alloca368_facts {ab : AllocaId → BitVec 64} (hab : AllocaBaseOk [368] ab) :
    (ab 0).toNat % 4 = 0 ∧ (ab 0).toNat + 368 < 2 ^ 64 ∧
      ∀ k, k ≤ 368 → (ab 0 + BitVec.ofNat 64 k).toNat = (ab 0).toNat + k ∧
        (k % 4 = 0 → (ab 0 + BitVec.ofNat 64 k).toNat % 4 = 0) := by
  obtain ⟨_, hal8, hva⟩ := hab 0 368 rfl
  have h264 : (ab 0).toNat + 368 < 2 ^ 64 := Nat.lt_of_le_of_lt hva (by unfold Arm64.USER_VA_LIMIT; decide)
  refine ⟨by omega, h264, fun k hk => ?_⟩
  have hadd : (ab 0 + BitVec.ofNat 64 k).toNat = (ab 0).toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  exact ⟨hadd, fun _ => by omega⟩

private theorem ptsToUninit_split5 (p : BitVec 64) :
    ptsToUninit p 144 =
      (ptsToUninit p 32 ∗ ptsToUninit (p + 32#64) 32 ∗ ptsToUninit (p + 64#64) 32 ∗
        ptsToUninit (p + 96#64) 32 ∗ ptsToUninit (p + 128#64) 16) := by
  rw [show (144 : Nat) = 32 + (32 + (32 + (32 + 16))) from rfl,
      ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]

private theorem ptsToUninit_split_ir0_work (p : BitVec 64) :
    ptsToUninit p 144 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 32 ∗ ptsToUninit (p + 48#64) 32 ∗
        ptsToUninit (p + 80#64) 16 ∗ ptsToUninit (p + 96#64) 16 ∗ ptsToUninit (p + 112#64) 32) := by
  rw [show (144 : Nat) = 16 + (32 + (32 + (16 + (16 + 32)))) from rfl,
      ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide),
      ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]

private theorem ptsToUninit_split_ir12_dst (p : BitVec 64) :
    ptsToUninit p 144 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 32 ∗ ptsToUninit (p + 48#64) 32 ∗
        ptsToUninit (p + 80#64) 16 ∗ ptsToUninit (p + 96#64) 32 ∗ ptsToUninit (p + 128#64) 16) := by
  rw [show (144 : Nat) = 16 + (32 + (32 + (16 + (32 + 16)))) from rfl,
      ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide),
      ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]

private theorem ptsToUninit_split_scratch (p : BitVec 64) :
    ptsToUninit p 144 =
      (ptsToUninit p 32 ∗ ptsToUninit (p + 32#64) 8 ∗ ptsToUninit (p + 40#64) 16 ∗
        ptsToUninit (p + 56#64) 16 ∗ ptsToUninit (p + 72#64) 8 ∗ ptsToUninit (p + 80#64) 64) := by
  rw [show (144 : Nat) = 32 + (8 + (16 + (16 + (8 + 64)))) from rfl,
      ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide),
      ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]

private theorem demote_scratch_208 (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 144) :
    (ptsTo p .full ((bs.drop 64).take 16) ∗ ptsTo (p + 16#64) .full ((bs.drop 80).take 16) ∗
      ptsTo (p + 32#64) .full ((bs.drop 96).take 48) ∗ ptsToUninit (p + 80#64) 64) ⊢
    |==> ptsToUninit p 144 := by
  have h1 := ptsTo_demote_eq p ((bs.drop 64).take 16) (n := 16) (by simp; omega)
  have h2 := ptsTo_demote_eq (p + 16#64) ((bs.drop 80).take 16) (n := 16) (by simp; omega)
  have h3 := ptsTo_demote_eq (p + 32#64) ((bs.drop 96).take 48) (n := 48) (by simp; omega)
  refine Entails.trans (sepConj_mono h1 (sepConj_mono h2 (sepConj_mono h3 (bupd_intro _)))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (AtomSep.bupd_sepConj _ _))) ?_
  refine Entails.trans (sepConj_mono_right _ (AtomSep.bupd_sepConj _ _)) ?_
  refine Entails.trans (AtomSep.bupd_sepConj _ _) (bupd_mono (Entails.of_eq ?_))
  rw [show (144 : Nat) = 16 + (16 + (48 + 64)) from rfl,
      ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]

private theorem demote_byte_208 (p : BitVec 64) (b : BitVec 8) :
    (ptsTo p .full [b] ∗ ptsToUninit (p + 1#64) 143) ⊢ |==> ptsToUninit p 144 := by
  refine Entails.trans (sepConj_mono_left _ (ptsTo_demote_eq p [b] (n := 1) rfl)) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono (Entails.of_eq ?_))
  rw [show (144 : Nat) = 1 + 143 from rfl, ptsToUninit_add (by decide)]

/-! ## 2. Callee Environment, Call Wrappers, & IR Tactics -/

private def hkdfExpandCallees (pl : LinkPlacement) (F : ShaCompress) (shaInv : SepProp) : CalleeEnv :=
  calleeEnvOfList pl protoHkdfExpandMultiMachCFG.symSigs [
    fun s => ∃ stPtr blkPtr dqBlk st n bs,
      s = abiCallSpec 3 0 (sha256CompressBlocksCallSpec F 4096 shaInv stPtr blkPtr dqBlk st n bs),
    fun s => ∃ dq srcBs, s = abiCallSpec 3 1 (memcpyUninitSpec dq srcBs),
    fun s => ∃ outPtr selfPtr key streamed,
      s = abiCallSpec 2 1 (hmacFinalizeFixedSpecGen F shaInv outPtr selfPtr key streamed 4096)
  ]

private theorem hkdfExpandCallees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (F : ShaCompress) (shaInv : SepProp)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hsha256 : ∀ stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 shaInv stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    VDec.Lift.CalleeAbiEnv onExit hkdfExpandMultiInfoAtom pl ctx 4624 protoHkdfExpandMultiMachCFG.symSigs
      (hkdfExpandCallees pl F shaInv) := by
  have hcodeFin : ctx ⊢ CodeAtomLoaded hmacFinalizeFixedAtom pl :=
    Entails.trans hcrypto (by unfold ProtocolCryptoCtx; sep_cancel)
  refine calleeAbiEnv_3 ?_ ?_ ?_
  · refine calleeEntryOk_abi (symName := sha256CompressSym) rfl (fun r _ _ _ => hven _ _) ?_
    rintro _ ⟨stPtr, blkPtr, dqBlk, st, n, bs, rfl⟩
    exact ⟨_, rfl, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [sha256CompressBlocksCallSpec]; omega,
      hsha256 stPtr blkPtr dqBlk st n bs⟩
  · refine calleeEntryOk_abi (symName := "memcpy") rfl (fun r _ _ _ => hven _ _) ?_
    rintro _ ⟨dq, srcBs, rfl⟩
    exact ⟨_, rfl, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [memcpyUninitSpec]; omega, hmemcpy dq srcBs⟩
  · refine calleeEntryOk_abi_atom (calleeId := hmacFinalizeFixedAtom.id) rfl (fun r _ _ _ => hven _ _) ?_
    rintro _ ⟨outPtr, selfPtr, key, streamed, rfl⟩
    exact ⟨_, rfl, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [hmacFinalizeFixedSpecGen]; omega,
      hmac_finalize_fixed_atom_ok_gen F shaInv outPtr selfPtr key streamed 4096
        hcodeFin (hven _ _) (hven _ _) (hven _ _) (hven _ _) hsha256 hmemset⟩

private theorem wpOps_call_sha256 {pl : LinkPlacement} {F : ShaCompress} {shaInv : SepProp}
    {ab : AllocaId → BitVec 64} {a0 a1 a2 : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {stPtr blkPtr : BitVec 64} {dqBlk : Dfrac} {st : ShaState} {n : Nat} {bs : List (BitVec 8)}
    {k : List Val → SepProp → Prop}
    (hst : envGet env a0 = .i64 stPtr) (hblk : envGet env a1 = .i64 blkPtr)
    (hn : envGet env a2 = .i64 (BitVec.ofNat 64 n))
    (hcond : 1 ≤ n ∧ n < 2 ^ 58 ∧ bs.length = 64 * n ∧ stPtr.toNat % 4 = 0 ∧
      stPtr.toNat + 32 ≤ 2 ^ 64 ∧ blkPtr.toNat + bs.length ≤ 2 ^ 64)
    (hpull : P ⊢ (shaInv ∗ ptsTo stPtr .full (shaStateBytes st) ∗ ptsTo blkPtr dqBlk bs) ∗ R)
    (hnext : wpOps (hkdfExpandCallees pl F shaInv) ab rest env
      (shaInv ∗ ptsTo stPtr .full (shaStateBytes ((chunks64 bs).foldl F st)) ∗ ptsTo blkPtr dqBlk bs ∗ R) k) :
    wpOps (hkdfExpandCallees pl F shaInv) ab (.call 0 [a0, a1, a2] 0 :: rest) env P k := by
  refine wpOps_call0 (spec := abiCallSpec 3 0 (sha256CompressBlocksCallSpec F 4096 shaInv stPtr blkPtr dqBlk st n bs))
    (R := R) (by dsimp [hkdfExpandCallees, calleeEnvOfList, VDec.Lift.calleePredAt]; exact ⟨_, _, _, _, _, _, rfl⟩) ?_ ?_
  · refine Entails.trans hpull ?_; dsimp only [VDec.IR.envGetList, List.map]; rw [hst, hblk, hn]
    ir_abi_simp; dsimp only [sha256CompressBlocksCallSpec]
    exact sepPure_frame_intro ⟨rfl, rfl, rfl, hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2.1, hcond.2.2.2.2.2⟩ (by sep_perm)
  · refine wpOps.conseq ?_ hnext; dsimp only [VDec.IR.envGetList, List.map]; rw [hst, hblk, hn]
    ir_abi_simp; dsimp only [sha256CompressBlocksCallSpec]; sep_perm

private theorem wpOps_call_memcpy {pl : LinkPlacement} {F : ShaCompress} {shaInv : SepProp}
    {ab : AllocaId → BitVec 64} {a0 a1 a2 : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {dq : Dfrac} {srcBs : List (BitVec 8)} {dst src lenBv : BitVec 64} {n : Nat} {k : List Val → SepProp → Prop}
    (hdst : envGet env a0 = .i64 dst) (hsrc : envGet env a1 = .i64 src)
    (hlenBv : envGet env a2 = .i64 lenBv) (hlen : lenBv.toNat = n)
    (hcond : srcBs.length = n ∧ dst.toNat + n ≤ 2 ^ 64 ∧ src.toNat + n ≤ 2 ^ 64)
    (hpull : P ⊢ (ptsToUninit dst n ∗ ptsTo src dq srcBs) ∗ R)
    (hnext : ∀ r : BitVec 64, wpOps (hkdfExpandCallees pl F shaInv) ab rest (.i64 r :: env)
      (ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ R) k) :
    wpOps (hkdfExpandCallees pl F shaInv) ab (.call 1 [a0, a1, a2] 1 :: rest) env P k := by
  refine wpOps_call1 (spec := abiCallSpec 3 1 (memcpyUninitSpec dq srcBs)) (R := R)
    (by dsimp [hkdfExpandCallees, calleeEnvOfList, VDec.Lift.calleePredAt]; exact ⟨_, _, rfl⟩) ?_ fun r => ?_
  · refine Entails.trans hpull ?_; dsimp only [VDec.IR.envGetList, List.map]; rw [hdst, hsrc, hlenBv]
    ir_abi_simp; dsimp only [memcpyUninitSpec]; rw [hlen]; exact sepPure_frame_intro hcond (by sep_perm)
  · refine wpOps.conseq ?_ (hnext r); dsimp only [VDec.IR.envGetList, List.map]; rw [hdst, hsrc, hlenBv]
    ir_abi_simp; dsimp only [memcpyUninitSpec]; sep_cancel

private theorem wpOps_call_hmacFin {pl : LinkPlacement} {F : ShaCompress} {shaInv : SepProp}
    {ab : AllocaId → BitVec 64} {a0 a1 : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {outPtr selfPtr : BitVec 64} {key streamed : List (BitVec 8)} {k : List Val → SepProp → Prop}
    (hout : envGet env a0 = .i64 outPtr) (hself : envGet env a1 = .i64 selfPtr)
    (hcond : outPtr.toNat + 32 ≤ 2 ^ 64 ∧ 1 + streamed.length / 64 < 2 ^ 55)
    (hpull : P ⊢ (ptsToUninit outPtr 32 ∗ HmacSha256Own F selfPtr key streamed ∗ shaInv) ∗ R)
    (hnext : ∀ r : BitVec 64, wpOps (hkdfExpandCallees pl F shaInv) ab rest (.i64 r :: env)
      (ptsTo outPtr .full (hmacWith F key streamed) ∗ ptsToUninit selfPtr 144 ∗ shaInv ∗ R) k) :
    wpOps (hkdfExpandCallees pl F shaInv) ab (.call 2 [a0, a1] 1 :: rest) env P k := by
  refine wpOps_call1 (spec := abiCallSpec 2 1 (hmacFinalizeFixedSpecGen F shaInv outPtr selfPtr key streamed 4096))
    (R := R) (by dsimp [hkdfExpandCallees, calleeEnvOfList, VDec.Lift.calleePredAt]; exact ⟨_, _, _, _, rfl⟩) ?_ fun r => ?_
  · refine Entails.trans hpull ?_; dsimp only [VDec.IR.envGetList, List.map]; rw [hout, hself]
    ir_abi_simp; dsimp only [hmacFinalizeFixedSpecGen]; exact sepPure_frame_intro ⟨rfl, rfl, hcond.1, hcond.2⟩ (by sep_perm)
  · refine wpOps.conseq ?_ (hnext r); dsimp only [VDec.IR.envGetList, List.map]; rw [hout, hself]
    ir_abi_simp; dsimp only [hmacFinalizeFixedSpecGen]; sep_perm

local macro "exp_blk" : tactic =>
  `(tactic| (
    refine IRReaches.step rfl ?_
    dsimp only [VDec.IR.wpBlock, List.reverse, List.reverseAux, List.append,
      protoHkdfExpandMulti_ir_0, protoHkdfExpandMulti_ir_1, protoHkdfExpandMulti_ir_2,
      protoHkdfExpandMulti_ir_3, protoHkdfExpandMulti_ir_5, protoHkdfExpandMulti_ir_6,
      protoHkdfExpandMulti_ir_7, protoHkdfExpandMulti_ir_8, protoHkdfExpandMulti_ir_9,
      protoHkdfExpandMulti_ir_10, protoHkdfExpandMulti_ir_11, protoHkdfExpandMulti_ir_12,
      protoHkdfExpandMulti_ir_13, protoHkdfExpandMulti_ir_14, protoHkdfExpandMulti_ir_15,
      protoHkdfExpandMulti_ir_16, protoHkdfExpandMulti_ir_17, protoHkdfExpandMulti_ir_18,
      protoHkdfExpandMulti_ir_19, protoHkdfExpandMulti_ir_21, protoHkdfExpandMulti_ir_22,
      protoHkdfExpandMulti_ir_23, protoHkdfExpandMulti_ir_24, protoHkdfExpandMulti_ir_25]
    ir_pure))

/-- Shared immutable caller-context resource framed across the entire function. -/
private abbrev ExpandCallerFrame (F : ShaCompress) (hkdfPtr infoCellPtr infoPtr : BitVec 64)
    (dqHkdf dqCell dqInfo : Dfrac) (prk info bufPad0 : List (BitVec 8)) : SepProp :=
  ptsTo hkdfPtr dqHkdf (hmacSha256Bytes F prk [] bufPad0) ∗
  ptsToU64 infoCellPtr dqCell infoPtr ∗
  ptsToU64 (infoCellPtr + 8#64) dqCell (BitVec.ofNat 64 info.length) ∗
  ptsTo infoPtr dqInfo info

local macro "exp_pull" : tactic =>
  `(tactic| ((try dsimp only [ExpandCallerFrame]); ir_pull_frame))

local macro "exp_loadQ" bs:term "," off:term : tactic =>
  `(tactic| (
    refine wpOps_loadQ_slice (bs := $bs) (off := $off) (by omega) (by omega)
      (by exp_pull) (by simp [envGet, BitVec.add_assoc]; try rfl) ?_
    ir_pure))

local macro "exp_loadPQ" bs:term "," off:term : tactic =>
  `(tactic| (
    refine wpOps_loadPairQ_slice (bs := $bs) (off := $off) (by omega) (by omega)
      (by exp_pull) (by simp [envGet, BitVec.add_assoc]; try rfl) ?_
    ir_pure))

local macro "exp_storeQ" addr:term : tactic =>
  `(tactic| (
    refine wpOps_storeQ_uninit_at (addr := $addr) (by simp [envGet, BitVec.add_assoc]; try rfl) rfl
      (by ir_pull_frame) ?_
    ir_pure))

local macro "exp_storePQ" addr:term : tactic =>
  `(tactic| (
    refine wpOps_storePairQ_uninit_at (addr := $addr) (by simp [envGet, BitVec.add_assoc]; try rfl) rfl rfl
      (by ir_pull_frame) ?_
    ir_pure))

private abbrev ExpandIRPost (F : ShaCompress) (shaInv : SepProp)
    (hkdfPtr infoCellPtr infoPtr okmPtr : BitVec 64) (dqHkdf dqCell dqInfo : Dfrac)
    (prk info : List (BitVec 8)) (okmLen : Nat) (args : List Val) (ab : AllocaId → BitVec 64) :
    List Val → SepProp :=
  fun rv =>
    abiCallPost (hkdfExpandMultiInfoSpec F shaInv hkdfPtr infoCellPtr infoPtr okmPtr
      dqHkdf dqCell dqInfo prk info okmLen) args 1 rv ∗
      allocasUninit ab protoHkdfExpandMultiIR.allocas 0

private theorem expand_ir25_ret {pl : LinkPlacement} (F : ShaCompress) (shaInv : SepProp)
    (hkdfPtr infoCellPtr infoPtr okmPtr retV : BitVec 64) (dqHkdf dqCell dqInfo : Dfrac)
    (prk info bufPad0 prev : List (BitVec 8)) (okmLen : Nat) {args : List Val}
    (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}
    (hhkdfAl : hkdfPtr.toNat % 4 = 0) (hhkdfNw : hkdfPtr.toNat + 144 ≤ 2 ^ 64)
    (hpad0 : bufPad0.length = 63) (hprev : prev.length = 32) :
    IRReaches protoHkdfExpandMultiIR (hkdfExpandCallees pl F shaInv) ab
      (ExpandIRPost F shaInv hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info okmLen args ab)
      25 [.i64 retV]
      (ExpandCallerFrame F hkdfPtr infoCellPtr infoPtr dqHkdf dqCell dqInfo prk info bufPad0 ∗
        ptsTo okmPtr .full (hkdfExpand F prk info okmLen) ∗ shaInv ∗
        ptsTo (ab 0) .full prev ∗ ptsToUninit (ab 0 + 32#64) 144 ∗ ptsToUninit (ab 0 + 176#64) 32 ∗
        ptsToUninit (ab 0 + 208#64) 144 ∗ ptsToUninit (ab 0 + 352#64) 16) (tailPost := tailPost) := by
  have hrecl : (ptsTo (ab 0) .full prev ∗ ptsToUninit (ab 0 + 32#64) 144 ∗ ptsToUninit (ab 0 + 176#64) 32 ∗
      ptsToUninit (ab 0 + 208#64) 144 ∗ ptsToUninit (ab 0 + 352#64) 16) ⊢ |==> ptsToUninit (ab 0) 368 := by
    refine Entails.trans (sepConj_mono_left _ (ptsTo_demote_eq (ab 0) prev hprev))
      (Entails.trans (bupd_frame_r _ _) (bupd_mono (Entails.of_eq ?_)))
    rw [show (368 : Nat) = 32 + (144 + (32 + (144 + 16))) from rfl,
        ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
    simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
  have hhkdf : ptsTo hkdfPtr dqHkdf (hmacSha256Bytes F prk [] bufPad0) ⊢ HmacSha256At F hkdfPtr dqHkdf prk [] := by
    dsimp only [HmacSha256At]
    refine Entails.trans ?_ (AtomSep.sepExists_intro _ bufPad0)
    exact AtomSep.pure_sepConj_intro_left ⟨hhkdfAl, hhkdfNw, by simp [hpad0]⟩ Entails.rfl
  refine ir_bupd_sub (A := ptsTo (ab 0) .full prev ∗ ptsToUninit (ab 0 + 32#64) 144 ∗
      ptsToUninit (ab 0 + 176#64) 32 ∗ ptsToUninit (ab 0 + 208#64) 144 ∗ ptsToUninit (ab 0 + 352#64) 16)
    (by ir_pull_frame) hrecl ?_
  exp_blk; ir_ret
  simp only [ExpandIRPost, abiCallPost, hkdfExpandMultiInfoSpec, protoHkdfExpandMultiIR,
    allocasUninit, AtomSep.sepConj_emp, ExpandCallerFrame]
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo hkdfPtr dqHkdf (hmacSha256Bytes F prk [] bufPad0) ∗ _) ?_
  exact Entails.trans (sepConj_mono_left _ hhkdf) (by sep_perm)

/-! ## 3. Multi-Block Loop (`ir_13`, `k ≥ 1`) -/

private abbrev LoopInv (F : ShaCompress) (shaInv : SepProp)
    (hkdfPtr infoCellPtr infoPtr okmPtr : BitVec 64) (dqHkdf dqCell dqInfo : Dfrac)
    (prk info bufPad0 : List (BitVec 8)) (ab : AllocaId → BitVec 64) (k remOkm : Nat) : SepProp :=
  ExpandCallerFrame F hkdfPtr infoCellPtr infoPtr dqHkdf dqCell dqInfo prk info bufPad0 ∗
  ptsTo okmPtr .full (hkdfBlocks F prk info k).flatten ∗
  ptsToUninit (okmPtr + BitVec.ofNat 64 (32 * k)) remOkm ∗ shaInv ∗
  ptsTo (ab 0) .full ((hkdfBlocks F prk info k).getLastD []) ∗
  ptsToUninit (ab 0 + 32#64) 144 ∗ ptsToUninit (ab 0 + 176#64) 32 ∗
  ptsToUninit (ab 0 + 208#64) 144 ∗ ptsToUninit (ab 0 + 352#64) 16

private theorem expand_loop_from_ir12 {pl : LinkPlacement} (F : ShaCompress) (shaInv : SepProp)
    (hkdfPtr infoCellPtr infoPtr okmPtr : BitVec 64) (dqHkdf dqCell dqInfo : Dfrac)
    (prk info bufPad0 padFin : List (BitVec 8)) (okmLen k remOkm : Nat) {args : List Val}
    (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}
    (hab : AllocaBaseOk [368] ab)
    (hhkdfAl : hkdfPtr.toNat % 4 = 0) (hhkdfNw : hkdfPtr.toNat + 144 ≤ 2 ^ 64)
    (hokmMax : okmLen ≤ 8160) (hokmNw : okmPtr.toNat + okmLen ≤ 2 ^ 64)
    (hinfoMax : info.length < 2 ^ 59) (hpad0 : bufPad0.length = 63)
    (hk1 : 1 ≤ k) (hrem1 : 1 ≤ remOkm) (hsum : 32 * k + remOkm = okmLen)
    (hih : ∀ k' rem', rem' < remOkm → 1 ≤ k' → 1 ≤ rem' → 32 * k' + rem' = okmLen →
      IRReaches protoHkdfExpandMultiIR (hkdfExpandCallees pl F shaInv) ab
        (ExpandIRPost F shaInv hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info okmLen args ab)
        13 [.i64 hkdfPtr, .i64 (BitVec.ofNat 64 rem'), .i64 64#64, .i64 infoCellPtr,
            .i64 (BitVec.ofNat 64 k'), .i64 (okmPtr + BitVec.ofNat 64 (32 * k'))]
        (LoopInv F shaInv hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info bufPad0 ab k' rem')
        (tailPost := tailPost))
    (hpadFin : padFin.length = 63 - (((hkdfBlocks F prk info k).getLastD []) ++ info ++ [BitVec.ofNat 8 (k + 1)]).length % 64)
    (oldPos : BitVec 8) :
    let msg := ((hkdfBlocks F prk info k).getLastD []) ++ info ++ [BitVec.ofNat 8 (k + 1)]
    let chunk := min remOkm 32
    IRReaches protoHkdfExpandMultiIR (hkdfExpandCallees pl F shaInv) ab
      (ExpandIRPost F shaInv hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info okmLen args ab)
      12 [.i64 (BitVec.ofNat 64 (msg.length % 64)), .i64 (okmPtr + BitVec.ofNat 64 (32 * k)),
          .i64 (BitVec.ofNat 64 chunk), .i64 (BitVec.ofNat 64 remOkm), .i64 (BitVec.ofNat 64 k),
          .i64 hkdfPtr, .i64 64#64, .i64 infoCellPtr]
      (ExpandCallerFrame F hkdfPtr infoCellPtr infoPtr dqHkdf dqCell dqInfo prk info bufPad0 ∗
        ptsTo okmPtr .full (hkdfBlocks F prk info k).flatten ∗
        ptsToUninit (okmPtr + BitVec.ofNat 64 (32 * k)) remOkm ∗ shaInv ∗
        ptsTo (ab 0) .full ((hkdfBlocks F prk info k).getLastD []) ∗
        ptsTo (ab 0 + 32#64) .full (msg.drop (64 * (msg.length / 64))) ∗
        ptsTo (ab 0 + 32#64 + BitVec.ofNat 64 (msg.length % 64)) .full padFin ∗
        ptsToU8 (ab 0 + 95#64) .full oldPos ∗
        ptsTo (ab 0 + 96#64) .full (shaStateBytes ((chunks64 (msg.take (64 * (msg.length / 64)))).foldl F
          (F sha256IV (hmacIpadBlock F prk)))) ∗
        ptsToU64 (ab 0 + 128#64) .full (BitVec.ofNat 64 (1 + msg.length / 64)) ∗
        ptsTo (ab 0 + 136#64) .full (shaStateBytes (F sha256IV (hmacOpadBlock F prk))) ∗
        ptsToU64 (ab 0 + 168#64) .full 1#64 ∗
        ptsToUninit (ab 0 + 176#64) 32 ∗ ptsToUninit (ab 0 + 208#64) 144 ∗ ptsToUninit (ab 0 + 352#64) 16)
      (tailPost := tailPost) := by
  dsimp only; obtain ⟨_, ha368, ha_k⟩ := alloca368_facts hab
  have h176_n := (ha_k 176 (by decide)).1; have h208_n := (ha_k 208 (by decide)).1
  have h208_a := (ha_k 208 (by decide)).2 (by decide)
  set msg := ((hkdfBlocks F prk info k).getLastD []) ++ info ++ [BitVec.ofNat 8 (k + 1)]
  set chunk := min remOkm 32; set bsFin := hmacSha256Bytes F prk msg padFin
  have hprevLen : ((hkdfBlocks F prk info k).getLastD []).length = 32 := hkdfBlocks_getLastD_length F prk info k hk1
  have hmsgLen : msg.length = 32 + info.length + 1 := by dsimp only [msg]; rw [List.length_append, List.length_append, hprevLen]; simp
  have hbsFin : bsFin.length = 144 := hmacSha256Bytes_length F prk msg padFin hpadFin
  have hmod64 : msg.length % 64 < 64 := Nat.mod_lt _ (by decide)
  have hremMsgLen : (msg.drop (64 * (msg.length / 64))).length = msg.length % 64 := by simp; omega
  have hmgFin := merge_hmac_parts7 (ab 0 + 32#64) (ab 0 + 32#64 + BitVec.ofNat 64 (msg.length % 64))
    (ab 0 + 95#64) (ab 0 + 96#64) (ab 0 + 128#64) (ab 0 + 136#64) (ab 0 + 168#64)
    (msg.drop (64 * (msg.length / 64))) padFin (BitVec.ofNat 8 (msg.length % 64))
    ((chunks64 (msg.take (64 * (msg.length / 64)))).foldl F (F sha256IV (hmacIpadBlock F prk)))
    (BitVec.ofNat 64 (1 + msg.length / 64)) (F sha256IV (hmacOpadBlock F prk)) bsFin
    (by rw [hremMsgLen]) (by omega)
    (by rw [AtomSep.atomAddr_add_off_add]) (by rw [AtomSep.atomAddr_add_off_add])
    (by rw [AtomSep.atomAddr_add_off_add]) (by rw [AtomSep.atomAddr_add_off_add])
    (by rw [AtomSep.atomAddr_add_off_add]) (by have := (ha_k 32 (by decide)).1; omega) rfl
  have hsp208 := ptsToUninit_split_ir12_dst (ab 0 + 208#64)
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hsp208
  exp_blk
  refine wpOps_store8 (oldB := oldPos) (by ir_pull_frame) ?_; ir_pure
  have htrPos : ((BitVec.ofNat 64 (msg.length % 64)).truncate 32).truncate 8 = BitVec.ofNat 8 (msg.length % 64) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
  refine wpOps_sub (A := ptsTo (ab 0 + 32#64) .full bsFin)
    (by rw [← hmgFin]; unfold ptsToU8; rw [htrPos]; ir_pull_frame) Entails.rfl ?_
  refine wpOps_sub (A := ptsToUninit (ab 0 + 208#64) 144) (by ir_pull_frame) (Entails.of_eq hsp208) ?_
  exp_loadQ bsFin, 80; exp_loadPQ bsFin, 96; exp_loadQ bsFin, 128; exp_storeQ (ab 0 + 288#64); exp_storePQ (ab 0 + 304#64)
  exp_loadPQ bsFin, 16; exp_storeQ (ab 0 + 336#64); exp_loadQ bsFin, 0; exp_storePQ (ab 0 + 224#64)
  exp_loadPQ bsFin, 48; exp_storeQ (ab 0 + 208#64); exp_storePQ (ab 0 + 256#64)
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
  have hm208 := ptsTo_merge_144_leBytes (ab 0 + 208#64) bsFin hbsFin
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hm208
  refine wpOps_bupd_sub (A := ptsTo (ab 0 + 208#64) .full bsFin) (by rw [← hm208]; ir_pull_frame)
    (hmacOwn_intro F (ab 0 + 208#64) prk msg padFin h208_a (by omega) hpadFin) ?_
  refine wpOps_call_hmacFin (outPtr := ab 0 + 176#64) (selfPtr := ab 0 + 208#64) (key := prk) (streamed := msg)
    (by simp [envGet]) (by simp [envGet]) ⟨by omega, by omega⟩ (by ir_pull_frame) fun _ => ?_; ir_pure
  set tNext := hmacWith F prk msg
  have htNext32 : tNext.length = 32 := hmacWith_length F prk msg
  have hchunkLe : chunk ≤ 32 := Nat.min_le_right _ _; have hchunkRem : chunk ≤ remOkm := Nat.min_le_left _ _
  have hcurNw : (okmPtr + BitVec.ofNat 64 (32 * k)).toNat + remOkm ≤ 2 ^ 64 := by
    have hadd : (okmPtr + BitVec.ofNat 64 (32 * k)).toNat = okmPtr.toNat + 32 * k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 32 * k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    rw [hadd]; omega
  have hspOkm : ptsToUninit (okmPtr + BitVec.ofNat 64 (32 * k)) remOkm =
      (ptsToUninit (okmPtr + BitVec.ofNat 64 (32 * k)) chunk ∗
        ptsToUninit (okmPtr + BitVec.ofNat 64 (32 * k + chunk)) (remOkm - chunk)) := by
    conv_lhs => rw [show remOkm = chunk + (remOkm - chunk) by omega, ptsToUninit_add (by omega), AtomSep.atomAddr_add_off_add]
  have hspT := ptsTo_split_at (ab 0 + 176#64) .full tNext chunk (by omega) (by omega)
  refine wpOps_call_memcpy (dst := okmPtr + BitVec.ofNat 64 (32 * k)) (src := ab 0 + 176#64)
    (srcBs := tNext.take chunk) (n := chunk) (by simp [envGet]) (by simp [envGet]) rfl
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]) ⟨by simp; omega, by omega, by omega⟩
    (by rw [hspOkm, hspT]; ir_pull_frame) fun r1 => ?_; ir_pure
  have hmOkm := ptsTo_merge_at okmPtr .full (hkdfBlocks F prk info k).flatten (tNext.take chunk) (32 * k)
    (hkdfBlocks_flatten_length F prk info k) (by simp; omega)
  refine wpOps_sub (A := ptsTo (ab 0 + 176#64) .full tNext) (by rw [hspT]; ir_pull_frame) Entails.rfl ?_
  refine wpOps_sub (A := ptsTo okmPtr .full ((hkdfBlocks F prk info k).flatten ++ tNext.take chunk))
    (by rw [← hmOkm]; ir_pull_frame) Entails.rfl ?_
  exp_loadPQ tNext, 0
  refine wpOps_storePairQ_full_at (addr := ab 0) (by simp [envGet]) rfl rfl hprevLen (by ir_pull_frame) ?_
  refine wpOps_sub (A := ptsTo (ab 0) .full tNext) (by rw [← ptsTo_merge_32_leBytes (ab 0) tNext htNext32]; ir_pull_frame) Entails.rfl ?_
  refine wpOps_bupd_sub (A := ptsTo (ab 0 + 32#64) .full bsFin) (by ir_pull_frame) (ptsTo_demote_eq _ bsFin hbsFin) ?_
  refine wpOps_bupd_sub (A := ptsTo (ab 0 + 176#64) .full tNext) (by ir_pull_frame) (ptsTo_demote_eq _ tNext htNext32) ?_
  ir_pure
  have hsubRem : BitVec.ofNat 64 remOkm - BitVec.ofNat 64 chunk = BitVec.ofNat 64 (remOkm - chunk) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, BitVec.toNat_ofNat]; omega)]
    simp [BitVec.toNat_ofNat]; omega
  rw [hsubRem]; ir_branch hdone
  · have hremEq : remOkm = chunk := by
      have ht := congrArg BitVec.toNat (beq_iff_eq.mp hdone)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; change remOkm - chunk = 0 at ht; omega
    have hlast := hkdfExpand_last_chunk F prk info k remOkm hrem1 (by omega); rw [hsum] at hlast
    refine IRReaches.conseq ?_ (expand_ir25_ret F shaInv hkdfPtr infoCellPtr infoPtr okmPtr r1
      dqHkdf dqCell dqInfo prk info bufPad0 tNext okmLen ab hhkdfAl hhkdfNw hpad0 htNext32)
    rw [show remOkm - chunk = 0 by omega, ptsToUninit_zero, ← hremEq]
    dsimp only [tNext, msg, ExpandCallerFrame]; rw [hlast]; sep_perm
  · have hremGt32 : 32 < remOkm := by
      have hne : remOkm - chunk ≠ 0 := fun hz => (beq_eq_false_iff_ne.mp hdone) (by rw [hz]); omega
    have hch32 : chunk = 32 := Nat.min_eq_right (by omega)
    rw [show BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat],
        hch32, show 32 * k + 32 = 32 * (k + 1) by omega]
    refine IRReaches.conseq ?_ (hih (k + 1) (remOkm - 32) (by omega) (by omega) (by omega) (by omega))
    dsimp only [LoopInv, ExpandCallerFrame]; rw [List.take_of_length_le (by omega : tNext.length ≤ 32)]
    dsimp only [tNext, msg]; rw [hkdfBlocks_step_flatten F prk info k, ← hkdfBlocks_getLastD_succ F prk info k]; sep_perm

private theorem expand_loop_from_ir22 {pl : LinkPlacement} (F : ShaCompress) (shaInv : SepProp)
    (hkdfPtr infoCellPtr infoPtr okmPtr : BitVec 64) (dqHkdf dqCell dqInfo : Dfrac)
    (prk info bufPad0 padMid : List (BitVec 8)) (okmLen k remOkm : Nat) {args : List Val}
    (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}
    (hab : AllocaBaseOk [368] ab)
    (hhkdfAl : hkdfPtr.toNat % 4 = 0) (hhkdfNw : hkdfPtr.toNat + 144 ≤ 2 ^ 64)
    (hokmMax : okmLen ≤ 8160) (hokmNw : okmPtr.toNat + okmLen ≤ 2 ^ 64)
    (hinfoMax : info.length < 2 ^ 59) (hpad0 : bufPad0.length = 63)
    (hk1 : 1 ≤ k) (hrem1 : 1 ≤ remOkm) (hsum : 32 * k + remOkm = okmLen)
    (hih : ∀ k' rem', rem' < remOkm → 1 ≤ k' → 1 ≤ rem' → 32 * k' + rem' = okmLen →
      IRReaches protoHkdfExpandMultiIR (hkdfExpandCallees pl F shaInv) ab
        (ExpandIRPost F shaInv hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info okmLen args ab)
        13 [.i64 hkdfPtr, .i64 (BitVec.ofNat 64 rem'), .i64 64#64, .i64 infoCellPtr,
            .i64 (BitVec.ofNat 64 k'), .i64 (okmPtr + BitVec.ofNat 64 (32 * k'))]
        (LoopInv F shaInv hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info bufPad0 ab k' rem')
        (tailPost := tailPost))
    (hpadMid : padMid.length = 63 - (((hkdfBlocks F prk info k).getLastD []) ++ info).length % 64) :
    let msg0 := ((hkdfBlocks F prk info k).getLastD []) ++ info
    let chunk := min remOkm 32
    IRReaches protoHkdfExpandMultiIR (hkdfExpandCallees pl F shaInv) ab
      (ExpandIRPost F shaInv hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info okmLen args ab)
      22 [.i64 (BitVec.ofNat 64 k), .i64 (okmPtr + BitVec.ofNat 64 (32 * k)),
          .i64 (BitVec.ofNat 64 chunk), .i64 (BitVec.ofNat 64 remOkm), .i64 hkdfPtr, .i64 infoCellPtr]
      (ExpandCallerFrame F hkdfPtr infoCellPtr infoPtr dqHkdf dqCell dqInfo prk info bufPad0 ∗
        ptsTo okmPtr .full (hkdfBlocks F prk info k).flatten ∗
        ptsToUninit (okmPtr + BitVec.ofNat 64 (32 * k)) remOkm ∗ shaInv ∗
        ptsTo (ab 0) .full ((hkdfBlocks F prk info k).getLastD []) ∗
        ptsTo (ab 0 + 32#64) .full (hmacSha256Bytes F prk msg0 padMid) ∗
        ptsToUninit (ab 0 + 176#64) 32 ∗ ptsToUninit (ab 0 + 208#64) 144 ∗ ptsToUninit (ab 0 + 352#64) 16)
      (tailPost := tailPost) := by
  dsimp only; obtain ⟨_, ha368, ha_k⟩ := alloca368_facts hab
  have h32_n := (ha_k 32 (by decide)).1; have h96_n := (ha_k 96 (by decide)).1
  have h96_a := (ha_k 96 (by decide)).2 (by decide); have h208_n := (ha_k 208 (by decide)).1
  have hkLt255 : k < 255 := by omega
  set msg0 := ((hkdfBlocks F prk info k).getLastD []) ++ info
  set pos := msg0.length % 64; set nblk := msg0.length / 64; set rem := msg0.drop (64 * nblk)
  have hpos64 : pos < 64 := Nat.mod_lt _ (by decide)
  have hremLen : rem.length = pos := by simp [rem, nblk, pos]; omega
  exp_blk; ir_branch_bv hk255
  · exfalso; have ht := congrArg BitVec.toNat (beq_iff_eq.mp hk255)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at ht; change k = 255 at ht; omega
  · exp_blk
    have hspMsg := hmacBytes_split F (ab 0 + 32#64) .full prk msg0 padMid (by omega) hpadMid
    rw [show (ab 0 + 32#64) + 63#64 = ab 0 + 95#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 32#64) + 64#64 = ab 0 + 96#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 32#64) + 96#64 = ab 0 + 128#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 32#64) + 104#64 = ab 0 + 136#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 32#64) + 136#64 = ab 0 + 168#64 by rw [BitVec.add_assoc]; rfl] at hspMsg
    have hsp208_1 : ptsToUninit (ab 0 + 208#64) 144 = (ptsToUninit (ab 0 + 208#64) 1 ∗ ptsToUninit (ab 0 + 209#64) 143) := by
      rw [show (144 : Nat) = 1 + 143 from rfl, ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add]
    refine wpOps_sub (A := ptsTo (ab 0 + 32#64) .full (hmacSha256Bytes F prk msg0 padMid)) (by ir_pull_frame)
      (Entails.of_eq hspMsg) ?_
    refine wpOps_sub (A := ptsToUninit (ab 0 + 208#64) 144) (by ir_pull_frame) (Entails.of_eq hsp208_1) ?_
    refine wpOps_load8_u8 (addr := ab 0 + 95#64) (by simp [envGet]) (by ir_pull_frame) ?_; ir_pure
    refine wpOps_store8_uninit_at (addr := ab 0 + 208#64) (newV := BitVec.ofNat 8 (k + 1))
      (by simp [envGet, BitVec.add_assoc])
      (by simp [envGet]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]) (by ir_pull_frame) ?_; ir_pure
    ir_branch_bv hpos63
    · have heq63 : pos = 63 := by
        have ht := congrArg BitVec.toNat (beq_iff_eq.mp hpos63)
        rw [BitVec.toNat_setWidth_of_le (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
        change pos = 63 at ht; exact ht
      have hpad0' : padMid = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hpos64E : BitVec.zeroExtend 64 ((BitVec.ofNat 8 pos).zeroExtend 32) = 63#64 := by rw [heq63]; rfl
      exp_blk
      refine wpOps_bupd_sub (A := ptsToU8 (ab 0 + 95#64) .full (BitVec.ofNat 8 pos)) (by ir_pull_frame)
        (by unfold ptsToU8; exact ptsTo_demote_eq (ab 0 + 95#64) _ (n := 1) rfl) ?_
      refine wpOps_call_memcpy (dst := ab 0 + 95#64) (src := ab 0 + 208#64) (lenBv := 1#64)
        (srcBs := [BitVec.ofNat 8 (k + 1)]) (n := 1)
        (by dsimp only [envGet]; rw [hpos64E, BitVec.add_assoc]; rfl) (by simp [envGet])
        (by dsimp only [envGet]; rw [hpos64E]; rfl) rfl
        ⟨rfl, by have := (ha_k 95 (by decide)).1; omega, by omega⟩
        (by unfold ptsToU8; ir_pull_frame) fun _ => ?_; ir_pure
      refine wpOps_load64 (v := BitVec.ofNat 64 (1 + nblk)) (by simp [envGet, BitVec.add_assoc]; ir_pull_frame) ?_; ir_pure
      refine wpOps_store64 (oldV := BitVec.ofNat 64 (1 + nblk)) (by simp [envGet, BitVec.add_assoc]; ir_pull_frame) ?_; ir_pure
      have hblk64 : (ptsTo (ab 0 + 32#64) .full rem ∗ ptsTo (ab 0 + 95#64) .full [BitVec.ofNat 8 (k + 1)]) =
          ptsTo (ab 0 + 32#64) .full (rem ++ [BitVec.ofNat 8 (k + 1)]) := by
        rw [show ab 0 + 95#64 = (ab 0 + 32#64) + 63#64 by rw [BitVec.add_assoc]; rfl]
        exact ptsTo_merge_at (ab 0 + 32#64) .full rem [BitVec.ofNat 8 (k + 1)] 63 (by omega) (by simp)
      refine wpOps_call_sha256 (stPtr := ab 0 + 96#64) (blkPtr := ab 0 + 32#64) (n := 1)
        (bs := rem ++ [BitVec.ofNat 8 (k + 1)]) (by simp [envGet]) (by simp [envGet]) rfl
        ⟨Nat.le_refl 1, by decide, by simp; omega, h96_a, by omega, by simp; omega⟩
        (by rw [← hblk64]; ir_pull_frame) ?_; ir_pure
      have hdiv1 : (msg0 ++ [BitVec.ofNat 8 (k + 1)]).length / 64 = nblk + 1 := by simp; omega
      have hmod1 : (msg0 ++ [BitVec.ofNat 8 (k + 1)]).length % 64 = 0 := by simp; omega
      have hpadR : rem.length = 63 - (msg0 ++ [BitVec.ofNat 8 (k + 1)]).length % 64 := by rw [hmod1]; omega
      have hdrop1 : (msg0 ++ [BitVec.ofNat 8 (k + 1)]).drop (64 * ((msg0 ++ [BitVec.ofNat 8 (k + 1)]).length / 64)) = [] := by
        rw [hdiv1]; exact List.drop_eq_nil_of_le (by simp; omega)
      have hst1 : (chunks64 ((msg0 ++ [BitVec.ofNat 8 (k + 1)]).take (64 * (nblk + 1)))).foldl F
          (F sha256IV (hmacIpadBlock F prk)) =
          (chunks64 (rem ++ [BitVec.ofNat 8 (k + 1)])).foldl F
            ((chunks64 (msg0.take (64 * nblk))).foldl F (F sha256IV (hmacIpadBlock F prk))) := by
        have hl : (msg0 ++ [BitVec.ofNat 8 (k + 1)]).length = 64 * (nblk + 1) := by simp; omega
        rw [show (msg0 ++ [BitVec.ofNat 8 (k + 1)]).take (64 * (nblk + 1)) = msg0.take (64 * nblk) ++ (rem ++ [BitVec.ofNat 8 (k + 1)]) by
          rw [← hl, List.take_length, ← List.append_assoc, List.take_append_drop],
          CryptoHmacInit.chunks64_append_of_dvd _ _ (by rw [List.length_take_of_le (by omega)]; omega), List.foldl_append]
      have hnblk1 : BitVec.ofNat 64 (1 + nblk) + 1#64 = BitVec.ofNat 64 (1 + (nblk + 1)) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
      rw [show BitVec.zeroExtend 64 0#32 = BitVec.ofNat 64 ((msg0 ++ [BitVec.ofNat 8 (k + 1)]).length % 64) by rw [hmod1]; rfl]
      refine ir_bupd_sub (A := ptsTo (ab 0 + 208#64) .full [BitVec.ofNat 8 (k + 1)] ∗ ptsToUninit (ab 0 + 209#64) 143)
        (by ir_pull_frame) (by
          rw [show ab 0 + 209#64 = (ab 0 + 208#64) + 1#64 by rw [AtomSep.atomAddr_add_off_add]]
          exact demote_byte_208 (ab 0 + 208#64) _) ?_
      refine IRReaches.conseq ?_ (expand_loop_from_ir12 F shaInv
        hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info bufPad0 rem okmLen k remOkm ab hab
        hhkdfAl hhkdfNw hokmMax hokmNw hinfoMax hpad0 hk1 hrem1 hsum hih hpadR (BitVec.ofNat 8 (k + 1)))
      have hgl : (hkdfBlocks F prk info k).getLast?.getD [] = (hkdfBlocks F prk info k).getLastD [] := by
        cases hkdfBlocks F prk info k <;> rfl
      rw [hpad0', ← hblk64, hdrop1, hdiv1, hmod1, hst1, hnblk1, hgl, BitVec.add_zero,
          show ab 0 + 32#64 + 96#64 = ab 0 + 128#64 by rw [BitVec.add_assoc]; rfl]
      simp only [ptsTo_nil]; unfold ptsToU8; sep_perm
    · have hlt63 : pos < 63 := by
        have hne : (BitVec.ofNat 8 pos).zeroExtend 32 ≠ 63#32 := beq_eq_false_iff_ne.mp hpos63
        by_contra hge; apply hne; rw [show pos = 63 by omega]; rfl
      obtain ⟨hdB, tlPad, hpadCons⟩ : ∃ b tl, padMid = b :: tl := List.exists_cons_of_ne_nil (by intro hn; simp [hn] at hpadMid; omega)
      have hpadTailLen : tlPad.length = 63 - (msg0 ++ [BitVec.ofNat 8 (k + 1)]).length % 64 := by
        rw [show (msg0 ++ [BitVec.ofNat 8 (k + 1)]).length % 64 = pos + 1 by simp; omega]
        simp [hpadCons] at hpadMid; omega
      have hspPad : ptsTo (ab 0 + 32#64 + BitVec.ofNat 64 pos) .full padMid =
          (ptsTo (ab 0 + 32#64 + BitVec.ofNat 64 pos) .full [hdB] ∗
            ptsTo (ab 0 + 32#64 + BitVec.ofNat 64 (pos + 1)) .full tlPad) := by
        have htl : tlPad.length + 1 = 63 - pos := by simpa [hpadCons] using hpadMid
        rw [hpadCons, show hdB :: tlPad = [hdB] ++ tlPad from rfl, ptsTo_append (by simp; omega), List.length_singleton,
            show (ab 0 + 32#64 + BitVec.ofNat 64 pos) + 1#64 = ab 0 + 32#64 + BitVec.ofNat 64 (pos + 1) by
              rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]]
      have hpos64E : BitVec.zeroExtend 64 ((BitVec.ofNat 8 pos).zeroExtend 32) = BitVec.ofNat 64 pos := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
      exp_blk
      refine wpOps_store8 (oldB := hdB) (by rw [show msg0.length % 64 = pos from rfl, hspPad, hpos64E]; ir_pull_frame) ?_; ir_pure
      have htrB : ((BitVec.zeroExtend 64 ((BitVec.ofNat 64 k).truncate 32 + 1#32)).truncate 32).truncate 8 = BitVec.ofNat 8 (k + 1) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
      have hdiv1 : (msg0 ++ [BitVec.ofNat 8 (k + 1)]).length / 64 = nblk := by simp; omega
      have hmod1 : (msg0 ++ [BitVec.ofNat 8 (k + 1)]).length % 64 = pos + 1 := by simp; omega
      have hposSucc : BitVec.zeroExtend 64 (((BitVec.zeroExtend 64 ((BitVec.ofNat 8 pos).zeroExtend 32)).truncate 32) + 1#32) =
          BitVec.ofNat 64 ((msg0 ++ [BitVec.ofNat 8 (k + 1)]).length % 64) := by
        rw [hmod1]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
      have hmgRem := ptsTo_merge_at (ab 0 + 32#64) .full rem [BitVec.ofNat 8 (k + 1)] pos hremLen (by simp; omega)
      rw [hposSucc]
      refine ir_bupd_sub (A := ptsToU8 (ab 0 + 208#64) .full (BitVec.ofNat 8 (k + 1)) ∗ ptsToUninit (ab 0 + 209#64) 143)
        (by ir_pull_frame) (by
          unfold ptsToU8; rw [show ab 0 + 209#64 = (ab 0 + 208#64) + 1#64 by rw [AtomSep.atomAddr_add_off_add]]
          exact demote_byte_208 (ab 0 + 208#64) _) ?_
      refine IRReaches.conseq ?_ (expand_loop_from_ir12 F shaInv
        hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info bufPad0 tlPad okmLen k remOkm ab hab
        hhkdfAl hhkdfNw hokmMax hokmNw hinfoMax hpad0 hk1 hrem1 hsum hih hpadTailLen (BitVec.ofNat 8 pos))
      rw [hdiv1, hmod1, List.drop_append_of_le_length (Nat.mul_div_le msg0.length 64),
          List.take_append_of_le_length (Nat.mul_div_le msg0.length 64), hpos64E, htrB, ← hmgRem]
      sep_perm

private theorem expand_loop_ir13 {pl : LinkPlacement} (F : ShaCompress) (shaInv : SepProp)
    (hkdfPtr infoCellPtr infoPtr okmPtr : BitVec 64) (dqHkdf dqCell dqInfo : Dfrac)
    (prk info bufPad0 : List (BitVec 8)) (okmLen : Nat) {args : List Val}
    (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}
    (hab : AllocaBaseOk [368] ab)
    (hhkdfAl : hkdfPtr.toNat % 4 = 0) (hhkdfNw : hkdfPtr.toNat + 144 ≤ 2 ^ 64)
    (hokmMax : okmLen ≤ 8160) (hokmNw : okmPtr.toNat + okmLen ≤ 2 ^ 64)
    (hinfoNw : infoPtr.toNat + info.length ≤ 2 ^ 64) (hinfoMax : info.length < 2 ^ 59)
    (hpad0 : bufPad0.length = 63)
    (k0 rem0 : Nat) (hk0 : 1 ≤ k0) (hrem0 : 1 ≤ rem0) (hsum0 : 32 * k0 + rem0 = okmLen) :
    IRReaches protoHkdfExpandMultiIR (hkdfExpandCallees pl F shaInv) ab
      (ExpandIRPost F shaInv hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info okmLen args ab)
      13 [.i64 hkdfPtr, .i64 (BitVec.ofNat 64 rem0), .i64 64#64, .i64 infoCellPtr,
          .i64 (BitVec.ofNat 64 k0), .i64 (okmPtr + BitVec.ofNat 64 (32 * k0))]
      (LoopInv F shaInv hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info bufPad0 ab k0 rem0)
      (tailPost := tailPost) := by
  suffices ∀ remOkm k, 1 ≤ k → 1 ≤ remOkm → 32 * k + remOkm = okmLen →
      IRReaches protoHkdfExpandMultiIR (hkdfExpandCallees pl F shaInv) ab
        (ExpandIRPost F shaInv hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info okmLen args ab)
        13 [.i64 hkdfPtr, .i64 (BitVec.ofNat 64 remOkm), .i64 64#64, .i64 infoCellPtr,
            .i64 (BitVec.ofNat 64 k), .i64 (okmPtr + BitVec.ofNat 64 (32 * k))]
        (LoopInv F shaInv hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info bufPad0 ab k remOkm)
        (tailPost := tailPost) from this rem0 k0 hk0 hrem0 hsum0
  intro remOkm; induction remOkm using Nat.strongRecOn with | ind remOkm ih =>
  intro k hk1 hrem1 hsum
  have hih' : ∀ k' rem', rem' < remOkm → 1 ≤ k' → 1 ≤ rem' → 32 * k' + rem' = okmLen → _ :=
    fun k' rem' hlt hk' hrem' hsum' => ih rem' hlt k' hk' hrem' hsum'
  obtain ⟨_, ha368, ha_k⟩ := alloca368_facts hab
  have h32_n := (ha_k 32 (by decide)).1; have h64_n := (ha_k 64 (by decide)).1
  have h96_n := (ha_k 96 (by decide)).1; have h96_a := (ha_k 96 (by decide)).2 (by decide)
  set bs0 := hmacSha256Bytes F prk [] bufPad0
  have hbs0 : bs0.length = 144 := hmacSha256Bytes_length F prk [] bufPad0 (by simpa using hpad0)
  set prev := (hkdfBlocks F prk info k).getLastD []
  have hprevLen : prev.length = 32 := hkdfBlocks_getLastD_length F prk info k hk1
  set chunk := min remOkm 32
  have hsp32 := ptsToUninit_split5 (ab 0 + 32#64); have hsp208 := ptsToUninit_split_scratch (ab 0 + 208#64)
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hsp32 hsp208
  dsimp only [LoopInv]; exp_blk
  dsimp only [ExpandCallerFrame]; rw [show hmacSha256Bytes F prk [] bufPad0 = bs0 from rfl]
  refine wpOps_sub (A := ptsToUninit (ab 0 + 32#64) 144) (by ir_pull_frame) (Entails.of_eq hsp32) ?_
  refine wpOps_sub (A := ptsToUninit (ab 0 + 208#64) 144) (by ir_pull_frame) (Entails.of_eq hsp208) ?_
  exp_loadQ bs0, 104; exp_loadQ bs0, 120
  refine wpOps_load64_slice_val (bs := bs0) (off := 96) (v := 1#64) (by omega) (by omega)
    (bs0_u64_96 F prk bufPad0 hpad0) (by ir_pull_frame) (by simp [envGet]) ?_; ir_pure
  refine wpOps_load64_slice_val (bs := bs0) (off := 136) (v := 1#64) (by omega) (by omega)
    (bs0_u64_136 F prk bufPad0 hpad0) (by ir_pull_frame) (by simp [envGet]) ?_; ir_pure
  exp_storeQ (ab 0 + 248#64); exp_storeQ (ab 0 + 264#64); exp_loadPQ bs0, 64
  refine wpOps_store64_uninit_at (addr := ab 0 + 240#64) (newV := 1#64) (by simp [envGet, BitVec.add_assoc]) rfl (by ir_pull_frame) ?_; ir_pure
  refine wpOps_store64_uninit_at (addr := ab 0 + 280#64) (newV := 1#64) (by simp [envGet, BitVec.add_assoc]) rfl (by ir_pull_frame) ?_; ir_pure
  exp_storePQ (ab 0 + 96#64); exp_storePQ (ab 0 + 208#64)
  have h48 : ((bs0.drop 96).take 48).length = 48 := by simp; omega
  have hm48 : (ptsToU64 (ab 0 + 240#64) .full 1#64 ∗
      ptsTo (ab 0 + 248#64) .full (leBytes128 (word128OfBytesLE ((bs0.drop 104).take 16) 0)) ∗
      ptsTo (ab 0 + 264#64) .full (leBytes128 (word128OfBytesLE ((bs0.drop 120).take 16) 0)) ∗
      ptsToU64 (ab 0 + 280#64) .full 1#64) = ptsTo (ab 0 + 240#64) .full ((bs0.drop 96).take 48) := by
    simp only [leBytes128_chunk (by omega : 104 + 16 ≤ bs0.length), leBytes128_chunk (by omega : 120 + 16 ≤ bs0.length)]
    have h40 := ptsTo_merge_tail40 (ab 0 + 248#64) bs0 hbs0
    have h48' := ptsTo_merge_tail48 (ab 0 + 240#64) bs0 hbs0
    simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at h40 h48'
    rw [show (bs0.drop 136).take 8 = leBytes64 1#64 from bs0_u64_136 F prk bufPad0 hpad0] at h40
    rw [show (bs0.drop 96).take 8 = leBytes64 1#64 from bs0_u64_96 F prk bufPad0 hpad0] at h48'
    rw [← h48', ← h40]; unfold ptsToU64; sep_perm
  refine wpOps_sub (A := ptsTo (ab 0 + 240#64) .full ((bs0.drop 96).take 48)) (by rw [← hm48]; ir_pull_frame) Entails.rfl ?_
  exp_loadPQ ((bs0.drop 96).take 48), 0; exp_storePQ (ab 0 + 128#64)
  exp_loadPQ bs0, 32; exp_loadQ ((bs0.drop 96).take 48), 32; exp_storePQ (ab 0 + 64#64); exp_storeQ (ab 0 + 160#64)
  refine wpOps_load8_slice (base := ab 0 + 80#64) (bs := (bs0.drop 48).take 16) (off := 15) (by simp; omega) (by simp)
    (by rw [leBytes128_chunk (by omega : 48 + 16 ≤ bs0.length), AtomSep.atomAddr_add_off_add]; ir_pull_frame)
    (by simp [envGet, BitVec.add_assoc]) ?_
  rw [bs0_byte_63 F prk bufPad0 hpad0]
  exp_loadPQ bs0, 0
  refine wpOps_storePairQ_uninit_at (addr := ab 0 + 32#64) (by simp [envGet]) rfl rfl (by ir_pull_frame) ?_
  simp only [drop_take_drop_take bs0 96 0 16 48 (by decide), drop_take_drop_take bs0 96 16 16 48 (by decide),
    drop_take_drop_take bs0 96 32 16 48 (by decide), Nat.reduceAdd, AtomSep.atomAddr_add_off_add]
  have hmWork := ptsTo_merge_144_leBytes (ab 0 + 32#64) bs0 hbs0
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hmWork
  rw [leBytes128_chunk (by omega : 48 + 16 ≤ bs0.length)] at hmWork
  have hdem := demote_scratch_208 (ab 0 + 208#64) bs0 hbs0
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hdem
  refine wpOps_sub (A := ptsTo (ab 0 + 32#64) .full bs0) (by rw [← hmWork]; ir_pull_frame) Entails.rfl ?_
  refine wpOps_bupd_sub (A := ptsTo (ab 0 + 208#64) .full ((bs0.drop 64).take 16) ∗
      ptsTo (ab 0 + 224#64) .full ((bs0.drop 80).take 16) ∗
      ptsTo (ab 0 + 240#64) .full ((bs0.drop 96).take 48) ∗ ptsToUninit (ab 0 + 288#64) 64)
    (by simp only [leBytes128_chunk (by omega : 64 + 16 ≤ bs0.length),
          leBytes128_chunk (by omega : 80 + 16 ≤ bs0.length)]; ir_pull_frame) hdem ?_
  ir_pure; rw [csel_min32 (by omega : remOkm ≤ 8160)]
  ir_branch_bv hpos32
  · exfalso; simp at hpos32
  · exp_blk
    have hspBs0 : ptsTo (ab 0 + 32#64) .full bs0 =
        (ptsTo (ab 0 + 32#64) .full (bufPad0.take 32) ∗ ptsTo (ab 0 + 64#64) .full (bufPad0.drop 32) ∗
          ptsToU8 (ab 0 + 95#64) .full 0#8 ∗
          ptsTo (ab 0 + 96#64) .full (shaStateBytes (F sha256IV (hmacIpadBlock F prk))) ∗
          ptsToU64 (ab 0 + 128#64) .full 1#64 ∗
          ptsTo (ab 0 + 136#64) .full (shaStateBytes (F sha256IV (hmacOpadBlock F prk))) ∗
          ptsToU64 (ab 0 + 168#64) .full 1#64) := by
      have hsplitBuf := ptsTo_split_at (ab 0 + 32#64) .full bufPad0 32 (by omega) (by omega)
      rw [AtomSep.atomAddr_add_off_add] at hsplitBuf
      rw [hmacBytes_split F (ab 0 + 32#64) .full prk [] bufPad0 (by omega) (by simpa using hpad0)]
      simp only [List.length_nil, Nat.zero_div, Nat.zero_mod, Nat.mul_zero, List.drop_nil, List.take_nil,
        chunks64_of_length_lt (by simp : ([] : List (BitVec 8)).length < 64), List.foldl_nil,
        ptsTo_nil, AtomSep.emp_sepConj, BitVec.add_zero, AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
      rw [hsplitBuf]; sep_perm
    refine wpOps_sub (A := ptsTo (ab 0 + 32#64) .full bs0) (by ir_pull_frame) (Entails.of_eq hspBs0) ?_
    exp_loadPQ prev, 0
    have hmPrev32 := ptsTo_merge_32_leBytes (ab 0 + 32#64) prev hprevLen
    refine wpOps_storePairQ_full_at (addr := ab 0 + 32#64) (oldBs := bufPad0.take 32)
      (by simp [envGet]) rfl rfl (by simp [hpad0]) (by ir_pull_frame) ?_; ir_pure
    refine wpOps_sub (A := ptsTo (ab 0 + 32#64) .full prev) (by rw [← hmPrev32]; ir_pull_frame) Entails.rfl ?_
    refine wpOps_store8 (oldB := 0#8) (by ir_pull_frame) ?_; ir_pure
    refine wpOps_loadPair64_at (addr := infoCellPtr) (dq := dqCell) (v1 := infoPtr) (v2 := BitVec.ofNat 64 info.length)
      (by simp [envGet]) (by ir_pull_frame) ?_; ir_pure
    have hpos32_eq : BitVec.truncate 8 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 0#8)) ||| 32#32) = 32#8 := rfl
    ir_branch_bv hlt32
    · have hinfoLt32 : info.length < 32 := by
        have h := of_decide_eq_true hlt32
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : info.length < 2 ^ 64)] at h; exact h
      exp_blk
      refine wpOps_bupd_sub (A := ptsTo (ab 0 + 64#64) .full (bufPad0.drop 32)) (by ir_pull_frame)
        (demote_take_at (ab 0 + 64#64) (bufPad0.drop 32) info.length (by simp [hpad0]; omega) (by simp [hpad0])) ?_
      refine wpOps_call_memcpy (dst := ab 0 + 64#64) (src := infoPtr) (srcBs := info) (n := info.length)
        (by simp [envGet]) rfl rfl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
        ⟨rfl, by omega, hinfoNw⟩ (by ir_pull_frame) fun _ => ?_; ir_pure
      refine wpOps_store8 (oldB := 32#8) (by rw [hpos32_eq]; ir_pull_frame) ?_; ir_pure
      have hpad32 : ((bufPad0.drop 32).drop info.length).length = 63 - (prev ++ info).length % 64 := by
        simp [hpad0, hprevLen, Nat.mod_eq_of_lt (by omega : 32 + info.length < 64)]
      have hmgPI : (ptsTo (ab 0 + 32#64) .full prev ∗ ptsTo (ab 0 + 64#64) .full info) = ptsTo (ab 0 + 32#64) .full (prev ++ info) := by
        rw [show ab 0 + 64#64 = (ab 0 + 32#64) + 32#64 by rw [BitVec.add_assoc]; rfl]
        exact ptsTo_merge_at (ab 0 + 32#64) .full prev info 32 hprevLen (by omega)
      have htr32 : ((BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 0#8)) ||| 32#32)) +
          (BitVec.ofNat 64 info.length).truncate 32).truncate 8) = BitVec.ofNat 8 (32 + info.length) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
      have hmg := merge_hmac_parts7 (ab 0 + 32#64) (ab 0 + 64#64 + BitVec.ofNat 64 info.length)
        (ab 0 + 95#64) (ab 0 + 96#64) (ab 0 + 128#64) (ab 0 + 136#64) (ab 0 + 168#64)
        (prev ++ info) ((bufPad0.drop 32).drop info.length) (BitVec.ofNat 8 (32 + info.length))
        (F sha256IV (hmacIpadBlock F prk)) 1#64 (F sha256IV (hmacOpadBlock F prk))
        (hmacSha256Bytes F prk (prev ++ info) ((bufPad0.drop 32).drop info.length))
        (by simp [hprevLen, BitVec.add_assoc, BitVec.ofNat_add]; rw [← BitVec.add_assoc, show (32#64 : BitVec 64) + 32#64 = 64#64 from rfl])
        (by simp [hprevLen, hpad0]; omega)
        (by rw [AtomSep.atomAddr_add_off_add]) (by rw [AtomSep.atomAddr_add_off_add])
        (by rw [AtomSep.atomAddr_add_off_add]) (by rw [AtomSep.atomAddr_add_off_add])
        (by rw [AtomSep.atomAddr_add_off_add]) (by omega)
        (hmacSha256Bytes_stream32_lt32 F prk prev info (bufPad0.drop 32) hprevLen hinfoLt32)
      refine IRReaches.conseq ?_ (expand_loop_from_ir22 F shaInv hkdfPtr infoCellPtr infoPtr okmPtr
        dqHkdf dqCell dqInfo prk info bufPad0 ((bufPad0.drop 32).drop info.length) okmLen k remOkm ab hab
        hhkdfAl hhkdfNw hokmMax hokmNw hinfoMax hpad0 hk1 hrem1 hsum hih' hpad32)
      rw [← hmg, ← hmgPI]
      unfold ptsToU8; rw [htr32]; dsimp only [ExpandCallerFrame]; sep_cancel
    · have hinfoGe32 : 32 ≤ info.length := by
        have h := of_decide_eq_false hlt32
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : info.length < 2 ^ 64)] at h; exact Nat.le_of_not_lt h
      exp_blk; ir_branch hpos0
      · exfalso; simp at hpos0
      · exp_blk
        set rest := info.drop 32; set q := rest.length / 64; set r := rest.length % 64
        have hrestLen : rest.length = info.length - 32 := List.length_drop
        have hr64 : r < 64 := Nat.mod_lt _ (by decide)
        have hinfoSp32 := ptsTo_split_at infoPtr dqInfo info 32 hinfoGe32 (by omega)
        have hrestNw : (infoPtr + 32#64).toNat + rest.length ≤ 2 ^ 64 := by
          rcases Nat.eq_zero_or_pos rest.length with hr0 | hrpos
          · rw [hr0, Nat.add_zero]; exact Nat.le_of_lt (BitVec.isLt _)
          · rw [show (infoPtr + 32#64).toNat = infoPtr.toNat + 32 by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp; omega, hrestLen]; omega
        have hdem32 : (ptsTo (ab 0 + 64#64) .full (bufPad0.drop 32) ∗ ptsTo (ab 0 + 95#64) .full [32#8]) ⊢
            |==> ptsToUninit (ab 0 + 64#64) 32 := by
          rw [show ab 0 + 95#64 = (ab 0 + 64#64) + 31#64 by rw [BitVec.add_assoc]; rfl,
              ptsTo_merge_at (ab 0 + 64#64) .full (bufPad0.drop 32) [32#8] 31 (by simp [hpad0]) (by decide)]
          exact ptsTo_demote_eq (ab 0 + 64#64) _ (n := 32) (by simp [hpad0])
        refine wpOps_bupd_sub (A := ptsTo (ab 0 + 64#64) .full (bufPad0.drop 32) ∗ ptsTo (ab 0 + 95#64) .full [32#8])
          (by rw [hpos32_eq]; ir_pull_frame) hdem32 ?_
        refine wpOps_call_memcpy (dst := ab 0 + 64#64) (src := infoPtr) (srcBs := info.take 32) (n := 32)
          (by simp [envGet]) rfl (by simp [envGet]; rfl) rfl
          ⟨by simp; omega, by omega, by omega⟩ (by rw [hinfoSp32]; ir_pull_frame) fun _ => ?_; ir_pure
        refine wpOps_load64 (v := 1#64) (by simp [envGet, BitVec.add_assoc]; ir_pull_frame) ?_; ir_pure
        refine wpOps_store64 (oldV := 1#64) (by simp [envGet, BitVec.add_assoc]; ir_pull_frame) ?_; ir_pure
        have hblk0 : (ptsTo (ab 0 + 32#64) .full prev ∗ ptsTo (ab 0 + 64#64) .full (info.take 32)) =
            ptsTo (ab 0 + 32#64) .full (prev ++ info.take 32) := by
          rw [show ab 0 + 64#64 = (ab 0 + 32#64) + 32#64 by rw [BitVec.add_assoc]; rfl]
          exact ptsTo_merge_at (ab 0 + 32#64) .full prev (info.take 32) 32 hprevLen (by simp; omega)
        refine wpOps_call_sha256 (stPtr := ab 0 + 96#64) (blkPtr := ab 0 + 32#64) (n := 1)
          (bs := prev ++ info.take 32) (by simp [envGet]) (by simp [envGet]) rfl
          ⟨Nat.le_refl 1, by decide, by simp [hprevLen]; omega, h96_a, by omega, by simp [hprevLen]; omega⟩
          (by rw [← hblk0]; ir_pull_frame) ?_; ir_pure
        have hblk0Sp : ptsTo (ab 0 + 32#64) .full (prev ++ info.take 32) =
            (ptsTo (ab 0 + 32#64) .full ((prev ++ info.take 32).take 63) ∗
              ptsTo (ab 0 + 95#64) .full [(prev ++ info.take 32)[63]'(by simp [hprevLen]; omega)]) := by
          have h := ptsTo_split_at (ab 0 + 32#64) .full (prev ++ info.take 32) 63 (by simp [hprevLen]; omega) (by simp [hprevLen]; omega)
          rw [AtomSep.atomAddr_add_off_add, List.drop_eq_getElem_cons (by simp [hprevLen]; omega),
              List.drop_eq_nil_of_le (by simp [hprevLen]; omega)] at h; exact h
        refine wpOps_store8 (oldB := (prev ++ info.take 32)[63]'(by simp [hprevLen]; omega))
          (by rw [hblk0Sp]; ir_pull_frame) ?_; ir_pure
        have h32eq : (64#64 : BitVec 64) -
            BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 0#8)) ||| 32#32) = 32#64 := rfl
        have hrestSub : BitVec.ofNat 64 info.length - 32#64 = BitVec.ofNat 64 rest.length := by
          rw [hrestLen]; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, BitVec.toNat_ofNat]; omega)]; simp [BitVec.toNat_ofNat]; omega
        rw [h32eq, hrestSub]
        set buf63 := (prev ++ info.take 32).take 63
        have hbuf63 : buf63.length = 63 := by simp [buf63, hprevLen]; omega
        set st1 := F (F sha256IV (hmacIpadBlock F prk)) (prev ++ info.take 32)
        rw [show (chunks64 (prev ++ info.take 32)).foldl F (F sha256IV (hmacIpadBlock F prk)) = st1 by
          rw [CryptoHmacInit.chunks64_exact_one _ (by simp [hprevLen]; omega)]; rfl]
        have h_ir19 : IRReaches protoHkdfExpandMultiIR (hkdfExpandCallees pl F shaInv) ab
            (ExpandIRPost F shaInv hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info okmLen args ab)
            19 [.i64 (BitVec.ofNat 64 rest.length), .i64 (infoPtr + 32#64), .i64 (BitVec.ofNat 64 k),
                .i64 (okmPtr + BitVec.ofNat 64 (32 * k)), .i64 (BitVec.ofNat 64 chunk),
                .i64 (BitVec.ofNat 64 remOkm), .i64 hkdfPtr, .i64 infoCellPtr]
            (ptsTo (ab 0 + 32#64) .full buf63 ∗ ptsToU8 (ab 0 + 95#64) .full 0#8 ∗
              ptsTo (ab 0 + 96#64) .full (shaStateBytes ((chunks64 (rest.take (64 * q))).foldl F st1)) ∗
              ptsToU64 (ab 0 + 128#64) .full (2#64 + BitVec.ofNat 64 q) ∗
              ptsTo (ab 0 + 136#64) .full (shaStateBytes (F sha256IV (hmacOpadBlock F prk))) ∗
              ptsToU64 (ab 0 + 168#64) .full 1#64 ∗
              ptsToUninit (ab 0 + 208#64) 144 ∗ ptsToUninit (ab 0 + 176#64) 32 ∗ ptsToUninit (ab 0 + 352#64) 16 ∗
              ExpandCallerFrame F hkdfPtr infoCellPtr infoPtr dqHkdf dqCell dqInfo prk info bufPad0 ∗
              ptsTo okmPtr .full (hkdfBlocks F prk info k).flatten ∗
              ptsToUninit (okmPtr + BitVec.ofNat 64 (32 * k)) remOkm ∗ shaInv ∗ ptsTo (ab 0) .full prev)
            (tailPost := tailPost) := by
          exp_blk
          rw [bv_and_align64_eq (by omega : rest.length < 2 ^ 60), bv_and_mod64_eq (by omega : rest.length < 2 ^ 60)]
          refine wpOps_store8 (oldB := 0#8) (by ir_pull_frame) ?_; ir_pure
          have htrR : ((BitVec.ofNat 64 r).truncate 32).truncate 8 = BitVec.ofNat 8 r := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
          have hrestSp := ptsTo_split_at (infoPtr + 32#64) dqInfo rest (64 * q) (Nat.mul_div_le _ 64) (by omega)
          have hremRLen : (rest.drop (64 * q)).length = r := by simp [q, r]; omega
          have hremRNw : ((infoPtr + 32#64) + BitVec.ofNat 64 (64 * q)).toNat + (rest.drop (64 * q)).length ≤ 2 ^ 64 := by
            rcases Nat.eq_zero_or_pos r with hr0 | hrpos
            · rw [hremRLen, hr0, Nat.add_zero]; exact Nat.le_of_lt (BitVec.isLt _)
            · have hdm : 64 * q + r = rest.length := Nat.div_add_mod rest.length 64
              rw [show ((infoPtr + 32#64) + BitVec.ofNat 64 (64 * q)).toNat = (infoPtr + 32#64).toNat + 64 * q by
                rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 64 * q < 2 ^ 64), Nat.mod_eq_of_lt (by omega)],
                hremRLen]; omega
          refine wpOps_bupd_sub (A := ptsTo (ab 0 + 32#64) .full buf63) (by ir_pull_frame)
            (demote_take_at (ab 0 + 32#64) buf63 r (by omega) (by omega)) ?_
          refine wpOps_call_memcpy (dst := ab 0 + 32#64) (src := (infoPtr + 32#64) + BitVec.ofNat 64 (64 * q))
            (srcBs := rest.drop (64 * q)) (n := r) (by simp [envGet]) rfl rfl
            (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
            ⟨hremRLen, by omega, by rw [← hremRLen]; exact hremRNw⟩
            (by dsimp only [ExpandCallerFrame]; rw [hinfoSp32, hrestSp]; ir_pull_frame) fun _ => ?_; ir_pure
          have hpadR : (buf63.drop r).length = 63 - (prev ++ info).length % 64 := by
            rw [List.length_drop, hbuf63, show (prev ++ info).length % 64 = r by rw [List.length_append, hprevLen]; dsimp only [r]; rw [hrestLen]; omega]
          have hmg := merge_hmac_parts7 (ab 0 + 32#64) (ab 0 + 32#64 + BitVec.ofNat 64 r)
            (ab 0 + 95#64) (ab 0 + 96#64) (ab 0 + 128#64) (ab 0 + 136#64) (ab 0 + 168#64)
            (rest.drop (64 * q)) (buf63.drop r) (BitVec.ofNat 8 r)
            ((chunks64 (rest.take (64 * q))).foldl F st1) (2#64 + BitVec.ofNat 64 q)
            (F sha256IV (hmacOpadBlock F prk)) (hmacSha256Bytes F prk (prev ++ info) (buf63.drop r))
            (by rw [hremRLen]) (by simp [hremRLen, hbuf63]; omega)
            (by rw [AtomSep.atomAddr_add_off_add]) (by rw [AtomSep.atomAddr_add_off_add])
            (by rw [AtomSep.atomAddr_add_off_add]) (by rw [AtomSep.atomAddr_add_off_add])
            (by rw [AtomSep.atomAddr_add_off_add]) (by omega)
            (hmacSha256Bytes_stream32_ge32 F prk prev info (buf63.drop r) hprevLen hinfoGe32)
          refine IRReaches.conseq ?_ (expand_loop_from_ir22 F shaInv hkdfPtr infoCellPtr infoPtr okmPtr
            dqHkdf dqCell dqInfo prk info bufPad0 (buf63.drop r) okmLen k remOkm ab hab
            hhkdfAl hhkdfNw hokmMax hokmNw hinfoMax hpad0 hk1 hrem1 hsum hih' hpadR)
          dsimp only [ExpandCallerFrame]; rw [← hmg, hinfoSp32, hrestSp, htrR]; sep_cancel
        exp_blk; rw [bv_lsr6_eq (by omega : rest.length < 2 ^ 60)]; ir_branch hq0
        · have hqz : q = 0 := by
            have ht := congrArg BitVec.toNat (beq_iff_eq.mp hq0)
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : q < 2 ^ 64)] at ht; exact ht
          refine IRReaches.conseq ?_ h_ir19
          dsimp only [ExpandCallerFrame]
          rw [hqz, Nat.mul_zero, List.take_zero, chunks64_of_length_lt (by simp), List.foldl_nil,
            show (2#64 : BitVec 64) + BitVec.ofNat 64 0 = 2#64 from rfl, hinfoSp32,
            show ab 0 + 32#64 + 96#64 = ab 0 + 128#64 by rw [BitVec.add_assoc]; rfl]
          unfold ptsToU8; sep_perm
        · have hq1 : 1 ≤ q := by by_contra hlt; exact (beq_eq_false_iff_ne.mp hq0) (by rw [show rest.length / 64 = 0 by omega])
          exp_blk
          refine wpOps_load64 (v := 2#64) (by simp [envGet, BitVec.add_assoc]; ir_pull_frame) ?_; ir_pure
          refine wpOps_store64 (oldV := 2#64) (by simp [envGet, BitVec.add_assoc]; ir_pull_frame) ?_; ir_pure
          have hrestSp := ptsTo_split_at (infoPtr + 32#64) dqInfo rest (64 * q) (Nat.mul_div_le _ 64) (by omega)
          refine wpOps_call_sha256 (stPtr := ab 0 + 96#64) (blkPtr := infoPtr + 32#64) (n := q)
            (bs := rest.take (64 * q)) (by simp [envGet]) rfl rfl
            ⟨hq1, by omega, List.length_take_of_le (Nat.mul_div_le _ 64), h96_a, by omega,
              by rw [List.length_take_of_le (Nat.mul_div_le _ 64)]; omega⟩
            (by rw [hrestSp]; ir_pull_frame) ?_; ir_pure
          refine IRReaches.conseq ?_ h_ir19
          dsimp only [ExpandCallerFrame]
          rw [hinfoSp32, hrestSp,
            show ab 0 + 32#64 + 96#64 = ab 0 + 128#64 by rw [BitVec.add_assoc]; rfl]
          unfold ptsToU8; sep_perm

/-! ## 4. Iteration 1 (`ir_0 .. ir_10`) & Top-Level Theorem -/

private theorem expand_iter1_from_ir9 {pl : LinkPlacement} (F : ShaCompress) (shaInv : SepProp)
    (hkdfPtr infoCellPtr infoPtr okmPtr : BitVec 64) (dqHkdf dqCell dqInfo : Dfrac)
    (prk info bufPad0 padFin : List (BitVec 8)) (okmLen : Nat) {args : List Val}
    (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}
    (hab : AllocaBaseOk [368] ab)
    (hhkdfAl : hkdfPtr.toNat % 4 = 0) (hhkdfNw : hkdfPtr.toNat + 144 ≤ 2 ^ 64)
    (hokm1 : 1 ≤ okmLen) (hokmMax : okmLen ≤ 8160) (hokmNw : okmPtr.toNat + okmLen ≤ 2 ^ 64)
    (hinfoNw : infoPtr.toNat + info.length ≤ 2 ^ 64) (hinfoMax : info.length < 2 ^ 59)
    (hpad0 : bufPad0.length = 63)
    (hpadFin : padFin.length = 63 - (info ++ [1#8]).length % 64) (oldPos : BitVec 8) :
    let msg := info ++ [1#8]
    let chunk1 := min okmLen 32
    IRReaches protoHkdfExpandMultiIR (hkdfExpandCallees pl F shaInv) ab
      (ExpandIRPost F shaInv hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info okmLen args ab)
      9 [.i64 (BitVec.ofNat 64 (msg.length % 64)), .i64 okmPtr, .i64 (BitVec.ofNat 64 chunk1),
         .i64 (BitVec.ofNat 64 (okmLen - chunk1)), .i64 hkdfPtr, .i64 infoCellPtr]
      (ExpandCallerFrame F hkdfPtr infoCellPtr infoPtr dqHkdf dqCell dqInfo prk info bufPad0 ∗
        ptsToUninit okmPtr okmLen ∗ shaInv ∗ ptsToUninit (ab 0) 32 ∗
        ptsTo (ab 0 + 32#64) .full (msg.drop (64 * (msg.length / 64))) ∗
        ptsTo (ab 0 + 32#64 + BitVec.ofNat 64 (msg.length % 64)) .full padFin ∗
        ptsToU8 (ab 0 + 95#64) .full oldPos ∗
        ptsTo (ab 0 + 96#64) .full (shaStateBytes ((chunks64 (msg.take (64 * (msg.length / 64)))).foldl F
          (F sha256IV (hmacIpadBlock F prk)))) ∗
        ptsToU64 (ab 0 + 128#64) .full (BitVec.ofNat 64 (1 + msg.length / 64)) ∗
        ptsTo (ab 0 + 136#64) .full (shaStateBytes (F sha256IV (hmacOpadBlock F prk))) ∗
        ptsToU64 (ab 0 + 168#64) .full 1#64 ∗
        ptsToUninit (ab 0 + 176#64) 32 ∗ ptsToUninit (ab 0 + 208#64) 144 ∗ ptsToUninit (ab 0 + 352#64) 16)
      (tailPost := tailPost) := by
  dsimp only; obtain ⟨_, ha368, ha_k⟩ := alloca368_facts hab
  have h176_n := (ha_k 176 (by decide)).1; have h208_n := (ha_k 208 (by decide)).1
  have h208_a := (ha_k 208 (by decide)).2 (by decide)
  set msg := info ++ [1#8]; set chunk1 := min okmLen 32; set bsFin := hmacSha256Bytes F prk msg padFin
  have hmsgLen : msg.length = info.length + 1 := by simp [msg]
  have hbsFin : bsFin.length = 144 := hmacSha256Bytes_length F prk msg padFin hpadFin
  have hmod64 : msg.length % 64 < 64 := Nat.mod_lt _ (by decide)
  have hremMsgLen : (msg.drop (64 * (msg.length / 64))).length = msg.length % 64 := by simp; omega
  have hmgFin := merge_hmac_parts7 (ab 0 + 32#64) (ab 0 + 32#64 + BitVec.ofNat 64 (msg.length % 64))
    (ab 0 + 95#64) (ab 0 + 96#64) (ab 0 + 128#64) (ab 0 + 136#64) (ab 0 + 168#64)
    (msg.drop (64 * (msg.length / 64))) padFin (BitVec.ofNat 8 (msg.length % 64))
    ((chunks64 (msg.take (64 * (msg.length / 64)))).foldl F (F sha256IV (hmacIpadBlock F prk)))
    (BitVec.ofNat 64 (1 + msg.length / 64)) (F sha256IV (hmacOpadBlock F prk)) bsFin
    (by rw [hremMsgLen]) (by omega)
    (by rw [AtomSep.atomAddr_add_off_add]) (by rw [AtomSep.atomAddr_add_off_add])
    (by rw [AtomSep.atomAddr_add_off_add]) (by rw [AtomSep.atomAddr_add_off_add])
    (by rw [AtomSep.atomAddr_add_off_add]) (by have := (ha_k 32 (by decide)).1; omega) rfl
  have hsp208 := ptsToUninit_split5 (ab 0 + 208#64); simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hsp208
  exp_blk
  refine wpOps_store8 (oldB := oldPos) (by ir_pull_frame) ?_; ir_pure
  have htrPos : ((BitVec.ofNat 64 (msg.length % 64)).truncate 32).truncate 8 = BitVec.ofNat 8 (msg.length % 64) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
  refine wpOps_sub (A := ptsTo (ab 0 + 32#64) .full bsFin)
    (by rw [← hmgFin]; unfold ptsToU8; rw [htrPos]; ir_pull_frame) Entails.rfl ?_
  refine wpOps_sub (A := ptsToUninit (ab 0 + 208#64) 144) (by ir_pull_frame) (Entails.of_eq hsp208) ?_
  exp_loadPQ bsFin, 96; exp_loadQ bsFin, 128; exp_storeQ (ab 0 + 336#64); exp_storePQ (ab 0 + 304#64)
  exp_loadPQ bsFin, 32; exp_storePQ (ab 0 + 240#64); exp_loadPQ bsFin, 64; exp_storePQ (ab 0 + 272#64)
  exp_loadPQ bsFin, 0; exp_storePQ (ab 0 + 208#64)
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
  have hm208 := ptsTo_merge_144_leBytes (ab 0 + 208#64) bsFin hbsFin
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hm208
  refine wpOps_bupd_sub (A := ptsTo (ab 0 + 208#64) .full bsFin) (by rw [← hm208]; ir_pull_frame)
    (hmacOwn_intro F (ab 0 + 208#64) prk msg padFin h208_a (by omega) hpadFin) ?_
  refine wpOps_call_hmacFin (outPtr := ab 0 + 176#64) (selfPtr := ab 0 + 208#64) (key := prk) (streamed := msg)
    (by simp [envGet]) (by simp [envGet]) ⟨by omega, by omega⟩ (by ir_pull_frame) fun _ => ?_; ir_pure
  set t1 := hmacWith F prk msg
  have ht132 : t1.length = 32 := hmacWith_length F prk msg
  have hch1Le : chunk1 ≤ 32 := Nat.min_le_right _ _; have hch1Okm : chunk1 ≤ okmLen := Nat.min_le_left _ _
  have hspOkm : ptsToUninit okmPtr okmLen = (ptsToUninit okmPtr chunk1 ∗ ptsToUninit (okmPtr + BitVec.ofNat 64 chunk1) (okmLen - chunk1)) := by
    conv_lhs => rw [show okmLen = chunk1 + (okmLen - chunk1) by omega, ptsToUninit_add (by omega)]
  have hspT1 := ptsTo_split_at (ab 0 + 176#64) .full t1 chunk1 (by omega) (by omega)
  refine wpOps_call_memcpy (dst := okmPtr) (src := ab 0 + 176#64) (srcBs := t1.take chunk1) (n := chunk1)
    rfl (by simp [envGet]) rfl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    ⟨by simp; omega, by omega, by omega⟩ (by rw [hspOkm, hspT1]; ir_pull_frame) fun r1 => ?_; ir_pure
  refine wpOps_sub (A := ptsTo (ab 0 + 176#64) .full t1) (by rw [hspT1]; ir_pull_frame) Entails.rfl ?_
  exp_loadPQ t1, 0
  refine wpOps_storePairQ_uninit_at (addr := ab 0) (by simp [envGet]) rfl rfl (by ir_pull_frame) ?_
  refine wpOps_sub (A := ptsTo (ab 0) .full t1) (by rw [← ptsTo_merge_32_leBytes (ab 0) t1 ht132]; ir_pull_frame) Entails.rfl ?_
  refine wpOps_bupd_sub (A := ptsTo (ab 0 + 32#64) .full bsFin) (by ir_pull_frame) (ptsTo_demote_eq _ bsFin hbsFin) ?_
  refine wpOps_bupd_sub (A := ptsTo (ab 0 + 176#64) .full t1) (by ir_pull_frame) (ptsTo_demote_eq _ t1 ht132) ?_
  ir_pure; ir_branch hdone
  · have hokmLe32 : okmLen ≤ 32 := by
      have ht := congrArg BitVec.toNat (beq_iff_eq.mp hdone)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; change okmLen - chunk1 = 0 at ht; omega
    have hchEq : chunk1 = okmLen := Nat.min_eq_left hokmLe32
    refine IRReaches.conseq ?_ (expand_ir25_ret F shaInv hkdfPtr infoCellPtr infoPtr okmPtr r1
      dqHkdf dqCell dqInfo prk info bufPad0 t1 okmLen ab hhkdfAl hhkdfNw hpad0 ht132)
    rw [hchEq, Nat.sub_self, ptsToUninit_zero]
    dsimp only [t1, msg, ExpandCallerFrame]; rw [hkdfExpand_le32 F prk info okmLen hokmLe32]; sep_perm
  · have hokmGt32 : 32 < okmLen := by
      have hne : okmLen - chunk1 ≠ 0 := fun hz => (beq_eq_false_iff_ne.mp hdone) (by rw [hz]); omega
    have hch32 : chunk1 = 32 := Nat.min_eq_right (by omega)
    exp_blk; rw [hch32]
    refine IRReaches.conseq ?_ (expand_loop_ir13 F shaInv hkdfPtr infoCellPtr infoPtr okmPtr
      dqHkdf dqCell dqInfo prk info bufPad0 okmLen ab hab hhkdfAl hhkdfNw hokmMax hokmNw hinfoNw hinfoMax hpad0
      1 (okmLen - 32) (Nat.le_refl 1) (by omega) (by omega))
    dsimp only [LoopInv, ExpandCallerFrame]
    rw [show (hkdfBlocks F prk info 1).flatten = t1 by simp [hkdfBlocks, t1, msg],
        show (hkdfBlocks F prk info 1).getLastD [] = t1 by simp [hkdfBlocks, t1, msg],
        List.take_of_length_le (by omega : t1.length ≤ 32)]; sep_perm

private theorem expand_iter1_ir2 {pl : LinkPlacement} (F : ShaCompress) (shaInv : SepProp)
    (hkdfPtr infoCellPtr infoPtr okmPtr : BitVec 64) (dqHkdf dqCell dqInfo : Dfrac)
    (prk info bufPad0 padMid : List (BitVec 8)) (okmLen : Nat) {args : List Val}
    (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}
    (hab : AllocaBaseOk [368] ab)
    (hhkdfAl : hkdfPtr.toNat % 4 = 0) (hhkdfNw : hkdfPtr.toNat + 144 ≤ 2 ^ 64)
    (hokm1 : 1 ≤ okmLen) (hokmMax : okmLen ≤ 8160) (hokmNw : okmPtr.toNat + okmLen ≤ 2 ^ 64)
    (hinfoNw : infoPtr.toNat + info.length ≤ 2 ^ 64) (hinfoMax : info.length < 2 ^ 59)
    (hpad0 : bufPad0.length = 63) (hlt63 : info.length % 64 < 63)
    (hpadMid : padMid.length = 63 - info.length % 64) :
    let chunk1 := min okmLen 32; let nblk := info.length / 64; let pos := info.length % 64
    IRReaches protoHkdfExpandMultiIR (hkdfExpandCallees pl F shaInv) ab
      (ExpandIRPost F shaInv hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info okmLen args ab)
      2 [.i64 (BitVec.ofNat 64 pos), .i64 1#64, .i64 okmPtr, .i64 (BitVec.ofNat 64 chunk1),
         .i64 (BitVec.ofNat 64 (okmLen - chunk1)), .i64 hkdfPtr, .i64 infoCellPtr]
      (ExpandCallerFrame F hkdfPtr infoCellPtr infoPtr dqHkdf dqCell dqInfo prk info bufPad0 ∗
        ptsToUninit okmPtr okmLen ∗ shaInv ∗ ptsToUninit (ab 0) 32 ∗
        ptsTo (ab 0 + 32#64) .full (info.drop (64 * nblk)) ∗
        ptsTo (ab 0 + 32#64 + BitVec.ofNat 64 pos) .full padMid ∗
        ptsToU8 (ab 0 + 95#64) .full (BitVec.ofNat 8 pos) ∗
        ptsTo (ab 0 + 96#64) .full (shaStateBytes ((chunks64 (info.take (64 * nblk))).foldl F (F sha256IV (hmacIpadBlock F prk)))) ∗
        ptsToU64 (ab 0 + 128#64) .full (BitVec.ofNat 64 (1 + nblk)) ∗
        ptsTo (ab 0 + 136#64) .full (shaStateBytes (F sha256IV (hmacOpadBlock F prk))) ∗
        ptsToU64 (ab 0 + 168#64) .full 1#64 ∗
        ptsToUninit (ab 0 + 176#64) 32 ∗ ptsToU8 (ab 0 + 208#64) .full 1#8 ∗
        ptsToUninit (ab 0 + 209#64) 143 ∗ ptsToUninit (ab 0 + 352#64) 16)
      (tailPost := tailPost) := by
  dsimp only; set nblk := info.length / 64; set pos := info.length % 64
  have hremLen : (info.drop (64 * nblk)).length = pos := by simp [nblk, pos]; omega
  obtain ⟨hdB, tlPad, hpadCons⟩ : ∃ b tl, padMid = b :: tl := List.exists_cons_of_ne_nil (by intro hn; simp [hn] at hpadMid; omega)
  have hpadTailLen : tlPad.length = 63 - (info ++ [1#8]).length % 64 := by
    rw [show (info ++ [1#8]).length % 64 = pos + 1 by simp [pos]; omega]; simp [hpadCons] at hpadMid; omega
  have hspPad : ptsTo (ab 0 + 32#64 + BitVec.ofNat 64 pos) .full padMid =
      (ptsTo (ab 0 + 32#64 + BitVec.ofNat 64 pos) .full [hdB] ∗
        ptsTo (ab 0 + 32#64 + BitVec.ofNat 64 (pos + 1)) .full tlPad) := by
    have htl : tlPad.length + 1 = 63 - pos := by simpa [hpadCons] using hpadMid
    rw [hpadCons, show hdB :: tlPad = [hdB] ++ tlPad from rfl, ptsTo_append (by simp; omega), List.length_singleton,
        show (ab 0 + 32#64 + BitVec.ofNat 64 pos) + 1#64 = ab 0 + 32#64 + BitVec.ofNat 64 (pos + 1) by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]]
  exp_blk
  refine wpOps_store8 (oldB := hdB) (by rw [hspPad]; ir_pull_frame) ?_; ir_pure
  have hdiv1 : (info ++ [1#8]).length / 64 = nblk := by simp [nblk]; omega
  have hmod1 : (info ++ [1#8]).length % 64 = pos + 1 := by simp [pos]; omega
  have hmgRem := ptsTo_merge_at (ab 0 + 32#64) .full (info.drop (64 * nblk)) [1#8] pos hremLen (by simp; omega)
  rw [show BitVec.zeroExtend 64 ((BitVec.ofNat 64 pos).truncate 32 + 1#32) = BitVec.ofNat 64 ((info ++ [1#8]).length % 64) by
    rw [hmod1]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega]
  refine ir_bupd_sub (A := ptsToU8 (ab 0 + 208#64) .full 1#8 ∗ ptsToUninit (ab 0 + 209#64) 143)
    (by ir_pull_frame) (by
      unfold ptsToU8; rw [show ab 0 + 209#64 = (ab 0 + 208#64) + 1#64 by rw [AtomSep.atomAddr_add_off_add]]
      exact demote_byte_208 (ab 0 + 208#64) 1#8) ?_
  refine IRReaches.conseq ?_ (expand_iter1_from_ir9 F shaInv
    hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info bufPad0 tlPad okmLen ab hab
    hhkdfAl hhkdfNw hokm1 hokmMax hokmNw hinfoNw hinfoMax hpad0 hpadTailLen (BitVec.ofNat 8 pos))
  rw [hdiv1, hmod1, List.drop_append_of_le_length (Nat.mul_div_le info.length 64),
      List.take_append_of_le_length (Nat.mul_div_le info.length 64), ← hmgRem]; sep_perm

private theorem expand_iter1_ir8 {pl : LinkPlacement} (F : ShaCompress) (shaInv : SepProp)
    (hkdfPtr infoCellPtr infoPtr okmPtr : BitVec 64) (dqHkdf dqCell dqInfo : Dfrac)
    (prk info bufPad0 padMid : List (BitVec 8)) (okmLen : Nat) {args : List Val}
    (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}
    (hab : AllocaBaseOk [368] ab)
    (hhkdfAl : hkdfPtr.toNat % 4 = 0) (hhkdfNw : hkdfPtr.toNat + 144 ≤ 2 ^ 64)
    (hokm1 : 1 ≤ okmLen) (hokmMax : okmLen ≤ 8160) (hokmNw : okmPtr.toNat + okmLen ≤ 2 ^ 64)
    (hinfoNw : infoPtr.toNat + info.length ≤ 2 ^ 64) (hinfoMax : info.length < 2 ^ 59)
    (hpad0 : bufPad0.length = 63) (heq63 : info.length % 64 = 63)
    (hpadMid : padMid.length = 63 - info.length % 64) :
    let chunk1 := min okmLen 32; let nblk := info.length / 64
    IRReaches protoHkdfExpandMultiIR (hkdfExpandCallees pl F shaInv) ab
      (ExpandIRPost F shaInv hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info okmLen args ab)
      8 [.i64 63#64, .i64 okmPtr, .i64 (BitVec.ofNat 64 chunk1),
         .i64 (BitVec.ofNat 64 (okmLen - chunk1)), .i64 hkdfPtr, .i64 infoCellPtr]
      (ExpandCallerFrame F hkdfPtr infoCellPtr infoPtr dqHkdf dqCell dqInfo prk info bufPad0 ∗
        ptsToUninit okmPtr okmLen ∗ shaInv ∗ ptsToUninit (ab 0) 32 ∗
        ptsTo (ab 0 + 32#64) .full (info.drop (64 * nblk)) ∗
        ptsTo (ab 0 + 32#64 + 63#64) .full padMid ∗
        ptsToU8 (ab 0 + 95#64) .full 63#8 ∗
        ptsTo (ab 0 + 96#64) .full (shaStateBytes ((chunks64 (info.take (64 * nblk))).foldl F (F sha256IV (hmacIpadBlock F prk)))) ∗
        ptsToU64 (ab 0 + 128#64) .full (BitVec.ofNat 64 (1 + nblk)) ∗
        ptsTo (ab 0 + 136#64) .full (shaStateBytes (F sha256IV (hmacOpadBlock F prk))) ∗
        ptsToU64 (ab 0 + 168#64) .full 1#64 ∗
        ptsToUninit (ab 0 + 176#64) 32 ∗ ptsToU8 (ab 0 + 208#64) .full 1#8 ∗
        ptsToUninit (ab 0 + 209#64) 143 ∗ ptsToUninit (ab 0 + 352#64) 16)
      (tailPost := tailPost) := by
  dsimp only; obtain ⟨_, ha368, ha_k⟩ := alloca368_facts hab
  have h32_n := (ha_k 32 (by decide)).1; have h96_n := (ha_k 96 (by decide)).1
  have h96_a := (ha_k 96 (by decide)).2 (by decide); have h208_n := (ha_k 208 (by decide)).1
  set nblk := info.length / 64; set rem := info.drop (64 * nblk)
  have hremLen : rem.length = 63 := by simp [rem, nblk]; omega
  have hpadNil : padMid = [] := List.eq_nil_of_length_eq_zero (by omega)
  exp_blk
  refine wpOps_bupd_sub (A := ptsToU8 (ab 0 + 95#64) .full 63#8) (by ir_pull_frame)
    (by unfold ptsToU8; exact ptsTo_demote_eq (ab 0 + 95#64) [63#8] (n := 1) rfl) ?_
  refine wpOps_call_memcpy (dst := ab 0 + 95#64) (src := ab 0 + 208#64) (srcBs := [1#8]) (n := 1)
    (by simp [envGet, BitVec.add_assoc]) (by simp [envGet]) (by simp [envGet]; rfl) rfl
    ⟨rfl, by have := (ha_k 95 (by decide)).1; omega, by omega⟩ (by unfold ptsToU8; ir_pull_frame) fun _ => ?_; ir_pure
  refine wpOps_load64 (v := BitVec.ofNat 64 (1 + nblk)) (by simp [envGet, BitVec.add_assoc]; ir_pull_frame) ?_; ir_pure
  refine wpOps_store64 (oldV := BitVec.ofNat 64 (1 + nblk)) (by simp [envGet, BitVec.add_assoc]; ir_pull_frame) ?_; ir_pure
  have hblk64 : (ptsTo (ab 0 + 32#64) .full rem ∗ ptsTo (ab 0 + 95#64) .full [1#8]) = ptsTo (ab 0 + 32#64) .full (rem ++ [1#8]) := by
    rw [show ab 0 + 95#64 = (ab 0 + 32#64) + 63#64 by rw [BitVec.add_assoc]; rfl]
    exact ptsTo_merge_at (ab 0 + 32#64) .full rem [1#8] 63 hremLen (by decide)
  refine wpOps_call_sha256 (stPtr := ab 0 + 96#64) (blkPtr := ab 0 + 32#64) (n := 1) (bs := rem ++ [1#8])
    (by simp [envGet]) (by simp [envGet]) rfl
    ⟨Nat.le_refl 1, by decide, by simp [hremLen], h96_a, by omega, by simp [hremLen]; omega⟩
    (by rw [← hblk64]; ir_pull_frame) ?_; ir_pure
  have hdiv1 : (info ++ [1#8]).length / 64 = nblk + 1 := by simp [nblk]; omega
  have hmod1 : (info ++ [1#8]).length % 64 = 0 := by simp; omega
  have hpadR : rem.length = 63 - (info ++ [1#8]).length % 64 := by rw [hmod1]; omega
  have hdrop1 : (info ++ [1#8]).drop (64 * ((info ++ [1#8]).length / 64)) = [] := by
    rw [hdiv1]; exact List.drop_eq_nil_of_le (by simp [nblk]; omega)
  have hst1 : (chunks64 ((info ++ [1#8]).take (64 * (nblk + 1)))).foldl F (F sha256IV (hmacIpadBlock F prk)) =
      (chunks64 (rem ++ [1#8])).foldl F ((chunks64 (info.take (64 * nblk))).foldl F (F sha256IV (hmacIpadBlock F prk))) := by
    have hl : (info ++ [1#8]).length = 64 * (nblk + 1) := by simp [nblk]; omega
    rw [show (info ++ [1#8]).take (64 * (nblk + 1)) = info.take (64 * nblk) ++ (rem ++ [1#8]) by
      rw [← hl, List.take_length, ← List.append_assoc, List.take_append_drop],
      CryptoHmacInit.chunks64_append_of_dvd _ _ (by rw [List.length_take_of_le (by omega)]; omega), List.foldl_append]
  have hnblk1 : BitVec.ofNat 64 (1 + nblk) + 1#64 = BitVec.ofNat 64 (1 + (nblk + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
  rw [show BitVec.zeroExtend 64 0#32 = BitVec.ofNat 64 ((info ++ [1#8]).length % 64) by rw [hmod1]; rfl]
  refine ir_bupd_sub (A := ptsTo (ab 0 + 208#64) .full [1#8] ∗ ptsToUninit (ab 0 + 209#64) 143)
    (by ir_pull_frame) (by
      rw [show ab 0 + 209#64 = (ab 0 + 208#64) + 1#64 by rw [AtomSep.atomAddr_add_off_add]]
      exact demote_byte_208 (ab 0 + 208#64) 1#8) ?_
  refine IRReaches.conseq ?_ (expand_iter1_from_ir9 F shaInv
    hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info bufPad0 rem okmLen ab hab
    hhkdfAl hhkdfNw hokm1 hokmMax hokmNw hinfoNw hinfoMax hpad0 hpadR 1#8)
  rw [hpadNil, ← hblk64, hdrop1, hdiv1, hmod1, hst1, hnblk1, BitVec.add_zero,
      show ab 0 + 32#64 + 96#64 = ab 0 + 128#64 by rw [BitVec.add_assoc]; rfl]
  simp only [ptsTo_nil]; unfold ptsToU8; sep_perm

private theorem expand_iter1_ir3 {pl : LinkPlacement} (F : ShaCompress) (shaInv : SepProp)
    (hkdfPtr infoCellPtr infoPtr okmPtr : BitVec 64) (dqHkdf dqCell dqInfo : Dfrac)
    (prk info bufPad0 : List (BitVec 8)) (okmLen : Nat) {args : List Val}
    (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp} (hab : AllocaBaseOk [368] ab)
    (hhkdfAl : hkdfPtr.toNat % 4 = 0) (hhkdfNw : hkdfPtr.toNat + 144 ≤ 2 ^ 64)
    (hokm1 : 1 ≤ okmLen) (hokmMax : okmLen ≤ 8160) (hokmNw : okmPtr.toNat + okmLen ≤ 2 ^ 64)
    (hinfoNw : infoPtr.toNat + info.length ≤ 2 ^ 64) (hinfoMax : info.length < 2 ^ 59)
    (hpad0 : bufPad0.length = 63) (hge64 : 64 ≤ info.length) :
    IRReaches protoHkdfExpandMultiIR (hkdfExpandCallees pl F shaInv) ab
      (ExpandIRPost F shaInv hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info okmLen args ab)
      3 [.i64 0#64, .i64 (BitVec.ofNat 64 info.length), .i64 infoPtr, .i64 64#64,
         .i64 (BitVec.ofNat 64 info.length - 64#64), .i64 (BitVec.ofNat 64 okmLen),
         .i64 (BitVec.ofNat 64 (min okmLen 32)), .i64 okmPtr, .i64 hkdfPtr, .i64 infoCellPtr]
      (ptsTo (ab 0 + 32#64) .full bufPad0 ∗ ptsToU8 (ab 0 + 95#64) .full 0#8 ∗
        ptsTo (ab 0 + 96#64) .full (shaStateBytes (F sha256IV (hmacIpadBlock F prk))) ∗
        ptsToU64 (ab 0 + 128#64) .full 1#64 ∗
        ptsTo (ab 0 + 136#64) .full (shaStateBytes (F sha256IV (hmacOpadBlock F prk))) ∗
        ptsToU64 (ab 0 + 168#64) .full 1#64 ∗
        ptsToUninit (ab 0 + 208#64) 144 ∗ ptsToUninit (ab 0 + 176#64) 32 ∗ ptsToUninit (ab 0 + 352#64) 16 ∗
        ExpandCallerFrame F hkdfPtr infoCellPtr infoPtr dqHkdf dqCell dqInfo prk info bufPad0 ∗
        ptsToUninit okmPtr okmLen ∗ shaInv ∗ ptsToUninit (ab 0) 32)
      (tailPost := tailPost) := by
  obtain ⟨_, ha368, ha_k⟩ := alloca368_facts hab
  have h32_n := (ha_k 32 (by decide)).1; have h96_n := (ha_k 96 (by decide)).1
  have h96_a := (ha_k 96 (by decide)).2 (by decide)
  set chunk1 := min okmLen 32
  have hsubOkm : BitVec.ofNat 64 okmLen - BitVec.ofNat 64 chunk1 = BitVec.ofNat 64 (okmLen - chunk1) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, BitVec.toNat_ofNat]; omega)]
    simp [BitVec.toNat_ofNat]; omega
  exp_blk; ir_branch hpos0
  · exp_blk
    rw [bv_lsr6_eq (by omega), bv_and_align64_eq (by omega), bv_and_mod64_eq (by omega)]
    set nblk := info.length / 64; set pos := info.length % 64; set rem := info.drop (64 * nblk)
    have hnblk1 : 1 ≤ nblk := by omega
    have hpos64 : pos < 64 := Nat.mod_lt _ (by decide)
    have hremLen : rem.length = pos := by simp [rem, nblk, pos]; omega
    ir_branch hnz
    · exfalso; have h := congrArg BitVec.toNat (beq_iff_eq.mp hnz); simp [BitVec.toNat_ofNat] at h; omega
    · exp_blk
      refine wpOps_load64 (v := 1#64) (by simp [envGet, BitVec.add_assoc]; ir_pull_frame) ?_; ir_pure
      refine wpOps_store64 (oldV := 1#64) (by simp [envGet, BitVec.add_assoc]; ir_pull_frame) ?_; ir_pure
      have hinfoSp := ptsTo_split_at infoPtr dqInfo info (64 * nblk) (Nat.mul_div_le _ 64) (by omega)
      refine wpOps_call_sha256 (stPtr := ab 0 + 96#64) (blkPtr := infoPtr) (n := nblk) (bs := info.take (64 * nblk))
        (by simp [envGet]) rfl rfl
        ⟨hnblk1, by omega, List.length_take_of_le (Nat.mul_div_le _ 64), h96_a, by omega,
          by rw [List.length_take_of_le (Nat.mul_div_le _ 64)]; omega⟩
        (by dsimp only [ExpandCallerFrame]; rw [hinfoSp]; ir_pull_frame) ?_; ir_pure
      exp_blk
      refine wpOps_store8 (oldB := 0#8) (by ir_pull_frame) ?_; ir_pure
      have htrPos : ((BitVec.ofNat 64 pos).truncate 32).truncate 8 = BitVec.ofNat 8 pos := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
      have hsp208_1 : ptsToUninit (ab 0 + 208#64) 144 = (ptsToUninit (ab 0 + 208#64) 1 ∗ ptsToUninit (ab 0 + 209#64) 143) := by
        rw [show (144 : Nat) = 1 + 143 from rfl, ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add]
      refine wpOps_sub (A := ptsToUninit (ab 0 + 208#64) 144) (by ir_pull_frame) (Entails.of_eq hsp208_1) ?_
      refine wpOps_bupd_sub (A := ptsTo (ab 0 + 32#64) .full bufPad0) (by ir_pull_frame)
        (demote_take_at (ab 0 + 32#64) bufPad0 pos (by omega) (by omega)) ?_
      have hremNw : (infoPtr + BitVec.ofNat 64 (64 * nblk)).toNat + rem.length ≤ 2 ^ 64 := by
        rcases Nat.eq_zero_or_pos pos with hp0 | hppos
        · rw [hremLen, hp0, Nat.add_zero]; exact Nat.le_of_lt (BitVec.isLt _)
        · have hdm : 64 * nblk + pos = info.length := Nat.div_add_mod info.length 64
          rw [show (infoPtr + BitVec.ofNat 64 (64 * nblk)).toNat = infoPtr.toNat + 64 * nblk by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 64 * nblk < 2 ^ 64), Nat.mod_eq_of_lt (by omega)],
            hremLen]; omega
      refine wpOps_call_memcpy (dst := ab 0 + 32#64) (src := infoPtr + BitVec.ofNat 64 (64 * nblk))
        (srcBs := rem) (n := pos) (by simp [envGet]) rfl rfl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
        ⟨hremLen, by omega, by rw [← hremLen]; exact hremNw⟩ (by ir_pull_frame) fun _ => ?_; ir_pure
      refine wpOps_load8_u8 (addr := ab 0 + 95#64) (b := BitVec.ofNat 8 pos) (by simp [envGet])
        (by unfold ptsToU8; rw [htrPos]; ir_pull_frame) ?_; ir_pure
      refine wpOps_store8_uninit_at (addr := ab 0 + 208#64) (newV := 1#8) (by simp [envGet, BitVec.add_assoc]) rfl (by ir_pull_frame) ?_; ir_pure
      have hpos64E : BitVec.zeroExtend 64 ((BitVec.ofNat 8 pos).zeroExtend 32) = BitVec.ofNat 64 pos := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
      have h1n : (1#64 : BitVec 64) + BitVec.ofNat 64 nblk = BitVec.ofNat 64 (1 + nblk) := by rw [← BitVec.ofNat_add]
      rw [hsubOkm, hpos64E]; ir_branch_bv hne63
      · have hlt63 : pos < 63 := by
          by_contra hge; exact (bne_iff_ne.mp hne63) (by simp [show pos = 63 by omega])
        refine IRReaches.conseq ?_ (expand_iter1_ir2 F shaInv hkdfPtr infoCellPtr infoPtr okmPtr
          dqHkdf dqCell dqInfo prk info bufPad0 (bufPad0.drop pos) okmLen ab hab
          hhkdfAl hhkdfNw hokm1 hokmMax hokmNw hinfoNw hinfoMax hpad0 hlt63 (by simp [hpad0, pos]))
        dsimp only [ExpandCallerFrame]
        rw [hinfoSp, h1n, show ab 0 + 32#64 + 96#64 = ab 0 + 128#64 by rw [BitVec.add_assoc]; rfl]
        sep_cancel
      · have heq63 : pos = 63 := by
          have ht := congrArg BitVec.toNat (bne_eq_false_iff_eq.mp hne63)
          rw [BitVec.toNat_setWidth_of_le (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
          change pos = 63 at ht; exact ht
        rw [show BitVec.ofNat 64 pos = 63#64 by rw [heq63]]
        refine IRReaches.conseq ?_ (expand_iter1_ir8 F shaInv hkdfPtr infoCellPtr infoPtr okmPtr
          dqHkdf dqCell dqInfo prk info bufPad0 (bufPad0.drop pos) okmLen ab hab
          hhkdfAl hhkdfNw hokm1 hokmMax hokmNw hinfoNw hinfoMax hpad0 heq63 (by simp [hpad0, pos]))
        dsimp only [ExpandCallerFrame]
        rw [hinfoSp, h1n, heq63, show ab 0 + 32#64 + 96#64 = ab 0 + 128#64 by rw [BitVec.add_assoc]; rfl]
        sep_cancel
  · exfalso; simp at hpos0

private theorem expand_iter1_ir1 {pl : LinkPlacement} (F : ShaCompress) (shaInv : SepProp)
    (hkdfPtr infoCellPtr infoPtr okmPtr : BitVec 64) (dqHkdf dqCell dqInfo : Dfrac)
    (prk info bufPad0 : List (BitVec 8)) (okmLen : Nat) {args : List Val}
    (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp} (hab : AllocaBaseOk [368] ab)
    (hhkdfAl : hkdfPtr.toNat % 4 = 0) (hhkdfNw : hkdfPtr.toNat + 144 ≤ 2 ^ 64)
    (hokm1 : 1 ≤ okmLen) (hokmMax : okmLen ≤ 8160) (hokmNw : okmPtr.toNat + okmLen ≤ 2 ^ 64)
    (hinfoNw : infoPtr.toNat + info.length ≤ 2 ^ 64) (hinfoMax : info.length < 2 ^ 59)
    (hpad0 : bufPad0.length = 63) (hlt64 : info.length < 64) :
    IRReaches protoHkdfExpandMultiIR (hkdfExpandCallees pl F shaInv) ab
      (ExpandIRPost F shaInv hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info okmLen args ab)
      1 [.i64 0#64, .i64 infoPtr, .i64 (BitVec.ofNat 64 info.length), .i64 (BitVec.ofNat 64 okmLen),
         .i64 (BitVec.ofNat 64 (min okmLen 32)), .i64 okmPtr, .i64 hkdfPtr, .i64 infoCellPtr]
      (ptsTo (ab 0 + 32#64) .full bufPad0 ∗ ptsToU8 (ab 0 + 95#64) .full 0#8 ∗
        ptsTo (ab 0 + 96#64) .full (shaStateBytes (F sha256IV (hmacIpadBlock F prk))) ∗
        ptsToU64 (ab 0 + 128#64) .full 1#64 ∗
        ptsTo (ab 0 + 136#64) .full (shaStateBytes (F sha256IV (hmacOpadBlock F prk))) ∗
        ptsToU64 (ab 0 + 168#64) .full 1#64 ∗
        ptsToUninit (ab 0 + 208#64) 144 ∗ ptsToUninit (ab 0 + 176#64) 32 ∗ ptsToUninit (ab 0 + 352#64) 16 ∗
        ExpandCallerFrame F hkdfPtr infoCellPtr infoPtr dqHkdf dqCell dqInfo prk info bufPad0 ∗
        ptsToUninit okmPtr okmLen ∗ shaInv ∗ ptsToUninit (ab 0) 32)
      (tailPost := tailPost) := by
  obtain ⟨_, ha368, ha_k⟩ := alloca368_facts hab
  have h32_n := (ha_k 32 (by decide)).1; set chunk1 := min okmLen 32
  have hsubOkm : BitVec.ofNat 64 okmLen - BitVec.ofNat 64 chunk1 = BitVec.ofNat 64 (okmLen - chunk1) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, BitVec.toNat_ofNat]; omega)]
    simp [BitVec.toNat_ofNat]; omega
  have hsp208_1 : ptsToUninit (ab 0 + 208#64) 144 = (ptsToUninit (ab 0 + 208#64) 1 ∗ ptsToUninit (ab 0 + 209#64) 143) := by
    rw [show (144 : Nat) = 1 + 143 from rfl, ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add]
  exp_blk
  refine wpOps_sub (A := ptsToUninit (ab 0 + 208#64) 144) (by ir_pull_frame) (Entails.of_eq hsp208_1) ?_
  refine wpOps_bupd_sub (A := ptsTo (ab 0 + 32#64) .full bufPad0) (by ir_pull_frame)
    (demote_take_at (ab 0 + 32#64) bufPad0 info.length (by omega) (by omega)) ?_
  refine wpOps_call_memcpy (dst := ab 0 + 32#64) (src := infoPtr) (srcBs := info) (n := info.length)
    (by simp [envGet]) rfl rfl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    ⟨rfl, by omega, hinfoNw⟩ (by exp_pull) fun _ => ?_; ir_pure
  refine wpOps_store8 (oldB := 0#8) (by ir_pull_frame) ?_; ir_pure
  refine wpOps_store8_uninit_at (addr := ab 0 + 208#64) (newV := 1#8) (by simp [envGet, BitVec.add_assoc]) rfl (by ir_pull_frame) ?_; ir_pure
  have htrI : (BitVec.truncate 32 (0#64 : BitVec 64) + (BitVec.ofNat 64 info.length).truncate 32) &&& 255#32 =
      BitVec.ofNat 32 info.length := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
    rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have htr8I : ((BitVec.truncate 32 (0#64 : BitVec 64) + (BitVec.ofNat 64 info.length).truncate 32).truncate 8) =
      BitVec.ofNat 8 info.length := by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
  have hzxI : BitVec.zeroExtend 64 (BitVec.ofNat 32 info.length) = BitVec.ofNat 64 info.length := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
  have hdiv0 : info.length / 64 = 0 := Nat.div_eq_of_lt hlt64
  have hmod0 : info.length % 64 = info.length := Nat.mod_eq_of_lt hlt64
  rw [htrI, hzxI, hsubOkm]; ir_branch_bv heq63_br
  · have heq63 : info.length = 63 := by
      have ht := congrArg BitVec.toNat (beq_iff_eq.mp heq63_br)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; change info.length = 63 at ht; exact ht
    have heq63m : info.length % 64 = 63 := by rw [hmod0, heq63]
    rw [show BitVec.ofNat 64 info.length = 63#64 by rw [heq63]]
    refine IRReaches.conseq ?_ (expand_iter1_ir8 F shaInv hkdfPtr infoCellPtr infoPtr okmPtr
      dqHkdf dqCell dqInfo prk info bufPad0 (bufPad0.drop info.length) okmLen ab hab
      hhkdfAl hhkdfNw hokm1 hokmMax hokmNw hinfoNw hinfoMax hpad0 heq63m (by simp [hpad0, hmod0]))
    dsimp only [ExpandCallerFrame]
    rw [hdiv0, Nat.mul_zero, List.drop_zero, List.take_zero, chunks64_of_length_lt (by simp), List.foldl_nil,
        show BitVec.truncate 8 (BitVec.truncate 32 (0#64 : BitVec 64) + BitVec.truncate 32 (63#64 : BitVec 64)) = 63#8 from rfl,
        show BitVec.ofNat 64 (1 + 0) = 1#64 from rfl, show BitVec.ofNat 64 info.length = 63#64 by rw [heq63]]
    unfold ptsToU8; sep_cancel
  · have hlt63 : info.length % 64 < 63 := by
      rw [hmod0]; by_contra hge; exact (beq_eq_false_iff_ne.mp heq63_br) (by rw [show info.length = 63 by omega])
    rw [← hmod0]
    refine IRReaches.conseq ?_ (expand_iter1_ir2 F shaInv hkdfPtr infoCellPtr infoPtr okmPtr
      dqHkdf dqCell dqInfo prk info bufPad0 (bufPad0.drop info.length) okmLen ab hab
      hhkdfAl hhkdfNw hokm1 hokmMax hokmNw hinfoNw hinfoMax hpad0 hlt63 (by simp [hpad0, hmod0]))
    dsimp only [ExpandCallerFrame]
    rw [hdiv0, Nat.mul_zero, List.drop_zero, List.take_zero, chunks64_of_length_lt (by simp), List.foldl_nil,
        hmod0, htr8I, show BitVec.ofNat 64 (1 + 0) = 1#64 from rfl]
    unfold ptsToU8; sep_cancel

private theorem hkdf_expand_ir_ok {pl : LinkPlacement} (F : ShaCompress) (shaInv : SepProp)
    (hkdfPtr infoCellPtr infoPtr okmPtr : BitVec 64) (dqHkdf dqCell dqInfo : Dfrac)
    (prk info : List (BitVec 8)) (okmLen : Nat) :
    IRFnOkAlloca protoHkdfExpandMultiIR (hkdfExpandCallees pl F shaInv)
      (abiCallSpec 4 1 (hkdfExpandMultiInfoSpec F shaInv hkdfPtr infoCellPtr infoPtr okmPtr
        dqHkdf dqCell dqInfo prk info okmLen)) := by
  apply irFnOkAlloca_abi4; intro ab a0 a1 a2 a3 hab
  have hab' : AllocaBaseOk [368] ab := hab
  refine IRReaches.conseq (P' :=
    ⌜a0 = hkdfPtr ∧ a1 = infoCellPtr ∧ a2 = okmPtr ∧ a3 = BitVec.ofNat 64 okmLen ∧
      1 ≤ okmLen ∧ okmLen ≤ 8160 ∧ hkdfPtr.toNat % 4 = 0 ∧ hkdfPtr.toNat + 144 ≤ 2 ^ 64 ∧
      infoCellPtr.toNat + 16 ≤ 2 ^ 64 ∧ infoPtr.toNat + info.length ≤ 2 ^ 64 ∧
      info.length < 2 ^ 59 ∧ okmPtr.toNat + okmLen ≤ 2 ^ 64⌝ ∗
    (HmacSha256At F hkdfPtr dqHkdf prk [] ∗ ptsToU64 infoCellPtr dqCell infoPtr ∗
      ptsToU64 (infoCellPtr + 8#64) dqCell (BitVec.ofNat 64 info.length) ∗
      ptsTo infoPtr dqInfo info ∗ ptsToUninit okmPtr okmLen ∗ shaInv ∗ ptsToUninit (ab 0) 368))
    (by dsimp only [hkdfExpandMultiInfoSpec]; rw [show protoHkdfExpandMultiIR.allocas = [368] from rfl]
        dsimp only [allocasUninit]; sep_perm) ?_
  refine IRReaches.pure_left fun ⟨hx0, hx1, hx2, hx3, hokm1, hokmMax, hhkdfAl, hhkdfNw, _, hinfoNw, hinfoMax, hokmNw⟩ => ?_
  subst a0 a1 a2 a3; obtain ⟨_, ha368, ha_k⟩ := alloca368_facts hab'
  have h32_n := (ha_k 32 (by decide)).1; have h96_n := (ha_k 96 (by decide)).1
  have h96_a := (ha_k 96 (by decide)).2 (by decide)
  refine IRReaches.conseq (P' := ∃ₛ bufPad0 : List (BitVec 8),
    ⌜hkdfPtr.toNat % 4 = 0 ∧ hkdfPtr.toNat + 144 ≤ 2 ^ 64 ∧ bufPad0.length = 63 - ([] : List (BitVec 8)).length % 64⌝ ∗
    ExpandCallerFrame F hkdfPtr infoCellPtr infoPtr dqHkdf dqCell dqInfo prk info bufPad0 ∗
    ptsToUninit okmPtr okmLen ∗ shaInv ∗ ptsToUninit (ab 0) 32 ∗
    ptsToUninit (ab 0 + 32#64) 144 ∗ ptsToUninit (ab 0 + 176#64) 32 ∗
    ptsToUninit (ab 0 + 208#64) 144 ∗ ptsToUninit (ab 0 + 352#64) 16) ?_ ?_
  · dsimp only [HmacSha256At]; simp only [sepExists_sepConj_left]; refine AtomSep.sepExists_mono fun _ => ?_
    rw [show (368 : Nat) = 32 + (144 + (32 + (144 + 16))) from rfl,
        ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
    simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]; dsimp only [ExpandCallerFrame]; sep_cancel
  refine IRReaches.exists_left fun bufPad0 => IRReaches.pure_left fun ⟨_, _, hpad0'⟩ => ?_
  have hpad0 : bufPad0.length = 63 := by simpa using hpad0'
  set bs0 := hmacSha256Bytes F prk [] bufPad0
  have hbs0 : bs0.length = 144 := hmacSha256Bytes_length F prk [] bufPad0 hpad0'
  have hspWork := ptsToUninit_split_ir0_work (ab 0 + 32#64); have hspScr := ptsToUninit_split_scratch (ab 0 + 208#64)
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hspWork hspScr
  exp_blk
  dsimp only [ExpandCallerFrame]; rw [show hmacSha256Bytes F prk [] bufPad0 = bs0 from rfl]
  refine wpOps_sub (A := ptsToUninit (ab 0 + 32#64) 144) (by ir_pull_frame) (Entails.of_eq hspWork) ?_
  refine wpOps_sub (A := ptsToUninit (ab 0 + 208#64) 144) (by ir_pull_frame) (Entails.of_eq hspScr) ?_
  exp_loadQ bs0, 104; exp_loadQ bs0, 120
  refine wpOps_load64_slice_val (bs := bs0) (off := 136) (v := 1#64) (by omega) (by omega)
    (bs0_u64_136 F prk bufPad0 hpad0) (by ir_pull_frame) (by simp [envGet]) ?_; ir_pure
  refine wpOps_load64_slice_val (bs := bs0) (off := 96) (v := 1#64) (by omega) (by omega)
    (bs0_u64_96 F prk bufPad0 hpad0) (by ir_pull_frame) (by simp [envGet]) ?_; ir_pure
  exp_storeQ (ab 0 + 248#64)
  refine wpOps_loadPair64_at (addr := infoCellPtr) (dq := dqCell) (v1 := infoPtr) (v2 := BitVec.ofNat 64 info.length)
    (by simp [envGet]) (by ir_pull_frame) ?_; ir_pure
  exp_storeQ (ab 0 + 264#64)
  refine wpOps_store64_uninit_at (addr := ab 0 + 280#64) (newV := 1#64) (by simp [envGet, BitVec.add_assoc]) rfl (by ir_pull_frame) ?_; ir_pure
  exp_loadPQ bs0, 64
  have h40 : ((bs0.drop 104).take 40).length = 40 := by simp; omega
  have h48 : ((bs0.drop 96).take 48).length = 48 := by simp; omega
  have hm40 : (ptsTo (ab 0 + 248#64) .full (leBytes128 (word128OfBytesLE ((bs0.drop 104).take 16) 0)) ∗
      ptsTo (ab 0 + 264#64) .full (leBytes128 (word128OfBytesLE ((bs0.drop 120).take 16) 0)) ∗
      ptsToU64 (ab 0 + 280#64) .full 1#64) = ptsTo (ab 0 + 248#64) .full ((bs0.drop 104).take 40) := by
    simp only [leBytes128_chunk (by omega : 104 + 16 ≤ bs0.length), leBytes128_chunk (by omega : 120 + 16 ≤ bs0.length)]
    have h := ptsTo_merge_tail40 (ab 0 + 248#64) bs0 hbs0; simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at h
    rw [show (bs0.drop 136).take 8 = leBytes64 1#64 from bs0_u64_136 F prk bufPad0 hpad0] at h
    rw [← h]; unfold ptsToU64; sep_perm
  refine wpOps_sub (A := ptsTo (ab 0 + 248#64) .full ((bs0.drop 104).take 40)) (by rw [← hm40]; ir_pull_frame) Entails.rfl ?_
  exp_loadPQ ((bs0.drop 104).take 40), 8
  refine wpOps_store64_uninit_at (addr := ab 0 + 240#64) (newV := 1#64) (by simp [envGet, BitVec.add_assoc]) rfl (by ir_pull_frame) ?_; ir_pure
  exp_storePQ (ab 0 + 208#64)
  have hm48 : (ptsToU64 (ab 0 + 240#64) .full 1#64 ∗ ptsTo (ab 0 + 248#64) .full ((bs0.drop 104).take 40)) =
      ptsTo (ab 0 + 240#64) .full ((bs0.drop 96).take 48) := by
    have h := ptsTo_merge_tail48 (ab 0 + 240#64) bs0 hbs0; simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at h
    rw [show (bs0.drop 96).take 8 = leBytes64 1#64 from bs0_u64_96 F prk bufPad0 hpad0] at h
    rw [← h]; unfold ptsToU64; rfl
  refine wpOps_sub (A := ptsTo (ab 0 + 240#64) .full ((bs0.drop 96).take 48)) (by rw [← hm48]; ir_pull_frame) Entails.rfl ?_
  exp_loadQ ((bs0.drop 96).take 48), 0; exp_storePQ (ab 0 + 144#64)
  exp_loadPQ bs0, 32; exp_storeQ (ab 0 + 112#64); exp_storeQ (ab 0 + 128#64); exp_storePQ (ab 0 + 80#64)
  exp_loadPQ bs0, 0
  refine wpOps_load8_slice (base := ab 0 + 80#64) (bs := (bs0.drop 48).take 16) (off := 15) (by simp; omega) (by simp)
    (by rw [leBytes128_chunk (by omega : 48 + 16 ≤ bs0.length)]; ir_pull_frame)
    (by simp [envGet, BitVec.add_assoc]) ?_
  rw [bs0_byte_63 F prk bufPad0 hpad0]; ir_pure
  exp_storePQ (ab 0 + 48#64)
  refine wpOps_storeQ_uninit_at (addr := ab 0 + 32#64) (by simp [envGet]) rfl (by ir_pull_frame) ?_
  simp only [drop_take_drop_take bs0 104 8 16 40 (by decide), drop_take_drop_take bs0 104 24 16 40 (by decide),
    drop_take_drop_take bs0 96 0 16 48 (by decide), Nat.reduceAdd, AtomSep.atomAddr_add_off_add]
  have hmWork := ptsTo_merge_144_leBytes (ab 0 + 32#64) bs0 hbs0
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hmWork
  rw [leBytes128_chunk (by omega : 48 + 16 ≤ bs0.length)] at hmWork
  have hspBs0 : ptsTo (ab 0 + 32#64) .full bs0 =
      (ptsTo (ab 0 + 32#64) .full bufPad0 ∗ ptsToU8 (ab 0 + 95#64) .full 0#8 ∗
        ptsTo (ab 0 + 96#64) .full (shaStateBytes (F sha256IV (hmacIpadBlock F prk))) ∗
        ptsToU64 (ab 0 + 128#64) .full 1#64 ∗
        ptsTo (ab 0 + 136#64) .full (shaStateBytes (F sha256IV (hmacOpadBlock F prk))) ∗
        ptsToU64 (ab 0 + 168#64) .full 1#64) := by
    rw [hmacBytes_split F (ab 0 + 32#64) .full prk [] bufPad0 (by omega) hpad0']
    simp only [List.length_nil, Nat.zero_div, Nat.zero_mod, Nat.mul_zero, List.drop_nil, List.take_nil,
      chunks64_of_length_lt (by simp : ([] : List (BitVec 8)).length < 64), List.foldl_nil,
      ptsTo_nil, AtomSep.emp_sepConj, BitVec.add_zero, AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
  have hdem := demote_scratch_208 (ab 0 + 208#64) bs0 hbs0
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hdem
  refine wpOps_sub (A := ptsTo (ab 0 + 32#64) .full bs0) (by rw [← hmWork]; ir_pull_frame) (Entails.of_eq hspBs0) ?_
  refine wpOps_bupd_sub (A := ptsTo (ab 0 + 208#64) .full ((bs0.drop 64).take 16) ∗
      ptsTo (ab 0 + 224#64) .full ((bs0.drop 80).take 16) ∗
      ptsTo (ab 0 + 240#64) .full ((bs0.drop 96).take 48) ∗ ptsToUninit (ab 0 + 288#64) 64)
    (by simp only [leBytes128_chunk (by omega : 64 + 16 ≤ bs0.length),
          leBytes128_chunk (by omega : 80 + 16 ≤ bs0.length)]; ir_pull_frame) hdem ?_
  ir_pure; rw [csel_min32 hokmMax]
  have hz0 : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 0#8) = 0#64 := rfl
  ir_branch_bv hge
  · have hge64 : 64 ≤ info.length := by
      have h := of_decide_eq_true hge
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : info.length < 2 ^ 64)] at h; exact h
    rw [hz0, show BitVec.zeroExtend 64 64#32 - 0#64 = 64#64 from rfl]
    refine IRReaches.conseq (by dsimp only [ExpandCallerFrame]; sep_perm)
      (expand_iter1_ir3 (pl := pl) (args := [.i64 hkdfPtr, .i64 infoCellPtr, .i64 okmPtr, .i64 (BitVec.ofNat 64 okmLen)])
        F shaInv hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo
        prk info bufPad0 okmLen ab hab' hhkdfAl hhkdfNw hokm1 hokmMax hokmNw hinfoNw hinfoMax hpad0 hge64)
  · have hlt64 : info.length < 64 := by
      have h := of_decide_eq_false hge
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : info.length < 2 ^ 64)] at h; exact Nat.lt_of_not_ge h
    rw [hz0]
    refine IRReaches.conseq (by dsimp only [ExpandCallerFrame]; sep_perm)
      (expand_iter1_ir1 (pl := pl) (args := [.i64 hkdfPtr, .i64 infoCellPtr, .i64 okmPtr, .i64 (BitVec.ofNat 64 okmLen)])
        F shaInv hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo
        prk info bufPad0 okmLen ab hab' hhkdfAl hhkdfNw hokm1 hokmMax hokmNw hinfoNw hinfoMax hpad0 hlt64)

/-- `GenericHkdf<Hmac<Sha256>>::expand_multi_info` satisfies `hkdfExpandMultiInfoSpec` (`0-sorry`). -/
theorem hkdf_expand_multi_info_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (shaInv : SepProp)
    (hkdfPtr infoCellPtr infoPtr okmPtr : BitVec 64)
    (dqHkdf dqCell dqInfo : Dfrac)
    (prk info : List (BitVec 8)) (okmLen : Nat)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hven : ∀ id off, pl.veneerAt id off = none)
    (hsha256 : ∀ stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 shaInv stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr hkdfExpandMultiInfoAtom.id) ctx
      (hkdfExpandMultiInfoSpec F shaInv hkdfPtr infoCellPtr infoPtr okmPtr
        dqHkdf dqCell dqInfo prk info okmLen) :=
  liftFnAtom_abi_sound_withMaxCalleeStack_alloca
    hkdfExpandMultiInfoAtom protoHkdfExpandMultiMachCFG protoHkdfExpandMultiHints protoHkdfExpandMultiIR
    (hkdfExpandCallees pl F shaInv)
    (hkdfExpandMultiInfoSpec F shaInv hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info okmLen)
    4 1 4624
    (Entails.trans hcrypto (by unfold ProtocolCryptoCtx; sep_cancel))
    protoHkdfExpandMulti_decompiled protoHkdfExpandMulti_all64 rfl rfl rfl rfl
    ⟨fun _ => rfl, fun _ _ => rfl⟩
    (hkdfExpandCallees_ok F shaInv hcrypto hven hsha256 hmemcpy hmemset)
    (hkdf_expand_ir_ok F shaInv hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info okmLen)

end LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand
