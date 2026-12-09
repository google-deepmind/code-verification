/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KdfPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KdfHmacFin -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KdfHmacInit -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KdfUpdateBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.KdfExpandPure
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Loop
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.SpqrHkdfToSliceDecomp

/-!
# SPQR v1.6.0 `kdf::hkdf_to_slice` VDec Proof (`KdfExpand`)

Proves the end-to-end `0-sorry` contract `hkdf_to_slice_atom_ok` (`hkdfToSliceSpec`) for
`spqr::kdf::hkdf_to_slice` (`hkdfToSliceAtom`) via `ProofLib.VDec`
(`GeneratedLean.VDec.SpqrHkdfToSliceDecomp`) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.KdfExpand

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Dfrac Entails
  bupd_mono bupd_frame_r bupd_intro
  ptsTo ptsToU8 ptsToU64 ptsToUninit
  ptsTo_nil ptsTo_append ptsToUninit_add ptsToUninit_zero ptsTo_uninit_of_full
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_sepConj_left sepExists_intro pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.HMAC (ShaState sha256IV chunks64 hmacWith)
open CryptoVerification.LibsignalSpqrV1 (
  hkdfMaxOkmLen hkdfExtractBytes hkdfToSliceUnchecked length_hmacWith
)
open LibsignalBinary.Proofs.Spqr.Defs (extMemcpySym extSha256CompressSym)
open LibsignalBinary.Proofs.Spqr.KdfPure (
  shaStateBytes length_shaStateBytes sha256CompressSpec
  hmacIpad hmacOpad length_hmacIpad
  HmacSha256Bytes length_hmacSha256Bytes HmacSha256Own
  chunks64_of_lt foldl_chunks64_append_of_dvd foldl_chunks64_single
)
open LibsignalBinary.Proofs.Spqr.KdfExpandPure (
  hkdfBlockAt length_hkdfBlockAt hkdfExpandTail
  hkdfToSliceUnchecked_eq_expandTail okmLen_add_neg8161_ge okmLen_zero_add_neg8161_lt
)
open LibsignalBinary.Proofs.Spqr.KdfHmacFin (hmacFinalizeFixedAtom hmacFinalizeFixedSpec)
open LibsignalBinary.Proofs.Spqr.KdfHmacInit (
  hmacNewFromSliceAtom hmacNewFromSliceSpec lsr6_of_lt61 and_mask64_of_lt61 and_63_of_lt64
)
open LibsignalBinary.Proofs.Spqr.KdfUpdateBase (hkdfToSliceAtom hkdfToSliceSpec)
open VDec.IR (
  AllocaId CalleeEnv IRFn IRFnOkAlloca AllocaBaseOk IRReaches Op Val
  wpOps wpOps_step wpOps_call0 wpOps_call1 wpOps_load64 wpOps_store64
  wpOps_store8_uninit_at wpOps_storeQ_uninit_at wpOps_storePairQ_uninit_at
  allocasUninit envGet
)
open VDec.Lift (
  abiCallSpec abiCallPost calleeEnvOfList calleeAbiEnv_4
  calleeEntryOk_abi calleeEntryOk_abi_atom
  irFnOkAlloca_abi8 liftFnAtom_abi_sound_withMaxCalleeStack_alloca sepPure_frame_intro
)
open GeneratedLean.VDec.SpqrHkdfToSliceDecomp (
  spqrHkdfToSliceMachCFG spqrHkdfToSliceHints spqrHkdfToSliceIR
  spqrHkdfToSlice_decompiled spqrHkdfToSlice_all64
  spqrHkdfToSlice_ir_0 spqrHkdfToSlice_ir_1 spqrHkdfToSlice_ir_2 spqrHkdfToSlice_ir_3
  spqrHkdfToSlice_ir_5 spqrHkdfToSlice_ir_6 spqrHkdfToSlice_ir_7 spqrHkdfToSlice_ir_8
  spqrHkdfToSlice_ir_9 spqrHkdfToSlice_ir_10 spqrHkdfToSlice_ir_11 spqrHkdfToSlice_ir_12
  spqrHkdfToSlice_ir_13 spqrHkdfToSlice_ir_14 spqrHkdfToSlice_ir_15 spqrHkdfToSlice_ir_17
  spqrHkdfToSlice_ir_18 spqrHkdfToSlice_ir_19 spqrHkdfToSlice_ir_20 spqrHkdfToSlice_ir_21
  spqrHkdfToSlice_ir_22 spqrHkdfToSlice_ir_23 spqrHkdfToSlice_ir_24 spqrHkdfToSlice_ir_25
  spqrHkdfToSlice_ir_26 spqrHkdfToSlice_ir_27 spqrHkdfToSlice_ir_28 spqrHkdfToSlice_ir_29
  spqrHkdfToSlice_ir_30 spqrHkdfToSlice_ir_31 spqrHkdfToSlice_ir_33 spqrHkdfToSlice_ir_34
  spqrHkdfToSlice_ir_35 spqrHkdfToSlice_ir_36
)

attribute [local simp] length_shaStateBytes length_hmacWith length_hmacIpad length_hkdfBlockAt

/-! ## 1. Memory Slice, Framing, & `Hmac<Sha256>` Layout Helpers -/

private theorem ptsTo_demote_eq (addr : BitVec 64) (bs : List (BitVec 8)) {n : Nat}
    (hlen : bs.length = n) : ptsTo addr .full bs ⊢ |==> ptsToUninit addr n := by
  subst hlen; exact ptsTo_uninit_of_full addr bs

private theorem bupd_sep_pair {A B A' B' : SepProp}
    (h1 : A ⊢ |==> A') (h2 : B ⊢ |==> B') : (A ∗ B) ⊢ |==> (A' ∗ B') :=
  Entails.trans (sepConj_mono h1 h2) (AtomSep.bupd_sepConj A' B')

private theorem ptsTo_merge_at (base : BitVec 64) (dq : Dfrac) (xs ys : List (BitVec 8))
    (n : Nat) (hxs : xs.length = n) (hlen : xs.length + ys.length ≤ 2 ^ 64) :
    (ptsTo base dq xs ∗ ptsTo (base + BitVec.ofNat 64 n) dq ys) = ptsTo base dq (xs ++ ys) := by
  rw [ptsTo_append hlen, hxs]

private theorem ptsTo_split_at (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (n : Nat)
    (hn : n ≤ bs.length) (hbs : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs = (ptsTo base dq (bs.take n) ∗ ptsTo (base + BitVec.ofNat 64 n) dq (bs.drop n)) := by
  conv_lhs =>
    rw [← List.take_append_drop n bs,
        ptsTo_append (by rw [List.length_take_of_le hn, List.length_drop]; omega),
        List.length_take_of_le hn]

private theorem demote_take_at (base : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
    (hn : n ≤ bs.length) (hbs : bs.length ≤ 2 ^ 64) :
    ptsTo base .full bs ⊢ |==> (ptsToUninit base n ∗ ptsTo (base + BitVec.ofNat 64 n) .full (bs.drop n)) := by
  rw [ptsTo_split_at base .full bs n hn hbs]
  exact Entails.trans (sepConj_mono_left _ (ptsTo_demote_eq base _ (List.length_take_of_le hn)))
    (bupd_frame_r _ _)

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
    {post tailPost : List Val → SepProp} {b : VDec.IR.BlockId} {args : List Val} {P A B R : SepProp}
    (hpull : P ⊢ A ∗ R) (hsub : A ⊢ |==> B)
    (hnext : IRReaches fn callees ab post b args (B ∗ R) (tailPost := tailPost)) :
    IRReaches fn callees ab post b args P (tailPost := tailPost) :=
  IRReaches.bupd (Entails.trans hpull (Entails.trans (sepConj_mono_left _ hsub) (bupd_frame_r _ _))) hnext

private theorem ir_sub {fn : IRFn} {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp} {b : VDec.IR.BlockId} {args : List Val} {P A B R : SepProp}
    (hpull : P ⊢ A ∗ R) (hsub : A ⊢ B)
    (hnext : IRReaches fn callees ab post b args (B ∗ R) (tailPost := tailPost)) :
    IRReaches fn callees ab post b args P (tailPost := tailPost) :=
  IRReaches.conseq (Entails.trans hpull (sepConj_mono_left _ hsub)) hnext

private theorem wpTerm_condBr_sub {P1 P2 : Prop} {fn : IRFn} {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp} {b1 b2 : VDec.IR.BlockId} {a1 a2 : List Val} {P A B R : SepProp}
    (hpull : P ⊢ A ∗ R) (hsub : A ⊢ B)
    (hnext : (P1 → IRReaches fn callees ab post b1 a1 (B ∗ R) (tailPost := tailPost)) ∧
             (P2 → IRReaches fn callees ab post b2 a2 (B ∗ R) (tailPost := tailPost))) :
    (P1 → IRReaches fn callees ab post b1 a1 P (tailPost := tailPost)) ∧
    (P2 → IRReaches fn callees ab post b2 a2 P (tailPost := tailPost)) :=
  ⟨fun h => IRReaches.conseq (Entails.trans hpull (sepConj_mono_left _ hsub)) (hnext.1 h),
   fun h => IRReaches.conseq (Entails.trans hpull (sepConj_mono_left _ hsub)) (hnext.2 h)⟩

private theorem wpTerm_condBr_bupd_sub {P1 P2 : Prop} {fn : IRFn} {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp} {b1 b2 : VDec.IR.BlockId} {a1 a2 : List Val} {P A B R : SepProp}
    (hpull : P ⊢ A ∗ R) (hsub : A ⊢ |==> B)
    (hnext : (P1 → IRReaches fn callees ab post b1 a1 (B ∗ R) (tailPost := tailPost)) ∧
             (P2 → IRReaches fn callees ab post b2 a2 (B ∗ R) (tailPost := tailPost))) :
    (P1 → IRReaches fn callees ab post b1 a1 P (tailPost := tailPost)) ∧
    (P2 → IRReaches fn callees ab post b2 a2 P (tailPost := tailPost)) :=
  ⟨fun h => IRReaches.bupd (Entails.trans hpull (Entails.trans (sepConj_mono_left _ hsub) (bupd_frame_r _ _))) (hnext.1 h),
   fun h => IRReaches.bupd (Entails.trans hpull (Entails.trans (sepConj_mono_left _ hsub) (bupd_frame_r _ _))) (hnext.2 h)⟩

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

private theorem wpOps_store8_at {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {addrIdx valIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {addr : BitVec 64} {oldB : BitVec 8} {v32 : BitVec 32} {k : List Val → SepProp → Prop}
    (haddr : (envGet env addrIdx).as64 = addr) (hval : (envGet env valIdx).as32 = v32)
    (hent : P ⊢ ptsToU8 addr .full oldB ∗ R)
    (hnext : wpOps callees ab rest env (ptsToU8 addr .full (v32.truncate 8) ∗ R) k) :
    wpOps callees ab (.store .B8 addrIdx valIdx :: rest) env P k :=
  wpOps.conseq hent (wpOps_step ⟨R, Or.inr ⟨[oldB], rfl, by rw [haddr]; exact Entails.rfl⟩,
    by dsimp only [VDec.IR.encodeStoreVal]; rw [haddr, hval]; exact hnext⟩)

private theorem leBytes128_chunk {bs : List (BitVec 8)} {off : Nat} (h : off + 16 ≤ bs.length) :
    leBytes128 (word128OfBytesLE ((bs.drop off).take 16) 0) = (bs.drop off).take 16 := by
  have hl : ((bs.drop off).take 16).length = 16 := by simp; omega
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]; simp [hl]

private theorem drop_take_drop_take (bs : List (BitVec 8)) (a b c d : Nat) (h : b + c ≤ d) :
    (((bs.drop a).take d).drop b).take c = (bs.drop (a + b)).take c := by
  rw [List.drop_take, List.take_take, List.drop_drop, Nat.add_comm a b, min_eq_left (by omega)]

private theorem ptsTo_merge_32_leBytes (dst : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 32) :
    (ptsTo dst .full (leBytes128 (word128OfBytesLE ((bs.drop 0).take 16) 0)) ∗
      ptsTo (dst + 16#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 16).take 16) 0))) =
    ptsTo dst .full bs := by
  rw [leBytes128_chunk (by omega), leBytes128_chunk (by omega),
      ptsTo_merge_at dst .full _ _ 16 (by simp; omega) (by simp; omega)]
  congr 1; simp only [List.drop_zero]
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

private theorem hmacBytes_u64_96 {tail : List (BitVec 8)} {inSt opSt : ShaState} {n : Nat}
    (ht : tail.length = 63) :
    ((HmacSha256Bytes [] tail inSt n opSt).drop 96).take 8 = leBytes64 (BitVec.ofNat 64 n) := by
  unfold HmacSha256Bytes
  simp only [List.length_nil, List.nil_append, List.append_assoc]
  rw [List.drop_append, ht, List.drop_eq_nil_of_le (by omega), List.nil_append,
      List.drop_append, List.length_singleton, show ([0#8] : List (BitVec 8)).drop (96 - 63) = [] from rfl,
      List.nil_append, List.drop_append, length_shaStateBytes, List.drop_eq_nil_of_le (by simp)]
  simp [List.take_append_of_le_length (show 8 ≤ (leBytes64 (BitVec.ofNat 64 n)).length by simp [AtomSep.Pure.leBytes64_length]),
    List.take_of_length_le (show (leBytes64 (BitVec.ofNat 64 n)).length ≤ 8 by simp [AtomSep.Pure.leBytes64_length])]

private theorem hmacBytes_u64_136 {tail : List (BitVec 8)} {inSt opSt : ShaState} {n : Nat}
    (ht : tail.length = 63) :
    ((HmacSha256Bytes [] tail inSt n opSt).drop 136).take 8 = leBytes64 1#64 := by
  unfold HmacSha256Bytes
  simp only [List.length_nil, List.nil_append, List.append_assoc]
  rw [List.drop_append, ht, List.drop_eq_nil_of_le (by omega), List.nil_append,
      List.drop_append, List.length_singleton, show ([0#8] : List (BitVec 8)).drop (136 - 63) = [] from rfl,
      List.nil_append, List.drop_append, length_shaStateBytes, List.drop_eq_nil_of_le (by simp),
      List.nil_append, List.drop_append, AtomSep.Pure.leBytes64_length,
      List.drop_eq_nil_of_le (by simp [AtomSep.Pure.leBytes64_length]), List.nil_append, List.drop_append,
      length_shaStateBytes, List.drop_eq_nil_of_le (by simp)]
  simp [AtomSep.Pure.leBytes64_length]

private theorem hmacBytes_byte63 {tail : List (BitVec 8)} {inSt opSt : ShaState} {n : Nat}
    (ht : tail.length = 63) :
    (((HmacSha256Bytes [] tail inSt n opSt).drop 48).take 16)[15]'(by
      have := length_hmacSha256Bytes (pending := []) (tail := tail) (innerSt := inSt) (innerBlocks := n) (opadSt := opSt) (by simpa using ht)
      simp; omega) = 0#8 := by
  simp only [HmacSha256Bytes, List.length_nil, List.nil_append, List.getElem_take, List.getElem_drop,
    List.append_assoc]
  rw [List.getElem_append_right (by omega)]; simp [ht]

private theorem hmacBytes_unpack_full (p : BitVec 64) {pend tail : List (BitVec 8)}
    {inSt opSt : ShaState} {n : Nat} (hpt : pend.length + tail.length = 63) :
    ptsTo p .full (HmacSha256Bytes pend tail inSt n opSt) =
      (ptsTo p .full pend ∗ ptsTo (p + BitVec.ofNat 64 pend.length) .full tail ∗
        ptsToU8 (p + 63#64) .full (BitVec.ofNat 8 pend.length) ∗
        ptsTo (p + 64#64) .full (shaStateBytes inSt) ∗
        ptsToU64 (p + 96#64) .full (BitVec.ofNat 64 n) ∗
        ptsTo (p + 104#64) .full (shaStateBytes opSt) ∗
        ptsToU64 (p + 136#64) .full 1#64) := by
  unfold HmacSha256Bytes ptsToU8 ptsToU64
  have hl1 : pend.length + (tail ++ [BitVec.ofNat 8 pend.length] ++ shaStateBytes inSt ++
      leBytes64 (BitVec.ofNat 64 n) ++ shaStateBytes opSt ++ leBytes64 1#64).length ≤ 2 ^ 64 := by
    simp [AtomSep.Pure.leBytes64_length]; omega
  have hl2 : tail.length + ([BitVec.ofNat 8 pend.length] ++ shaStateBytes inSt ++
      leBytes64 (BitVec.ofNat 64 n) ++ shaStateBytes opSt ++ leBytes64 1#64).length ≤ 2 ^ 64 := by
    simp [AtomSep.Pure.leBytes64_length]; omega
  have hl3 : ([BitVec.ofNat 8 pend.length]).length + (shaStateBytes inSt ++
      leBytes64 (BitVec.ofNat 64 n) ++ shaStateBytes opSt ++ leBytes64 1#64).length ≤ 2 ^ 64 := by
    simp [AtomSep.Pure.leBytes64_length]
  have hl4 : (shaStateBytes inSt).length + (leBytes64 (BitVec.ofNat 64 n) ++
      shaStateBytes opSt ++ leBytes64 1#64).length ≤ 2 ^ 64 := by
    simp [AtomSep.Pure.leBytes64_length]
  have hl5 : (leBytes64 (BitVec.ofNat 64 n)).length + (shaStateBytes opSt ++ leBytes64 1#64).length ≤ 2 ^ 64 := by
    simp [AtomSep.Pure.leBytes64_length]
  have hl6 : (shaStateBytes opSt).length + (leBytes64 1#64).length ≤ 2 ^ 64 := by
    simp [AtomSep.Pure.leBytes64_length]
  simp only [List.append_assoc]
  rw [ptsTo_append (by simpa [List.append_assoc] using hl1),
      ptsTo_append (by simpa [List.append_assoc] using hl2),
      ptsTo_append (by simp),
      ptsTo_append (by simp),
      ptsTo_append (by simp),
      ptsTo_append hl6]
  simp only [length_shaStateBytes, List.length_singleton, AtomSep.Pure.leBytes64_length,
    AtomSep.atomAddr_add_off_add, hpt]

private theorem hmacBytes_unpack_nil (p : BitVec 64) {tail : List (BitVec 8)}
    {inSt opSt : ShaState} {n : Nat} (ht : tail.length = 63) :
    ptsTo p .full (HmacSha256Bytes [] tail inSt n opSt) =
      (ptsTo p .full tail ∗ ptsToU8 (p + 63#64) .full 0#8 ∗
        ptsTo (p + 64#64) .full (shaStateBytes inSt) ∗
        ptsToU64 (p + 96#64) .full (BitVec.ofNat 64 n) ∗
        ptsTo (p + 104#64) .full (shaStateBytes opSt) ∗
        ptsToU64 (p + 136#64) .full 1#64) := by
  rw [hmacBytes_unpack_full p (by simpa using ht)]
  simp [ptsTo_nil, AtomSep.emp_sepConj]

private theorem hmacBytes_drop96_ptsTo (p : BitVec 64) {pend tail : List (BitVec 8)}
    {inSt opSt : ShaState} {n : Nat} (hpt : pend.length + tail.length = 63) :
    (ptsToU64 (p + 96#64) .full (BitVec.ofNat 64 n) ∗
      ptsTo (p + 104#64) .full (shaStateBytes opSt) ∗ ptsToU64 (p + 136#64) .full 1#64) =
    ptsTo (p + 96#64) .full ((HmacSha256Bytes pend tail inSt n opSt).drop 96) := by
  unfold HmacSha256Bytes ptsToU64
  have hpre96 : (pend ++ tail ++ [BitVec.ofNat 8 pend.length] ++ shaStateBytes inSt).length = 96 := by
    simp; omega
  have hre : pend ++ tail ++ [BitVec.ofNat 8 pend.length] ++ shaStateBytes inSt ++
      leBytes64 (BitVec.ofNat 64 n) ++ shaStateBytes opSt ++ leBytes64 1#64 =
      (pend ++ tail ++ [BitVec.ofNat 8 pend.length] ++ shaStateBytes inSt) ++
        (leBytes64 (BitVec.ofNat 64 n) ++ (shaStateBytes opSt ++ leBytes64 1#64)) := by
    simp [List.append_assoc]
  rw [hre, List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append,
      ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]),
      ptsTo_append (by simp [AtomSep.Pure.leBytes64_length])]
  simp only [AtomSep.Pure.leBytes64_length, length_shaStateBytes, AtomSep.atomAddr_add_off_add, Nat.reduceAdd]

private theorem hmacOwn_of_ptsTo (p : BitVec 64) (pend tail : List (BitVec 8))
    (inSt opSt : ShaState) (n : Nat)
    (hal : p.toNat % 8 = 0) (hbnd : p.toNat + 144 ≤ 2 ^ 64)
    (hp : pend.length ≤ 63) (ht : tail.length = 63 - pend.length) (hn : n < 2 ^ 55) :
    ptsTo p .full (HmacSha256Bytes pend tail inSt n opSt) ⊢ HmacSha256Own p .full pend inSt n opSt := by
  unfold HmacSha256Own
  exact Entails.trans (pure_sepConj_intro_left ⟨hal, hbnd, hp, ht, hn⟩ Entails.rfl)
    (sepExists_intro (fun t => ⌜p.toNat % 8 = 0 ∧ p.toNat + 144 ≤ 2 ^ 64 ∧ pend.length ≤ 63 ∧
      t.length = 63 - pend.length ∧ n < 2 ^ 55⌝ ∗ ptsTo p .full (HmacSha256Bytes pend t inSt n opSt)) tail)

private theorem alloca560_facts {ab : AllocaId → BitVec 64} (hab : AllocaBaseOk [560] ab) :
    (ab 0).toNat % 8 = 0 ∧ (ab 0).toNat + 560 < 2 ^ 64 ∧
      ∀ k, k ≤ 560 → (ab 0 + BitVec.ofNat 64 k).toNat = (ab 0).toNat + k ∧
        (k % 8 = 0 → (ab 0 + BitVec.ofNat 64 k).toNat % 8 = 0) ∧
        (k % 4 = 0 → (ab 0 + BitVec.ofNat 64 k).toNat % 4 = 0) := by
  obtain ⟨_, hal8, hva⟩ := hab 0 560 rfl
  have h264 : (ab 0).toNat + 560 < 2 ^ 64 := Nat.lt_of_le_of_lt hva (by unfold Arm64.USER_VA_LIMIT; decide)
  refine ⟨hal8, h264, fun k hk => ?_⟩
  have hadd : (ab 0 + BitVec.ofNat 64 k).toNat = (ab 0).toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  exact ⟨hadd, fun _ => by omega, fun _ => by omega⟩

private theorem csel_min32_ir {n : Nat} (hn : n ≤ 8160) :
    (if ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 n) 32#64) = true
     then BitVec.ofNat 64 n else BitVec.zeroExtend 64 32#32) = BitVec.ofNat 64 (min n 32) := by
  rw [VDec.IR.conditionHolds_CC_subPState_toNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), show (32#64 : BitVec 64).toNat = 32 from rfl]
  by_cases hlt : n < 32
  · simp [hlt, Nat.min_eq_left (Nat.le_of_lt hlt)]
  · simp [hlt, Nat.min_eq_right (Nat.le_of_not_lt hlt)]

private theorem ir_br_true {c : Bool} {P Q : Prop} (h : c = true) (ht : P) :
    (c = true → P) ∧ (c = false → Q) :=
  ⟨fun _ => ht, fun hf => by rw [h] at hf; cases hf⟩

private theorem ir_br_false {c : Bool} {P Q : Prop} (h : c = false) (hf : Q) :
    (c = true → P) ∧ (c = false → Q) :=
  ⟨fun ht => by rw [h] at ht; contradiction, fun _ => hf⟩

private theorem ptsToUninit_split5 (p : BitVec 64) :
    ptsToUninit p 144 =
      (ptsToUninit p 32 ∗ ptsToUninit (p + 32#64) 32 ∗ ptsToUninit (p + 64#64) 32 ∗
        ptsToUninit (p + 96#64) 32 ∗ ptsToUninit (p + 128#64) 16) := by
  rw [show (144 : Nat) = 32 + (32 + (32 + (32 + 16))) from rfl,
      ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]

private theorem ptsToUninit_split_blk12_dst (p : BitVec 64) :
    ptsToUninit p 144 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 32 ∗ ptsToUninit (p + 48#64) 32 ∗
        ptsToUninit (p + 80#64) 32 ∗ ptsToUninit (p + 112#64) 32) := by
  rw [show (144 : Nat) = 16 + (32 + (32 + (32 + 32))) from rfl,
      ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]

private theorem ptsToUninit_split_blk24_dst (p : BitVec 64) :
    ptsToUninit p 144 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 32 ∗ ptsToUninit (p + 48#64) 32 ∗
        ptsToUninit (p + 80#64) 16 ∗ ptsToUninit (p + 96#64) 32 ∗ ptsToUninit (p + 128#64) 16) := by
  rw [show (144 : Nat) = 16 + (32 + (32 + (16 + (32 + 16)))) from rfl,
      ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide),
      ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]

private theorem ptsToUninit_split_blk9_dst (p : BitVec 64) :
    ptsToUninit p 144 =
      (ptsToUninit p 32 ∗ ptsToUninit (p + 32#64) 32 ∗ ptsToUninit (p + 64#64) 16 ∗
        ptsToUninit (p + 80#64) 32 ∗ ptsToUninit (p + 112#64) 32) := by
  rw [show (144 : Nat) = 32 + (32 + (16 + (32 + 32))) from rfl,
      ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]

private theorem ptsToUninit_split_blk12_scr (p : BitVec 64) :
    ptsToUninit p 176 =
      (ptsToUninit p 32 ∗ ptsToUninit (p + 32#64) 8 ∗ ptsToUninit (p + 40#64) 16 ∗
        ptsToUninit (p + 56#64) 16 ∗ ptsToUninit (p + 72#64) 8 ∗ ptsToUninit (p + 80#64) 96) := by
  rw [show (176 : Nat) = 32 + (8 + (16 + (16 + (8 + 96)))) from rfl,
      ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide),
      ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]

private theorem demote_scr_176 (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 144) :
    (ptsTo p .full ((bs.drop 64).take 16) ∗ ptsTo (p + 16#64) .full ((bs.drop 80).take 16) ∗
      ptsTo (p + 32#64) .full ((bs.drop 96).take 48) ∗ ptsToUninit (p + 80#64) 96) ⊢
    |==> ptsToUninit p 176 := by
  refine Entails.trans (bupd_sep_pair (ptsTo_demote_eq p _ (n := 16) (by simp; omega))
    (bupd_sep_pair (ptsTo_demote_eq (p + 16#64) _ (n := 16) (by simp; omega))
      (bupd_sep_pair (ptsTo_demote_eq (p + 32#64) _ (n := 48) (by simp; omega)) (bupd_intro _)))) (bupd_mono (Entails.of_eq ?_))
  rw [show (176 : Nat) = 16 + (16 + (48 + 96)) from rfl,
      ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]

private theorem demote_b1_176 (p : BitVec 64) (b : BitVec 8) :
    (ptsToU8 p .full b ∗ ptsToUninit (p + 1#64) 175) ⊢ |==> ptsToUninit p 176 := by
  refine Entails.trans (bupd_sep_pair (ptsTo_demote_eq p [b] (n := 1) rfl) (bupd_intro _)) (bupd_mono (Entails.of_eq ?_))
  rw [show (176 : Nat) = 1 + 175 from rfl, ptsToUninit_add (by decide)]

private theorem hkdfExpandTail_take_step (F : ShaState → List (BitVec 8) → ShaState)
    (prk info : List (BitVec 8)) (okmLen k chunk : Nat)
    (h1 : 32 * k + chunk ≤ okmLen) (h2 : chunk ≤ 32) :
    (hkdfExpandTail F prk info 0 okmLen).take (32 * k + chunk) =
      (hkdfExpandTail F prk info 0 okmLen).take (32 * k) ++ (hkdfBlockAt F prk info k).take chunk := by
  rw [KdfExpandPure.hkdfExpandTail_zero_eq_hkdfExpand, CryptoGames.HKDF.hkdfExpand]
  by_cases hc : chunk = 0
  · subst hc; simp
  have hk1 : k + 1 ≤ (okmLen + 31) / 32 := by omega
  have htk1 := KdfPure.hkdfExpand_full_blocks F prk info (k + 1) ((okmLen + 31) / 32) hk1
  have htk0 := KdfPure.hkdfExpand_full_blocks F prk info k ((okmLen + 31) / 32) (by omega)
  have htakeL : ((CryptoGames.HKDF.hkdfBlocks F prk info ((okmLen + 31) / 32)).flatten).take (32 * k + chunk) =
      ((CryptoGames.HKDF.hkdfBlocks F prk info (k + 1)).flatten).take (32 * k + chunk) := by
    rw [← htk1, List.take_take, Nat.min_eq_left (by omega)]
  have heq : ∀ j, KdfPure.hkdfBlock F prk info j = hkdfBlockAt F prk info j := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => simp only [KdfPure.hkdfBlock, hkdfBlockAt, ih]
  rw [List.take_take, Nat.min_eq_left h1, List.take_take, Nat.min_eq_left (by omega),
      htakeL, KdfPure.hkdfExpand_step_prefix F prk info (by omega) (by omega), ← htk0,
      Nat.add_sub_cancel_left, heq]

/-! ## 2. Callee Environment, Call Wrappers, & Local IR Macros -/

private def hkdfCallees (pl : LinkPlacement) (F : ShaState → List (BitVec 8) → ShaState)
    (shaInv : SepProp) (csn : Nat) : CalleeEnv :=
  calleeEnvOfList pl spqrHkdfToSliceMachCFG.symSigs [
    fun s => ∃ stPtr blkPtr dq st bs, s = abiCallSpec 3 0 (sha256CompressSpec F shaInv stPtr blkPtr dq st bs csn),
    fun s => ∃ dq src, s = abiCallSpec 3 1 (memcpyUninitSpec dq src),
    fun s => ∃ sret keyPtr dqK key, s = abiCallSpec 3 1 (hmacNewFromSliceSpec F shaInv sret keyPtr dqK key csn),
    fun s => ∃ outPtr hmacPtr key proc pend, s = abiCallSpec 2 1 (hmacFinalizeFixedSpec F shaInv outPtr hmacPtr key proc pend csn)
  ]

private theorem hkdfRelocs_comp_offs :
    ∀ r ∈ hkdfToSliceAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = .sym extSha256CompressSym false →
      r.offset ∈ [0xf8, 0x12c, 0x370, 0x3a0, 0x408, 0x4b0, 0x604, 0x630, 0x690] := by decide

private theorem hkdfRelocs_memcpy_offs :
    ∀ r ∈ hkdfToSliceAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = .sym extMemcpySym false →
      r.offset ∈ [0xb8, 0xdc, 0x140, 0x304, 0x354, 0x3b4, 0x3ec, 0x454, 0x494, 0x50c, 0x5e8, 0x648, 0x670, 0x6ac, 0x6d8] := by decide

private theorem hkdfRelocs_new_offs :
    ∀ r ∈ hkdfToSliceAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = .atom hmacNewFromSliceAtom.id 0 →
      r.offset ∈ [0x44, 0x188] := by decide

private theorem hkdfRelocs_fin_offs :
    ∀ r ∈ hkdfToSliceAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = .atom hmacFinalizeFixedAtom.id 0 →
      r.offset ∈ [0x178, 0x444, 0x4fc] := by decide

private theorem hkdfCallees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaState → List (BitVec 8) → ShaState) (shaInv : SepProp) (csn : Nat)
    (hven_ns1 : pl.veneerAt hkdfToSliceAtom.id 0x44 = none) (hven_mc0 : pl.veneerAt hkdfToSliceAtom.id 0xb8 = none)
    (hven_cp0 : pl.veneerAt hkdfToSliceAtom.id 0x12c = none) (hven_mc1 : pl.veneerAt hkdfToSliceAtom.id 0x140 = none)
    (hven_fin0 : pl.veneerAt hkdfToSliceAtom.id 0x178 = none) (hven_ns2 : pl.veneerAt hkdfToSliceAtom.id 0x188 = none)
    (hven_mc_s : pl.veneerAt hkdfToSliceAtom.id 0x304 = none) (hven_cp_l : pl.veneerAt hkdfToSliceAtom.id 0x3a0 = none)
    (hven_mc_l : pl.veneerAt hkdfToSliceAtom.id 0x3b4 = none) (hven_mc_63 : pl.veneerAt hkdfToSliceAtom.id 0x3ec = none)
    (hven_cp_63 : pl.veneerAt hkdfToSliceAtom.id 0x408 = none) (hven_fin_b0 : pl.veneerAt hkdfToSliceAtom.id 0x444 = none)
    (hven_mc_b0 : pl.veneerAt hkdfToSliceAtom.id 0x454 = none) (hven_mc_f : pl.veneerAt hkdfToSliceAtom.id 0x494 = none)
    (hven_cp_f : pl.veneerAt hkdfToSliceAtom.id 0x4b0 = none) (hven_fin : pl.veneerAt hkdfToSliceAtom.id 0x4fc = none)
    (hven_mc_o : pl.veneerAt hkdfToSliceAtom.id 0x50c = none) (hven_mc_ge : pl.veneerAt hkdfToSliceAtom.id 0x5e8 = none)
    (hven_cp_ge1 : pl.veneerAt hkdfToSliceAtom.id 0x604 = none) (hven_cp_ge2 : pl.veneerAt hkdfToSliceAtom.id 0x630 = none)
    (hven_mc_ge2 : pl.veneerAt hkdfToSliceAtom.id 0x648 = none) (hven_mc_lt : pl.veneerAt hkdfToSliceAtom.id 0x6d8 = none)
    (hven_d0 : pl.veneerAt hkdfToSliceAtom.id 0xdc = none) (hven_d1 : pl.veneerAt hkdfToSliceAtom.id 0xf8 = none)
    (hven_d2 : pl.veneerAt hkdfToSliceAtom.id 0x354 = none) (hven_d3 : pl.veneerAt hkdfToSliceAtom.id 0x370 = none)
    (hven_d4 : pl.veneerAt hkdfToSliceAtom.id 0x670 = none) (hven_d5 : pl.veneerAt hkdfToSliceAtom.id 0x690 = none)
    (hven_d6 : pl.veneerAt hkdfToSliceAtom.id 0x6ac = none)
    (hnew : ∀ (sret keyPtr : BitVec 64) (dqK : Dfrac) (key : List (BitVec 8)),
      AbiCallOk onExit (pl.atomAddr hmacNewFromSliceAtom.id) ctx (hmacNewFromSliceSpec F shaInv sret keyPtr dqK key csn))
    (hfin : ∀ (outPtr hmacPtr : BitVec 64) (key proc pend : List (BitVec 8)),
      AbiCallOk onExit (pl.atomAddr hmacFinalizeFixedAtom.id) ctx (hmacFinalizeFixedSpec F shaInv outPtr hmacPtr key proc pend csn))
    (hmemcpy : ∀ (dq : Dfrac) (src : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec dq src))
    (hcomp : ∀ (stPtr blkPtr : BitVec 64) (dq : Dfrac) (st : ShaState) (bs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr extSha256CompressSym) ctx (sha256CompressSpec F shaInv stPtr blkPtr dq st bs csn)) :
    VDec.Lift.CalleeAbiEnv onExit hkdfToSliceAtom pl ctx (544 + csn) spqrHkdfToSliceMachCFG.symSigs
      (hkdfCallees pl F shaInv csn) := by
  refine calleeAbiEnv_4 ?_ ?_ ?_ ?_
  · refine calleeEntryOk_abi (symName := extSha256CompressSym) rfl ?_ ?_
    · intro r hr hk ht
      have ho := hkdfRelocs_comp_offs r hr hk ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with h | h | h | h | h | h | h | h | h <;> rw [h] <;> assumption
    · rintro _ ⟨stPtr, blkPtr, dq, st, bs, rfl⟩
      exact ⟨_, rfl, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [sha256CompressSpec]; omega,
        hcomp stPtr blkPtr dq st bs⟩
  · refine calleeEntryOk_abi (symName := extMemcpySym) rfl ?_ ?_
    · intro r hr hk ht
      have ho := hkdfRelocs_memcpy_offs r hr hk ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> assumption
    · rintro _ ⟨dq, src, rfl⟩
      exact ⟨_, rfl, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [memcpyUninitSpec]; omega, hmemcpy dq src⟩
  · refine calleeEntryOk_abi_atom (calleeId := hmacNewFromSliceAtom.id) rfl ?_ ?_
    · intro r hr hk ht
      have ho := hkdfRelocs_new_offs r hr hk ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with h | h <;> rw [h] <;> assumption
    · rintro _ ⟨sret, keyPtr, dqK, key, rfl⟩
      exact ⟨_, rfl, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [hmacNewFromSliceSpec]; omega,
        hnew sret keyPtr dqK key⟩
  · refine calleeEntryOk_abi_atom (calleeId := hmacFinalizeFixedAtom.id) rfl ?_ ?_
    · intro r hr hk ht
      have ho := hkdfRelocs_fin_offs r hr hk ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with h | h | h <;> rw [h] <;> assumption
    · rintro _ ⟨outPtr, hmacPtr, key, proc, pend, rfl⟩
      exact ⟨_, rfl, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [hmacFinalizeFixedSpec]; omega,
        hfin outPtr hmacPtr key proc pend⟩

private theorem wpOps_call_sha256 {pl : LinkPlacement} {F : ShaState → List (BitVec 8) → ShaState}
    {shaInv : SepProp} {csn : Nat} {ab : AllocaId → BitVec 64}
    {a0 a1 a2 : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {stPtr blkPtr : BitVec 64} {dqBlk : Dfrac} {st : ShaState} {n : Nat} {bs : List (BitVec 8)}
    {k : List Val → SepProp → Prop}
    (hst : envGet env a0 = .i64 stPtr) (hblk : envGet env a1 = .i64 blkPtr)
    (hn : envGet env a2 = .i64 (BitVec.ofNat 64 n))
    (hcond : stPtr.toNat % 4 = 0 ∧ stPtr.toNat + 32 ≤ 2 ^ 64 ∧ bs.length = 64 * n ∧
      1 ≤ n ∧ n < 2 ^ 64 ∧ blkPtr.toNat + bs.length ≤ 2 ^ 64)
    (hpull : P ⊢ (shaInv ∗ ptsTo stPtr .full (shaStateBytes st) ∗ ptsTo blkPtr dqBlk bs) ∗ R)
    (hnext : wpOps (hkdfCallees pl F shaInv csn) ab rest env
      (shaInv ∗ ptsTo stPtr .full (shaStateBytes ((chunks64 bs).foldl F st)) ∗ ptsTo blkPtr dqBlk bs ∗ R) k) :
    wpOps (hkdfCallees pl F shaInv csn) ab (.call 0 [a0, a1, a2] 0 :: rest) env P k := by
  refine wpOps_call0 (spec := abiCallSpec 3 0 (sha256CompressSpec F shaInv stPtr blkPtr dqBlk st bs csn))
    (R := R) (by dsimp [hkdfCallees, calleeEnvOfList, VDec.Lift.calleePredAt]; exact ⟨_, _, _, _, _, rfl⟩) ?_ ?_
  · refine Entails.trans hpull ?_; dsimp only [VDec.IR.envGetList, List.map]; rw [hst, hblk, hn]
    ir_abi_simp; dsimp only [sha256CompressSpec]
    have htn : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcond.2.2.2.2.1]
    rw [htn]
    exact sepPure_frame_intro ⟨rfl, hcond.1, hcond.2.1, rfl, hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2.2⟩ (by sep_perm)
  · refine wpOps.conseq ?_ hnext; dsimp only [VDec.IR.envGetList, List.map]; rw [hst, hblk, hn]
    ir_abi_simp; dsimp only [sha256CompressSpec]; sep_perm

private theorem wpOps_call_memcpy {pl : LinkPlacement} {F : ShaState → List (BitVec 8) → ShaState}
    {shaInv : SepProp} {csn : Nat} {ab : AllocaId → BitVec 64}
    {a0 a1 a2 : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {dq : Dfrac} {srcBs : List (BitVec 8)} {dst src lenBv : BitVec 64} {n : Nat}
    {k : List Val → SepProp → Prop}
    (hdst : envGet env a0 = .i64 dst) (hsrc : envGet env a1 = .i64 src)
    (hlenBv : envGet env a2 = .i64 lenBv) (hlen : lenBv.toNat = n)
    (hcond : srcBs.length = n ∧ dst.toNat + n ≤ 2 ^ 64 ∧ src.toNat + n ≤ 2 ^ 64)
    (hpull : P ⊢ (ptsToUninit dst n ∗ ptsTo src dq srcBs) ∗ R)
    (hnext : ∀ r : BitVec 64, wpOps (hkdfCallees pl F shaInv csn) ab rest (.i64 r :: env)
      (ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ R) k) :
    wpOps (hkdfCallees pl F shaInv csn) ab (.call 1 [a0, a1, a2] 1 :: rest) env P k := by
  refine wpOps_call1 (spec := abiCallSpec 3 1 (memcpyUninitSpec dq srcBs)) (R := R)
    (by dsimp [hkdfCallees, calleeEnvOfList, VDec.Lift.calleePredAt]; exact ⟨_, _, rfl⟩) ?_ fun r => ?_
  · refine Entails.trans hpull ?_; dsimp only [VDec.IR.envGetList, List.map]; rw [hdst, hsrc, hlenBv]
    ir_abi_simp; dsimp only [memcpyUninitSpec]; rw [hlen]; exact sepPure_frame_intro hcond (by sep_perm)
  · refine wpOps.conseq ?_ (hnext r); dsimp only [VDec.IR.envGetList, List.map]; rw [hdst, hsrc, hlenBv]
    ir_abi_simp; dsimp only [memcpyUninitSpec]; sep_cancel

private theorem wpOps_call_hmacNew {pl : LinkPlacement} {F : ShaState → List (BitVec 8) → ShaState}
    {shaInv : SepProp} {csn : Nat} {ab : AllocaId → BitVec 64}
    {a0 a1 a2 : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {sret keyPtr : BitVec 64} {dqK : Dfrac} {key : List (BitVec 8)}
    {k : List Val → SepProp → Prop}
    (hsret : envGet env a0 = .i64 sret) (hkey : envGet env a1 = .i64 keyPtr)
    (hklen : envGet env a2 = .i64 (BitVec.ofNat 64 key.length))
    (hcond : sret.toNat % 8 = 0 ∧ sret.toNat + 152 ≤ 2 ^ 64 ∧
      keyPtr.toNat + key.length ≤ 2 ^ 64 ∧ key.length < 2 ^ 61)
    (hpull : P ⊢ (shaInv ∗ ptsToUninit sret 152 ∗ ptsTo keyPtr dqK key) ∗ R)
    (hnext : ∀ r : BitVec 64, wpOps (hkdfCallees pl F shaInv csn) ab rest (.i64 r :: env)
      (shaInv ∗ ptsToU64 sret .full 0#64 ∗
        HmacSha256Own (sret + 8#64) .full [] (F sha256IV (hmacIpad F key)) 1 (F sha256IV (hmacOpad F key)) ∗
        ptsTo keyPtr dqK key ∗ R) k) :
    wpOps (hkdfCallees pl F shaInv csn) ab (.call 2 [a0, a1, a2] 1 :: rest) env P k := by
  refine wpOps_call1 (spec := abiCallSpec 3 1 (hmacNewFromSliceSpec F shaInv sret keyPtr dqK key csn))
    (R := R) (by dsimp [hkdfCallees, calleeEnvOfList, VDec.Lift.calleePredAt]; exact ⟨_, _, _, _, rfl⟩) ?_ fun r => ?_
  · refine Entails.trans hpull ?_; dsimp only [VDec.IR.envGetList, List.map]; rw [hsret, hkey, hklen]
    ir_abi_simp; dsimp only [hmacNewFromSliceSpec]
    exact sepPure_frame_intro ⟨rfl, rfl, rfl, hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2⟩ (by sep_perm)
  · refine wpOps.conseq ?_ (hnext r); dsimp only [VDec.IR.envGetList, List.map]; rw [hsret, hkey, hklen]
    ir_abi_simp; dsimp only [hmacNewFromSliceSpec]; sep_perm

private theorem wpOps_call_hmacFin {pl : LinkPlacement} {F : ShaState → List (BitVec 8) → ShaState}
    {shaInv : SepProp} {csn : Nat} {ab : AllocaId → BitVec 64}
    {a0 a1 : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {outPtr hmacPtr : BitVec 64} {key proc pend : List (BitVec 8)}
    {k : List Val → SepProp → Prop}
    (hout : envGet env a0 = .i64 outPtr) (hhmac : envGet env a1 = .i64 hmacPtr)
    (hcond : outPtr.toNat + 32 ≤ 2 ^ 64 ∧ proc.length % 64 = 0 ∧ pend.length ≤ 63 ∧ 1 + proc.length / 64 < 2 ^ 55)
    (hpull : P ⊢ (shaInv ∗ ptsToUninit outPtr 32 ∗
      HmacSha256Own hmacPtr .full pend
        ((chunks64 (hmacIpad F key ++ proc)).foldl F sha256IV)
        (1 + proc.length / 64) (F sha256IV (hmacOpad F key))) ∗ R)
    (hnext : ∀ r : BitVec 64, wpOps (hkdfCallees pl F shaInv csn) ab rest (.i64 r :: env)
      (shaInv ∗ ptsTo outPtr .full (hmacWith F key (proc ++ pend)) ∗ ptsToUninit hmacPtr 144 ∗ R) k) :
    wpOps (hkdfCallees pl F shaInv csn) ab (.call 3 [a0, a1] 1 :: rest) env P k := by
  refine wpOps_call1 (spec := abiCallSpec 2 1 (hmacFinalizeFixedSpec F shaInv outPtr hmacPtr key proc pend csn))
    (R := R) (by dsimp [hkdfCallees, calleeEnvOfList, VDec.Lift.calleePredAt]; exact ⟨_, _, _, _, _, rfl⟩) ?_ fun r => ?_
  · refine Entails.trans hpull ?_; dsimp only [VDec.IR.envGetList, List.map]; rw [hout, hhmac]
    ir_abi_simp; dsimp only [hmacFinalizeFixedSpec]
    exact sepPure_frame_intro ⟨rfl, rfl, hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2⟩ (by sep_perm)
  · refine wpOps.conseq ?_ (hnext r); dsimp only [VDec.IR.envGetList, List.map]; rw [hout, hhmac]
    ir_abi_simp; dsimp only [hmacFinalizeFixedSpec]; sep_perm

local macro "hk_blk" blk:ident : tactic =>
  `(tactic| (
    refine IRReaches.step_block (b := $blk) rfl ?_ (fun _ _ _ h => h)
    unfold VDec.IR.wpBlock
    dsimp only [$blk:ident]
    ir_pure))

local macro "hk_loadQ" bs:term "," off:term : tactic =>
  `(tactic| (
    refine wpOps_loadQ_slice (bs := $bs) (off := $off) (by omega) (by omega)
      (by ir_pull_frame) (by simp [envGet, BitVec.add_assoc]; try rfl) ?_
    ir_pure))

local macro "hk_loadPQ" bs:term "," off:term : tactic =>
  `(tactic| (
    refine wpOps_loadPairQ_slice (bs := $bs) (off := $off) (by omega) (by omega)
      (by ir_pull_frame) (by simp [envGet, BitVec.add_assoc]; try rfl) ?_
    ir_pure))

local macro "hk_storeQ" addr:term : tactic =>
  `(tactic| (
    refine wpOps_storeQ_uninit_at (addr := $addr) (by simp [envGet, BitVec.add_assoc]; try rfl) rfl
      (by ir_pull_frame) ?_
    ir_pure))

local macro "hk_storePQ" addr:term : tactic =>
  `(tactic| (
    refine wpOps_storePairQ_uninit_at (addr := $addr) (by simp [envGet, BitVec.add_assoc]; try rfl) rfl rfl
      (by ir_pull_frame) ?_
    ir_pure))

/-! ## 3. Shared Postcondition, Epilogue (Blocks 10–11), & Caller Frame -/

private abbrev HkdfCallerFrame (saltPtr ikmPtr infoPtr : BitVec 64) (dqSalt dqIkm dqInfo : Dfrac)
    (salt ikm info : List (BitVec 8)) : SepProp :=
  ptsTo saltPtr dqSalt salt ∗ ptsTo ikmPtr dqIkm ikm ∗ ptsTo infoPtr dqInfo info

private abbrev HkdfIRPost (F : ShaState → List (BitVec 8) → ShaState) (shaInv : SepProp)
    (saltPtr ikmPtr infoPtr okmPtr : BitVec 64) (dqSalt dqIkm dqInfo : Dfrac)
    (salt ikm info : List (BitVec 8)) (okmLen csn : Nat) (args : List Val)
    (ab : AllocaId → BitVec 64) : List Val → SepProp :=
  fun rv =>
    abiCallPost (hkdfToSliceSpec F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo
      salt ikm info okmLen csn) args 1 rv ∗ allocasUninit ab spqrHkdfToSliceIR.allocas 0

private theorem hkdf_blk11_ir {pl : LinkPlacement} (F : ShaState → List (BitVec 8) → ShaState)
    (shaInv : SepProp) (saltPtr ikmPtr infoPtr okmPtr retV : BitVec 64)
    (dqSalt dqIkm dqInfo : Dfrac) (salt ikm info : List (BitVec 8))
    (okmLen csn : Nat) {args : List Val} (ab : AllocaId → BitVec 64)
    {tailPost : List Val → SepProp} :
    IRReaches spqrHkdfToSliceIR (hkdfCallees pl F shaInv csn) ab
      (HkdfIRPost F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info okmLen csn args ab)
      11 [.i64 retV]
      (shaInv ∗ HkdfCallerFrame saltPtr ikmPtr infoPtr dqSalt dqIkm dqInfo salt ikm info ∗
        ptsTo okmPtr .full (hkdfToSliceUnchecked F salt ikm info okmLen) ∗ ptsToUninit (ab 0) 560)
      (tailPost := tailPost) := by
  have hsp : ptsToUninit (ab 0) 560 =
      (ptsToUninit (ab 0) 32 ∗ ptsToUninit (ab 0 + 32#64) 32 ∗ ptsToUninit (ab 0 + 64#64) 112 ∗
        ptsToUninit (ab 0 + 176#64) 16 ∗ ptsToUninit (ab 0 + 192#64) 16 ∗
        ptsToUninit (ab 0 + 208#64) 16 ∗ ptsToUninit (ab 0 + 224#64) 16 ∗
        ptsToUninit (ab 0 + 240#64) 320) := by
    rw [show (560 : Nat) = 32 + (32 + (112 + (16 + (16 + (16 + (16 + 320)))))) from rfl,
        ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide),
        ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide),
        ptsToUninit_add (by decide)]
    simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
  hk_blk spqrHkdfToSlice_ir_11
  refine wpOps_sub (A := ptsToUninit (ab 0) 560) (by ir_pull_frame) (Entails.of_eq hsp) ?_
  hk_storePQ (ab 0); hk_storePQ (ab 0 + 32#64)
  refine wpOps_loadQ_slice (base := ab 0) (bs := leBytes128 0#128) (off := 0) (by simp) (by simp)
    (by ir_pull_frame) (by simp [envGet]) ?_; ir_pure
  refine wpOps_loadQ_slice (base := ab 0 + 16#64) (bs := leBytes128 0#128) (off := 0) (by simp) (by simp)
    (by ir_pull_frame) (by simp [envGet]) ?_; ir_pure
  refine wpOps_loadQ_slice (base := ab 0 + 32#64) (bs := leBytes128 0#128) (off := 0) (by simp) (by simp)
    (by ir_pull_frame) (by simp [envGet]) ?_; ir_pure
  refine wpOps_loadQ_slice (base := ab 0 + 48#64) (bs := leBytes128 0#128) (off := 0) (by simp) (by simp)
    (by ir_pull_frame) (by simp [envGet]) ?_; ir_pure
  hk_storeQ (ab 0 + 224#64); hk_storeQ (ab 0 + 208#64); hk_storeQ (ab 0 + 192#64)
  refine wpOps_storeQ_uninit_at (addr := ab 0 + 176#64) (by simp [envGet]) rfl (by ir_pull_frame) ?_
  have hdem16 (p : BitVec 64) (v : BitVec 128) : ptsTo p .full (leBytes128 v) ⊢ |==> ptsToUninit p 16 :=
    ptsTo_demote_eq p (leBytes128 v) (by simp)
  have hrecl (v1 v2 v3 v4 : BitVec 128) : (ptsTo (ab 0) .full (leBytes128 0#128) ∗ ptsTo (ab 0 + 16#64) .full (leBytes128 0#128) ∗
      ptsTo (ab 0 + 32#64) .full (leBytes128 0#128) ∗ ptsTo (ab 0 + 48#64) .full (leBytes128 0#128) ∗
      ptsToUninit (ab 0 + 64#64) 112 ∗
      ptsTo (ab 0 + 176#64) .full (leBytes128 v1) ∗ ptsTo (ab 0 + 192#64) .full (leBytes128 v2) ∗
      ptsTo (ab 0 + 208#64) .full (leBytes128 v3) ∗ ptsTo (ab 0 + 224#64) .full (leBytes128 v4) ∗
      ptsToUninit (ab 0 + 240#64) 320) ⊢ |==> ptsToUninit (ab 0) 560 := by
    refine Entails.trans (bupd_sep_pair (hdem16 _ _) (bupd_sep_pair (hdem16 _ _)
      (bupd_sep_pair (hdem16 _ _) (bupd_sep_pair (hdem16 _ _) (bupd_sep_pair (bupd_intro _)
        (bupd_sep_pair (hdem16 _ _) (bupd_sep_pair (hdem16 _ _) (bupd_sep_pair (hdem16 _ _)
          (bupd_sep_pair (hdem16 _ _) (bupd_intro _)))))))))) (bupd_mono (Entails.of_eq ?_))
    rw [show (560 : Nat) = 16 + (16 + (16 + (16 + (112 + (16 + (16 + (16 + (16 + 320)))))))) from rfl,
        ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide),
        ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide),
        ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
    simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
  refine wpOps_bupd_sub (A := ptsTo (ab 0) .full (leBytes128 0#128) ∗ ptsTo (ab 0 + 16#64) .full (leBytes128 0#128) ∗
      ptsTo (ab 0 + 32#64) .full (leBytes128 0#128) ∗ ptsTo (ab 0 + 48#64) .full (leBytes128 0#128) ∗
      ptsToUninit (ab 0 + 64#64) 112 ∗
      ptsTo (ab 0 + 176#64) .full (leBytes128 _) ∗ ptsTo (ab 0 + 192#64) .full (leBytes128 _) ∗
      ptsTo (ab 0 + 208#64) .full (leBytes128 _) ∗ ptsTo (ab 0 + 224#64) .full (leBytes128 _) ∗
      ptsToUninit (ab 0 + 240#64) 320) (by ir_pull_frame) (hrecl _ _ _ _) ?_
  ir_pure
  dsimp only [VDec.IR.wpTerm, VDec.IR.envGetList, List.map, envGet, HkdfIRPost, HkdfCallerFrame,
    abiCallPost, hkdfToSliceSpec]
  rw [show spqrHkdfToSliceIR.allocas = [560] from rfl]
  dsimp only [allocasUninit]
  simp only [AtomSep.sepConj_emp]; sep_perm

private theorem hkdf_blk10_ir {pl : LinkPlacement} (F : ShaState → List (BitVec 8) → ShaState)
    (shaInv : SepProp) (saltPtr ikmPtr infoPtr okmPtr retV : BitVec 64)
    (dqSalt dqIkm dqInfo : Dfrac) (salt ikm info : List (BitVec 8))
    (okmLen csn : Nat) {args : List Val} (ab : AllocaId → BitVec 64)
    {tailPost : List Val → SepProp} (hokmLe : okmLen ≤ hkdfMaxOkmLen) :
    IRReaches spqrHkdfToSliceIR (hkdfCallees pl F shaInv csn) ab
      (HkdfIRPost F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info okmLen csn args ab)
      10 [.i64 (BitVec.ofNat 64 okmLen), .i64 retV]
      (shaInv ∗ HkdfCallerFrame saltPtr ikmPtr infoPtr dqSalt dqIkm dqInfo salt ikm info ∗
        ptsTo okmPtr .full (hkdfToSliceUnchecked F salt ikm info okmLen) ∗ ptsToUninit (ab 0) 560)
      (tailPost := tailPost) := by
  hk_blk spqrHkdfToSlice_ir_10
  have hcs : ConditionHolds .CS (AtomSep.subPState (BitVec.ofNat 64 okmLen) (BitVec.zeroExtend 64 0x1fe1#32)) = false := by
    rw [VDec.IR.conditionHolds_CS_subPState_toNat, decide_eq_false_iff_not, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold hkdfMaxOkmLen at hokmLe; omega)]
    change ¬ (8161 ≤ okmLen); unfold hkdfMaxOkmLen at hokmLe; omega
  refine ir_br_false hcs ?_
  exact hkdf_blk11_ir F shaInv saltPtr ikmPtr infoPtr okmPtr retV dqSalt dqIkm dqInfo salt ikm info okmLen csn ab

/-! ## 4. Multi-Block HKDF-Expand Loop (Blocks 25 → 26 → 33|27..31 → 34 → 35 → 23|36 → 24) -/

private abbrev LoopAllocaInv (F : ShaState → List (BitVec 8) → ShaState)
    (prk info prkTail : List (BitVec 8)) (ab : AllocaId → BitVec 64) (ctr : Nat) : SepProp :=
  ptsToUninit (ab 0) 176 ∗
  ptsTo (ab 0 + 176#64) .full (HmacSha256Bytes [] prkTail (F sha256IV (hmacIpad F prk)) 1 (F sha256IV (hmacOpad F prk))) ∗
  ptsToUninit (ab 0 + 320#64) 156 ∗
  ptsTo (ab 0 + 476#64) .full (hkdfBlockAt F prk info (ctr - 1)) ∗
  ptsToUninit (ab 0 + 508#64) 52

private theorem demote_loop_alloca (F : ShaState → List (BitVec 8) → ShaState)
    (prk info prkTail : List (BitVec 8)) (ab : AllocaId → BitVec 64) (ctr : Nat)
    (hpt : prkTail.length = 63) :
    LoopAllocaInv F prk info prkTail ab ctr ⊢ |==> ptsToUninit (ab 0) 560 := by
  have h1 := ptsTo_demote_eq (ab 0 + 176#64)
    (HmacSha256Bytes [] prkTail (F sha256IV (hmacIpad F prk)) 1 (F sha256IV (hmacOpad F prk)))
    (length_hmacSha256Bytes (pending := []) (tail := prkTail) (by simpa using hpt))
  have h2 := ptsTo_demote_eq (ab 0 + 476#64) (hkdfBlockAt F prk info (ctr - 1)) (length_hkdfBlockAt F prk info (ctr - 1))
  unfold LoopAllocaInv
  refine Entails.trans (bupd_sep_pair (bupd_intro _) (bupd_sep_pair h1
    (bupd_sep_pair (bupd_intro _) (bupd_sep_pair h2 (bupd_intro _))))) (bupd_mono (Entails.of_eq ?_))
  rw [show (560 : Nat) = 176 + (144 + (156 + (32 + 52))) from rfl,
      ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]

private theorem hkdf_loop_blk24_ir {pl : LinkPlacement} (F : ShaState → List (BitVec 8) → ShaState)
    (shaInv : SepProp) (saltPtr ikmPtr infoPtr okmPtr : BitVec 64)
    (dqSalt dqIkm dqInfo : Dfrac) (salt ikm info prkTail : List (BitVec 8))
    (okmLen csn : Nat) {args : List Val} (ab : AllocaId → BitVec 64)
    {tailPost : List Val → SepProp} (hab : AllocaBaseOk [560] ab)
    (hokmLe : okmLen ≤ hkdfMaxOkmLen) (hokmNw : okmPtr.toNat + okmLen ≤ 2 ^ 64)
    (hpt : prkTail.length = 63)
    (ctr rem : Nat) (hctr1 : 1 ≤ ctr) (hrem1 : 1 ≤ rem) (hsum : 32 * ctr + rem = okmLen)
    (proc pend tailW : List (BitVec 8)) (oldPos : BitVec 8)
    (hmsg : proc ++ pend = hkdfBlockAt F (hkdfExtractBytes F salt ikm) info (ctr - 1) ++ info ++ [BitVec.ofNat 8 (ctr + 1)])
    (hproc64 : proc.length % 64 = 0) (hpendLe : pend.length ≤ 63) (htailW : tailW.length = 63 - pend.length)
    (hblkLt : 1 + proc.length / 64 < 2 ^ 55)
    (hih : ∀ rem' ctr', rem' < rem → 1 ≤ ctr' → 1 ≤ rem' → 32 * ctr' + rem' = okmLen →
      IRReaches spqrHkdfToSliceIR (hkdfCallees pl F shaInv csn) ab
        (HkdfIRPost F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info okmLen csn args ab)
        25 [.i64 (BitVec.ofNat 64 rem'), .i64 64#64, .i64 (BitVec.ofNat 64 info.length),
            .i64 (BitVec.ofNat 64 info.length), .i64 infoPtr, .i64 (BitVec.ofNat 64 ctr'),
            .i64 (okmPtr + BitVec.ofNat 64 (32 * ctr')), .i64 (BitVec.ofNat 64 okmLen)]
        (shaInv ∗ HkdfCallerFrame saltPtr ikmPtr infoPtr dqSalt dqIkm dqInfo salt ikm info ∗
          ptsTo okmPtr .full ((hkdfExpandTail F (hkdfExtractBytes F salt ikm) info 0 okmLen).take (32 * ctr')) ∗
          ptsToUninit (okmPtr + BitVec.ofNat 64 (32 * ctr')) rem' ∗
          LoopAllocaInv F (hkdfExtractBytes F salt ikm) info prkTail ab ctr')
        (tailPost := tailPost)) :
    let prk := hkdfExtractBytes F salt ikm
    let chunk := min rem 32
    IRReaches spqrHkdfToSliceIR (hkdfCallees pl F shaInv csn) ab
      (HkdfIRPost F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info okmLen csn args ab)
      24 [.i64 (BitVec.ofNat 64 pend.length), .i64 (okmPtr + BitVec.ofNat 64 (32 * ctr)),
          .i64 (BitVec.ofNat 64 chunk), .i64 (BitVec.ofNat 64 rem),
          .i64 (BitVec.ofNat 64 ctr), .i64 (BitVec.ofNat 64 okmLen),
          .i64 (BitVec.ofNat 64 info.length), .i64 (BitVec.ofNat 64 info.length), .i64 infoPtr]
      (shaInv ∗ HkdfCallerFrame saltPtr ikmPtr infoPtr dqSalt dqIkm dqInfo salt ikm info ∗
        ptsTo okmPtr .full ((hkdfExpandTail F prk info 0 okmLen).take (32 * ctr)) ∗
        ptsToUninit (okmPtr + BitVec.ofNat 64 (32 * ctr)) rem ∗
        ptsToUninit (ab 0) 176 ∗
        ptsTo (ab 0 + 176#64) .full (HmacSha256Bytes [] prkTail (F sha256IV (hmacIpad F prk)) 1 (F sha256IV (hmacOpad F prk))) ∗
        ptsTo (ab 0 + 320#64) .full pend ∗ ptsTo (ab 0 + 320#64 + BitVec.ofNat 64 pend.length) .full tailW ∗
        ptsToU8 (ab 0 + 383#64) .full oldPos ∗
        ptsTo (ab 0 + 384#64) .full (shaStateBytes ((chunks64 (hmacIpad F prk ++ proc)).foldl F sha256IV)) ∗
        ptsToU64 (ab 0 + 416#64) .full (BitVec.ofNat 64 (1 + proc.length / 64)) ∗
        ptsTo (ab 0 + 424#64) .full (shaStateBytes (F sha256IV (hmacOpad F prk))) ∗
        ptsToU64 (ab 0 + 456#64) .full 1#64 ∗
        ptsToUninit (ab 0 + 464#64) 12 ∗ ptsTo (ab 0 + 476#64) .full (hkdfBlockAt F prk info (ctr - 1)) ∗
        ptsToUninit (ab 0 + 508#64) 52)
      (tailPost := tailPost) := by
  intro prk chunk
  obtain ⟨ha8, ha560, ha_k⟩ := alloca560_facts hab
  set inSt := (chunks64 (hmacIpad F prk ++ proc)).foldl F sha256IV
  set opSt := F sha256IV (hmacOpad F prk)
  set wBs := HmacSha256Bytes pend tailW inSt (1 + proc.length / 64) opSt
  have hwLen : wBs.length = 144 := length_hmacSha256Bytes (by omega)
  have hblkNext : hmacWith F prk (proc ++ pend) = hkdfBlockAt F prk info ctr := by
    rw [hmsg]
    obtain ⟨m, rfl⟩ : ∃ m, ctr = m + 1 := ⟨ctr - 1, by omega⟩
    simp [hkdfBlockAt, prk, Nat.add_assoc]
  have hsp0 : ptsToUninit (ab 0) 176 = (ptsToUninit (ab 0) 144 ∗ ptsToUninit (ab 0 + 144#64) 32) := by
    rw [show (176 : Nat) = 144 + 32 from rfl, ptsToUninit_add (by decide)]
  have hsp508 : ptsToUninit (ab 0 + 508#64) 52 = (ptsToUninit (ab 0 + 508#64) 32 ∗ ptsToUninit (ab 0 + 540#64) 20) := by
    rw [show (52 : Nat) = 32 + 20 from rfl, ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add]
  have hpackW := hmacBytes_unpack_full (ab 0 + 320#64) (pend := pend) (tail := tailW)
    (inSt := inSt) (opSt := opSt) (n := 1 + proc.length / 64) (by omega)
  have h96 := hmacBytes_drop96_ptsTo (ab 0 + 320#64) (pend := pend) (tail := tailW)
    (inSt := inSt) (opSt := opSt) (n := 1 + proc.length / 64) (by omega)
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hpackW h96
  rw [← AtomSep.atomAddr_add_off_add (ab 0) 320 pend.length] at hpackW
  have hw96L : (wBs.drop 96).length = 48 := by simp [hwLen]
  hk_blk spqrHkdfToSlice_ir_24
  refine wpOps_sub (A := ptsToU64 (ab 0 + 416#64) .full _ ∗ ptsTo (ab 0 + 424#64) .full _ ∗ ptsToU64 (ab 0 + 456#64) .full _)
    (by ir_pull_frame) (Entails.of_eq h96) ?_
  hk_loadPQ (wBs.drop 96), 0
  refine wpOps_store8_at (addr := ab 0 + 383#64) (oldB := oldPos) (by simp [envGet, BitVec.add_assoc])
    (by simp [envGet]; rfl) (by ir_pull_frame) ?_; ir_pure
  have htrP : (BitVec.ofNat 32 pend.length).truncate 8 = BitVec.ofNat 8 pend.length := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
  rw [htrP]
  have hpackW' : (ptsTo (ab 0 + 320#64) .full pend ∗ ptsTo (ab 0 + 320#64 + BitVec.ofNat 64 pend.length) .full tailW ∗
      ptsToU8 (ab 0 + 383#64) .full (BitVec.ofNat 8 pend.length) ∗ ptsTo (ab 0 + 384#64) .full (shaStateBytes inSt) ∗
      ptsTo (ab 0 + 416#64) .full (wBs.drop 96)) = ptsTo (ab 0 + 320#64) .full wBs := by
    rw [← h96, ← hpackW]
  refine wpOps_sub (A := ptsTo (ab 0 + 320#64) .full pend ∗ ptsTo (ab 0 + 320#64 + BitVec.ofNat 64 pend.length) .full tailW ∗
      ptsToU8 (ab 0 + 383#64) .full (BitVec.ofNat 8 pend.length) ∗ ptsTo (ab 0 + 384#64) .full (shaStateBytes inSt) ∗
      ptsTo (ab 0 + 416#64) .full (wBs.drop 96)) (by ir_pull_frame) (Entails.of_eq hpackW') ?_
  refine wpOps_sub (A := ptsToUninit (ab 0) 176) (by ir_pull_frame)
    (Entails.of_eq (by rw [hsp0, ptsToUninit_split_blk24_dst (ab 0)])) ?_
  refine wpOps_sub (A := ptsToUninit (ab 0 + 508#64) 52) (by ir_pull_frame) (Entails.of_eq hsp508) ?_
  hk_loadQ wBs, 128; hk_loadQ wBs, 80; hk_storePQ (ab 0 + 96#64)
  hk_loadPQ wBs, 16; hk_storeQ (ab 0 + 128#64); hk_loadQ wBs, 0
  hk_storeQ (ab 0 + 80#64); hk_storePQ (ab 0 + 16#64)
  hk_loadPQ wBs, 48; hk_storeQ (ab 0); hk_storePQ (ab 0 + 48#64)
  simp only [List.drop_drop, Nat.reduceAdd, AtomSep.atomAddr_add_off_add]
  have hm0 := ptsTo_merge_144_leBytes (ab 0) wBs hwLen
  refine wpOps_sub (A := ptsTo (ab 0) .full wBs) (by rw [← hm0]; ir_pull_frame)
    (hmacOwn_of_ptsTo (ab 0) pend tailW inSt opSt (1 + proc.length / 64) ha8 (by omega) hpendLe htailW hblkLt) ?_
  refine wpOps_call_hmacFin (outPtr := ab 0 + 508#64) (hmacPtr := ab 0) (key := prk) (proc := proc) (pend := pend)
    (by simp [envGet]) (by simp [envGet])
    ⟨by have := (ha_k 508 (by decide)).1; omega, hproc64, hpendLe, hblkLt⟩ (by ir_pull_frame) fun _ => ?_; ir_pure
  rw [hblkNext]
  have hokmSp : ptsToUninit (okmPtr + BitVec.ofNat 64 (32 * ctr)) rem =
      (ptsToUninit (okmPtr + BitVec.ofNat 64 (32 * ctr)) chunk ∗
        ptsToUninit (okmPtr + BitVec.ofNat 64 (32 * ctr) + BitVec.ofNat 64 chunk) (rem - chunk)) := by
    have : rem = chunk + (rem - chunk) := by omega
    conv_lhs => rw [this, ptsToUninit_add (by omega)]
  have hcurNw : (okmPtr + BitVec.ofNat 64 (32 * ctr)).toNat + chunk ≤ 2 ^ 64 := by
    have hadd : (okmPtr + BitVec.ofNat 64 (32 * ctr)).toNat = okmPtr.toNat + 32 * ctr := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold hkdfMaxOkmLen at hokmLe; omega),
          Nat.mod_eq_of_lt (by omega)]
    omega
  have h508Nw : (ab 0 + 508#64).toNat + chunk ≤ 2 ^ 64 := by have := (ha_k 508 (by decide)).1; omega
  have hTsp := ptsTo_split_at (ab 0 + 508#64) .full (hkdfBlockAt F prk info ctr) chunk (by simp; omega) (by simp)
  refine wpOps_sub (A := ptsToUninit (okmPtr + BitVec.ofNat 64 (32 * ctr)) rem) (by ir_pull_frame) (Entails.of_eq hokmSp) ?_
  refine wpOps_call_memcpy (dst := okmPtr + BitVec.ofNat 64 (32 * ctr)) (src := ab 0 + 508#64)
    (srcBs := (hkdfBlockAt F prk info ctr).take chunk) (n := chunk)
    (by simp [envGet]) (by simp [envGet]) (by simp [envGet]; rfl)
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    ⟨by simp; omega, hcurNw, h508Nw⟩ (by rw [hTsp]; ir_pull_frame) fun mcRet => ?_; ir_pure
  refine wpOps_sub (A := ptsTo (ab 0 + 508#64) .full ((hkdfBlockAt F prk info ctr).take chunk) ∗
      ptsTo (ab 0 + 508#64 + BitVec.ofNat 64 chunk) .full ((hkdfBlockAt F prk info ctr).drop chunk))
    (by ir_pull_frame) (Entails.of_eq hTsp.symm) ?_
  have hTlen : (hkdfBlockAt F prk info ctr).length = 32 := length_hkdfBlockAt _ _ _ _
  hk_loadQ (hkdfBlockAt F prk info ctr), 0; hk_loadQ (hkdfBlockAt F prk info ctr), 16
  refine wpOps_storePairQ_full_at (addr := ab 0 + 476#64) (oldBs := hkdfBlockAt F prk info (ctr - 1))
    (by simp [envGet]) rfl rfl (length_hkdfBlockAt _ _ _ _) (by ir_pull_frame) ?_; ir_pure
  have hmT := ptsTo_merge_32_leBytes (ab 0 + 476#64) (hkdfBlockAt F prk info ctr) (length_hkdfBlockAt _ _ _ _)
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hmT
  have hdemW : (ptsToUninit (ab 0) 144 ∗ ptsToUninit (ab 0 + 144#64) 32 ∗
      ptsTo (ab 0 + 320#64) .full wBs ∗ ptsToUninit (ab 0 + 464#64) 12 ∗
      ptsTo (ab 0 + 508#64) .full (hkdfBlockAt F prk info ctr) ∗ ptsToUninit (ab 0 + 540#64) 20) ⊢
      |==> (ptsToUninit (ab 0) 176 ∗ ptsToUninit (ab 0 + 320#64) 156 ∗ ptsToUninit (ab 0 + 508#64) 52) := by
    refine Entails.trans (bupd_sep_pair (bupd_intro _) (bupd_sep_pair (bupd_intro _)
      (bupd_sep_pair (ptsTo_demote_eq (ab 0 + 320#64) wBs hwLen)
        (bupd_sep_pair (bupd_intro _) (bupd_sep_pair (ptsTo_demote_eq (ab 0 + 508#64) _ (length_hkdfBlockAt _ _ _ _))
          (bupd_intro _)))))) (bupd_mono (Entails.of_eq ?_))
    rw [hsp0, hsp508, show (156 : Nat) = 144 + 12 from rfl, ptsToUninit_add (by decide),
        AtomSep.atomAddr_add_off_add]; sep_perm
  refine wpTerm_condBr_sub (A := ptsTo (ab 0 + 476#64) .full _ ∗ ptsTo (ab 0 + 492#64) .full _)
    (by ir_pull_frame) (Entails.of_eq hmT) ?_
  refine wpTerm_condBr_bupd_sub (A := ptsToUninit (ab 0) 144 ∗ ptsToUninit (ab 0 + 144#64) 32 ∗
      ptsTo (ab 0 + 320#64) .full wBs ∗ ptsToUninit (ab 0 + 464#64) 12 ∗
      ptsTo (ab 0 + 508#64) .full (hkdfBlockAt F prk info ctr) ∗ ptsToUninit (ab 0 + 540#64) 20)
    (by ir_pull_frame) hdemW ?_
  have hsubR : BitVec.ofNat 64 rem - BitVec.ofNat 64 chunk = BitVec.ofNat 64 (rem - chunk) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, BitVec.toNat_ofNat]; unfold hkdfMaxOkmLen at hokmLe; omega),
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold hkdfMaxOkmLen at hokmLe; omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by unfold hkdfMaxOkmLen at hokmLe; omega)]
  have hmergeOkm :
      (ptsTo okmPtr .full ((hkdfExpandTail F prk info 0 okmLen).take (32 * ctr)) ∗
        ptsTo (okmPtr + BitVec.ofNat 64 (32 * ctr)) .full ((hkdfBlockAt F prk info ctr).take chunk)) =
      ptsTo okmPtr .full ((hkdfExpandTail F prk info 0 okmLen).take (32 * ctr + chunk)) := by
    have hpreL : ((hkdfExpandTail F prk info 0 okmLen).take (32 * ctr)).length = 32 * ctr := by
      rw [List.length_take_of_le (by rw [KdfExpandPure.length_hkdfExpandTail]; omega)]
    rw [ptsTo_merge_at okmPtr .full _ _ (32 * ctr) hpreL (by simp [hpreL]; omega),
        ← hkdfExpandTail_take_step F prk info okmLen ctr chunk (by omega) (by omega)]
  rw [hsubR]
  by_cases hdone : rem - chunk = 0
  · refine ir_br_true (by simp [hdone]) ?_
    have hfull : 32 * ctr + chunk = okmLen := by omega
    have htakeFull : (hkdfExpandTail F prk info 0 okmLen).take (32 * ctr + chunk) =
        hkdfToSliceUnchecked F salt ikm info okmLen := by
      rw [hfull, List.take_of_length_le (by rw [KdfExpandPure.length_hkdfExpandTail]),
          hkdfToSliceUnchecked_eq_expandTail]
    refine ir_bupd_sub (A := LoopAllocaInv F prk info prkTail ab (ctr + 1))
      (by unfold LoopAllocaInv; simp only [Nat.add_sub_cancel]; sep_perm)
      (demote_loop_alloca F prk info prkTail ab (ctr + 1) hpt) ?_
    refine IRReaches.conseq ?_ (hkdf_blk10_ir F shaInv saltPtr ikmPtr infoPtr okmPtr mcRet
      dqSalt dqIkm dqInfo salt ikm info okmLen csn ab hokmLe)
    rw [hdone, ptsToUninit_zero, AtomSep.emp_sepConj, ← htakeFull, ← hmergeOkm]; sep_perm
  · have hrem'1 : 1 ≤ rem - chunk := by omega
    have hne : (BitVec.ofNat 64 (rem - chunk) == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      have h := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold hkdfMaxOkmLen at hokmLe; omega)] at h
      exact hdone h
    refine ir_br_false hne ?_
    have hch32 : chunk = 32 := by dsimp only [chunk]; omega
    have h32c : 32 * ctr + chunk = 32 * (ctr + 1) := by omega
    have haddPtr : okmPtr + BitVec.ofNat 64 (32 * ctr) + BitVec.ofNat 64 chunk =
        okmPtr + BitVec.ofNat 64 (32 * (ctr + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, h32c]
    have haddCtr : BitVec.ofNat 64 ctr + 1#64 = BitVec.ofNat 64 (ctr + 1) := by
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
    rw [h32c, haddCtr, show BitVec.zeroExtend 64 0x40#32 = 64#64 from rfl]
    refine IRReaches.conseq ?_ (hih (rem - chunk) (ctr + 1) (by omega) (by omega) hrem'1 (by omega))
    rw [haddPtr, ← h32c, ← hmergeOkm]
    unfold LoopAllocaInv; simp only [Nat.add_sub_cancel]; sep_perm

private theorem hkdf_loop_blk34_ir {pl : LinkPlacement} (F : ShaState → List (BitVec 8) → ShaState)
    (shaInv : SepProp) (saltPtr ikmPtr infoPtr okmPtr : BitVec 64)
    (dqSalt dqIkm dqInfo : Dfrac) (salt ikm info prkTail : List (BitVec 8))
    (okmLen csn : Nat) {args : List Val} (ab : AllocaId → BitVec 64)
    {tailPost : List Val → SepProp} (hab : AllocaBaseOk [560] ab)
    (hokmLe : okmLen ≤ hkdfMaxOkmLen) (hokmNw : okmPtr.toNat + okmLen ≤ 2 ^ 64)
    (hpt : prkTail.length = 63)
    (ctr rem : Nat) (hctr1 : 1 ≤ ctr) (hrem1 : 1 ≤ rem) (hsum : 32 * ctr + rem = okmLen)
    (proc pend tailW : List (BitVec 8))
    (hmsg : proc ++ pend = hkdfBlockAt F (hkdfExtractBytes F salt ikm) info (ctr - 1) ++ info)
    (hproc64 : proc.length % 64 = 0) (hpendLe : pend.length ≤ 63) (htailW : tailW.length = 63 - pend.length)
    (hblkLt : 2 + proc.length / 64 < 2 ^ 55)
    (hih : ∀ rem' ctr', rem' < rem → 1 ≤ ctr' → 1 ≤ rem' → 32 * ctr' + rem' = okmLen →
      IRReaches spqrHkdfToSliceIR (hkdfCallees pl F shaInv csn) ab
        (HkdfIRPost F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info okmLen csn args ab)
        25 [.i64 (BitVec.ofNat 64 rem'), .i64 64#64, .i64 (BitVec.ofNat 64 info.length),
            .i64 (BitVec.ofNat 64 info.length), .i64 infoPtr, .i64 (BitVec.ofNat 64 ctr'),
            .i64 (okmPtr + BitVec.ofNat 64 (32 * ctr')), .i64 (BitVec.ofNat 64 okmLen)]
        (shaInv ∗ HkdfCallerFrame saltPtr ikmPtr infoPtr dqSalt dqIkm dqInfo salt ikm info ∗
          ptsTo okmPtr .full ((hkdfExpandTail F (hkdfExtractBytes F salt ikm) info 0 okmLen).take (32 * ctr')) ∗
          ptsToUninit (okmPtr + BitVec.ofNat 64 (32 * ctr')) rem' ∗
          LoopAllocaInv F (hkdfExtractBytes F salt ikm) info prkTail ab ctr')
        (tailPost := tailPost)) :
    let prk := hkdfExtractBytes F salt ikm
    let chunk := min rem 32
    IRReaches spqrHkdfToSliceIR (hkdfCallees pl F shaInv csn) ab
      (HkdfIRPost F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info okmLen csn args ab)
      34 [.i64 (BitVec.ofNat 64 ctr), .i64 (okmPtr + BitVec.ofNat 64 (32 * ctr)),
          .i64 (BitVec.ofNat 64 chunk), .i64 (BitVec.ofNat 64 rem),
          .i64 (BitVec.ofNat 64 okmLen), .i64 (BitVec.ofNat 64 info.length),
          .i64 (BitVec.ofNat 64 info.length), .i64 infoPtr]
      (shaInv ∗ HkdfCallerFrame saltPtr ikmPtr infoPtr dqSalt dqIkm dqInfo salt ikm info ∗
        ptsTo okmPtr .full ((hkdfExpandTail F prk info 0 okmLen).take (32 * ctr)) ∗
        ptsToUninit (okmPtr + BitVec.ofNat 64 (32 * ctr)) rem ∗
        ptsToUninit (ab 0) 176 ∗
        ptsTo (ab 0 + 176#64) .full (HmacSha256Bytes [] prkTail (F sha256IV (hmacIpad F prk)) 1 (F sha256IV (hmacOpad F prk))) ∗
        ptsTo (ab 0 + 320#64) .full pend ∗ ptsTo (ab 0 + 320#64 + BitVec.ofNat 64 pend.length) .full tailW ∗
        ptsToU8 (ab 0 + 383#64) .full (BitVec.ofNat 8 pend.length) ∗
        ptsTo (ab 0 + 384#64) .full (shaStateBytes ((chunks64 (hmacIpad F prk ++ proc)).foldl F sha256IV)) ∗
        ptsToU64 (ab 0 + 416#64) .full (BitVec.ofNat 64 (1 + proc.length / 64)) ∗
        ptsTo (ab 0 + 424#64) .full (shaStateBytes (F sha256IV (hmacOpad F prk))) ∗
        ptsToU64 (ab 0 + 456#64) .full 1#64 ∗
        ptsToUninit (ab 0 + 464#64) 12 ∗ ptsTo (ab 0 + 476#64) .full (hkdfBlockAt F prk info (ctr - 1)) ∗
        ptsToUninit (ab 0 + 508#64) 52)
      (tailPost := tailPost) := by
  intro prk chunk
  obtain ⟨ha8, ha560, ha_k⟩ := alloca560_facts hab
  have hctrLt255 : ctr < 255 := by unfold hkdfMaxOkmLen at hokmLe; omega
  hk_blk spqrHkdfToSlice_ir_34
  have hne255 : ConditionHolds .EQ (AtomSep.subPState (BitVec.ofNat 64 ctr) 0xff#64) = false := by
    rw [AtomSep.conditionHolds_EQ_subPState, beq_eq_false_iff_ne]; intro heq
    have h := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
    change ctr = 255 at h; omega
  refine ir_br_false hne255 ?_
  hk_blk spqrHkdfToSlice_ir_35
  refine wpOps_load8_u8 (addr := ab 0 + 383#64) (by simp [envGet, BitVec.add_assoc]) (by ir_pull_frame) ?_; ir_pure
  have hsp0_1 : ptsToUninit (ab 0) 176 = (ptsToUninit (ab 0) 1 ∗ ptsToUninit (ab 0 + 1#64) 175) := by
    rw [show (176 : Nat) = 1 + 175 from rfl, ptsToUninit_add (by decide)]
  refine wpOps_sub (A := ptsToUninit (ab 0) 176) (by ir_pull_frame) (Entails.of_eq hsp0_1) ?_
  refine wpOps_store8_uninit_at (addr := ab 0) (by simp [envGet]) rfl (by ir_pull_frame) ?_; ir_pure
  have hctrB : ((BitVec.ofNat 64 ctr).truncate 32 + 1#32).truncate 8 = BitVec.ofNat 8 (ctr + 1) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [hctrB]
  have hpos32 : (BitVec.ofNat 8 pend.length).zeroExtend 32 = BitVec.ofNat 32 pend.length := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
  have hpos64 : ((BitVec.ofNat 8 pend.length).zeroExtend 32).zeroExtend 64 = BitVec.ofNat 64 pend.length := by
    rw [hpos32]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
  by_cases hp63 : pend.length = 63
  · have heq63 : ConditionHolds .EQ (AtomSep.subPState ((BitVec.ofNat 8 pend.length).zeroExtend 32) 0x3f#32) = true := by
      rw [hpos32, hp63, AtomSep.conditionHolds_EQ_subPState]; decide
    refine ir_br_true heq63 ?_
    hk_blk spqrHkdfToSlice_ir_23
    rw [hpos64, hp63]
    have htw0 : tailW = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [htw0, ptsTo_nil, AtomSep.emp_sepConj]
    have hdem383 : ptsToU8 (ab 0 + 383#64) .full (BitVec.ofNat 8 63) ⊢ |==> ptsToUninit (ab 0 + 383#64) 1 :=
      ptsTo_demote_eq (ab 0 + 383#64) _ rfl
    refine wpOps_bupd_sub (A := ptsToU8 (ab 0 + 383#64) .full (BitVec.ofNat 8 63)) (by ir_pull_frame) hdem383 ?_
    have h383Nw : (ab 0 + 383#64).toNat + 1 ≤ 2 ^ 64 := by have := (ha_k 383 (by decide)).1; omega
    refine wpOps_call_memcpy (dst := ab 0 + 383#64) (src := ab 0) (srcBs := [BitVec.ofNat 8 (ctr + 1)]) (n := 1)
      (by simp [envGet, BitVec.add_assoc]) (by simp [envGet]) (by simp [envGet]; rfl) (by decide)
      ⟨rfl, h383Nw, by omega⟩ (by ir_pull_frame) fun _ => ?_; ir_pure
    refine wpOps_load64 (v := BitVec.ofNat 64 (1 + proc.length / 64))
      (by simp [envGet, BitVec.add_assoc]; ir_pull_frame) ?_; ir_pure
    refine wpOps_store64 (oldV := BitVec.ofNat 64 (1 + proc.length / 64))
      (by simp [envGet, BitVec.add_assoc]; ir_pull_frame) ?_; ir_pure
    have hblk64 : (ptsTo (ab 0 + 320#64) .full pend ∗ ptsTo (ab 0 + 383#64) .full [BitVec.ofNat 8 (ctr + 1)]) =
        ptsTo (ab 0 + 320#64) .full (pend ++ [BitVec.ofNat 8 (ctr + 1)]) := by
      rw [show ab 0 + 383#64 = (ab 0 + 320#64) + 63#64 by bv_omega]
      exact ptsTo_merge_at (ab 0 + 320#64) .full pend _ 63 hp63 (by simp [hp63])
    have h384a : (ab 0 + 384#64).toNat % 4 = 0 := (ha_k 384 (by decide)).2.2 (by decide)
    have h384n : (ab 0 + 384#64).toNat + 32 ≤ 2 ^ 64 := by have := (ha_k 384 (by decide)).1; omega
    have h320n : (ab 0 + 320#64).toNat + 64 ≤ 2 ^ 64 := by have := (ha_k 320 (by decide)).1; omega
    refine wpOps_call_sha256 (stPtr := ab 0 + 384#64) (blkPtr := ab 0 + 320#64) (n := 1)
      (bs := pend ++ [BitVec.ofNat 8 (ctr + 1)])
      (by simp [envGet]) (by simp [envGet]) (by simp [envGet])
      ⟨h384a, h384n, by simp [hp63], Nat.le_refl 1, by decide, by simp [hp63]; omega⟩
      (by rw [← hblk64]; ir_pull_frame) ?_; ir_pure
    refine ir_bupd_sub (A := ptsToU8 (ab 0) .full _ ∗ ptsToUninit (ab 0 + 1#64) 175)
      (by ir_pull_frame) (demote_b1_176 (ab 0) (BitVec.ofNat 8 (ctr + 1))) ?_
    have hfold : (chunks64 (pend ++ [BitVec.ofNat 8 (ctr + 1)])).foldl F
        ((chunks64 (hmacIpad F prk ++ proc)).foldl F sha256IV) =
        (chunks64 (hmacIpad F prk ++ (proc ++ (pend ++ [BitVec.ofNat 8 (ctr + 1)])))).foldl F sha256IV := by
      rw [← List.append_assoc (hmacIpad F prk) proc]
      exact (foldl_chunks64_append_of_dvd F sha256IV (xs := hmacIpad F prk ++ proc) (ys := pend ++ [BitVec.ofNat 8 (ctr + 1)])
        (by rw [List.length_append, length_hmacIpad]; exact Nat.dvd_add (by decide) (Nat.dvd_of_mod_eq_zero hproc64))).symm
    have hcnt : BitVec.ofNat 64 (1 + proc.length / 64) + 1#64 =
        BitVec.ofNat 64 (1 + (proc ++ (pend ++ [BitVec.ofNat 8 (ctr + 1)])).length / 64) := by
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      congr 1; simp [List.length_append, hp63]; omega
    have hsp64 : ptsTo (ab 0 + 320#64) .full (pend ++ [BitVec.ofNat 8 (ctr + 1)]) =
        (ptsTo (ab 0 + 320#64) .full ((pend ++ [BitVec.ofNat 8 (ctr + 1)]).take 63) ∗
          ptsToU8 (ab 0 + 383#64) .full (BitVec.ofNat 8 (ctr + 1))) := by
      have h := ptsTo_split_at (ab 0 + 320#64) .full (pend ++ [BitVec.ofNat 8 (ctr + 1)]) 63 (by simp [hp63]) (by simp [hp63])
      rw [AtomSep.atomAddr_add_off_add, List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append] at h
      exact h
    rw [show BitVec.zeroExtend 64 0#32 = BitVec.ofNat 64 ([] : List (BitVec 8)).length from rfl]
    refine IRReaches.conseq ?_
      (hkdf_loop_blk24_ir F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info prkTail
        okmLen csn ab hab hokmLe hokmNw hpt ctr rem hctr1 hrem1 hsum
        (proc ++ (pend ++ [BitVec.ofNat 8 (ctr + 1)])) [] ((pend ++ [BitVec.ofNat 8 (ctr + 1)]).take 63)
        (BitVec.ofNat 8 (ctr + 1)) (by rw [List.append_nil, ← List.append_assoc, hmsg])
        (by simp [List.length_append, hp63]; omega) (by decide) (by simp [hp63])
        (by simp [List.length_append, hp63]; omega) hih)
    rw [hfold, hcnt, hsp64, show ab 0 + 560#64 + 0xffffffffffffff70#64 = ab 0 + 416#64 by bv_omega]
    simp only [List.length_nil, ptsTo_nil, AtomSep.emp_sepConj, BitVec.add_zero]; sep_perm
  · have hlt63 : pend.length < 63 := by omega
    have hne63 : ConditionHolds .EQ (AtomSep.subPState ((BitVec.ofNat 8 pend.length).zeroExtend 32) 0x3f#32) = false := by
      rw [hpos32, AtomSep.conditionHolds_EQ_subPState, beq_eq_false_iff_ne]; intro heq
      have h := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
      change pend.length = 63 at h; omega
    refine ir_br_false hne63 ?_
    hk_blk spqrHkdfToSlice_ir_36
    obtain ⟨b0, tail', htw⟩ : ∃ b0 tail', tailW = b0 :: tail' := by
      cases tailW with
      | nil => simp at htailW; omega
      | cons b0 tail' => exact ⟨b0, tail', rfl⟩
    have hspT : ptsTo (ab 0 + 320#64 + BitVec.ofNat 64 pend.length) .full tailW =
        (ptsToU8 (ab 0 + 320#64 + BitVec.ofNat 64 pend.length) .full b0 ∗
          ptsTo (ab 0 + 320#64 + BitVec.ofNat 64 (pend.length + 1)) .full tail') := by
      rw [htw, show b0 :: tail' = [b0] ++ tail' from rfl,
          ptsTo_append (by simp; rw [htw] at htailW; simp at htailW; omega)]
      simp only [List.length_singleton, BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
    refine wpOps_sub (A := ptsTo (ab 0 + 320#64 + BitVec.ofNat 64 pend.length) .full tailW)
      (by ir_pull_frame) (Entails.of_eq hspT) ?_
    refine wpOps_store8_at (addr := ab 0 + 320#64 + BitVec.ofNat 64 pend.length) (oldB := b0)
      (by simp [envGet, hpos64]) (by simp [envGet]; rfl) (by ir_pull_frame) ?_; ir_pure
    refine ir_bupd_sub (A := ptsToU8 (ab 0) .full _ ∗ ptsToUninit (ab 0 + 1#64) 175)
      (by ir_pull_frame) (demote_b1_176 (ab 0) (BitVec.ofNat 8 (ctr + 1))) ?_
    have htrC : (BitVec.ofNat 32 ctr + 1#32).truncate 8 =
        BitVec.ofNat 8 (ctr + 1) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hp1 : ((BitVec.ofNat 64 pend.length).truncate 32 + 1#32).zeroExtend 64 =
        BitVec.ofNat 64 (pend ++ [BitVec.ofNat 8 (ctr + 1)]).length := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hpos64, htrC, hp1]
    have hmgP : (ptsTo (ab 0 + 320#64) .full pend ∗
        ptsToU8 (ab 0 + 320#64 + BitVec.ofNat 64 pend.length) .full (BitVec.ofNat 8 (ctr + 1))) =
        ptsTo (ab 0 + 320#64) .full (pend ++ [BitVec.ofNat 8 (ctr + 1)]) :=
      ptsTo_merge_at (ab 0 + 320#64) .full pend _ pend.length rfl (by simp; omega)
    refine IRReaches.conseq ?_
      (hkdf_loop_blk24_ir F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info prkTail
        okmLen csn ab hab hokmLe hokmNw hpt ctr rem hctr1 hrem1 hsum
        proc (pend ++ [BitVec.ofNat 8 (ctr + 1)]) tail' (BitVec.ofNat 8 pend.length)
        (by rw [← List.append_assoc, hmsg]) hproc64 (by simp; omega)
        (by rw [htw] at htailW; simp at htailW ⊢; omega) (by omega) hih)
    rw [← hmgP, show (pend ++ [BitVec.ofNat 8 (ctr + 1)]).length = pend.length + 1 by simp]; sep_perm

set_option maxHeartbeats 800000 in
private theorem hkdf_loop_blk25_ir {pl : LinkPlacement} (F : ShaState → List (BitVec 8) → ShaState)
    (shaInv : SepProp) (saltPtr ikmPtr infoPtr okmPtr : BitVec 64)
    (dqSalt dqIkm dqInfo : Dfrac) (salt ikm info prkTail : List (BitVec 8))
    (okmLen csn : Nat) {args : List Val} (ab : AllocaId → BitVec 64)
    {tailPost : List Val → SepProp} (hab : AllocaBaseOk [560] ab)
    (hinfoNw : infoPtr.toNat + info.length ≤ 2 ^ 64) (hinfoLt : info.length < 2 ^ 60)
    (hokmLe : okmLen ≤ hkdfMaxOkmLen) (hokmNw : okmPtr.toNat + okmLen ≤ 2 ^ 64)
    (hpt : prkTail.length = 63)
    (rem0 ctr0 : Nat) (hctr0 : 1 ≤ ctr0) (hrem0 : 1 ≤ rem0) (hsum0 : 32 * ctr0 + rem0 = okmLen) :
    let prk := hkdfExtractBytes F salt ikm
    IRReaches spqrHkdfToSliceIR (hkdfCallees pl F shaInv csn) ab
      (HkdfIRPost F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info okmLen csn args ab)
      25 [.i64 (BitVec.ofNat 64 rem0), .i64 64#64, .i64 (BitVec.ofNat 64 info.length),
          .i64 (BitVec.ofNat 64 info.length), .i64 infoPtr, .i64 (BitVec.ofNat 64 ctr0),
          .i64 (okmPtr + BitVec.ofNat 64 (32 * ctr0)), .i64 (BitVec.ofNat 64 okmLen)]
      (shaInv ∗ HkdfCallerFrame saltPtr ikmPtr infoPtr dqSalt dqIkm dqInfo salt ikm info ∗
        ptsTo okmPtr .full ((hkdfExpandTail F prk info 0 okmLen).take (32 * ctr0)) ∗
        ptsToUninit (okmPtr + BitVec.ofNat 64 (32 * ctr0)) rem0 ∗
        LoopAllocaInv F prk info prkTail ab ctr0)
      (tailPost := tailPost) := by
  intro prk
  suffices ∀ rem ctr, 1 ≤ ctr → 1 ≤ rem → 32 * ctr + rem = okmLen →
      IRReaches spqrHkdfToSliceIR (hkdfCallees pl F shaInv csn) ab
        (HkdfIRPost F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info okmLen csn args ab)
        25 [.i64 (BitVec.ofNat 64 rem), .i64 64#64, .i64 (BitVec.ofNat 64 info.length),
            .i64 (BitVec.ofNat 64 info.length), .i64 infoPtr, .i64 (BitVec.ofNat 64 ctr),
            .i64 (okmPtr + BitVec.ofNat 64 (32 * ctr)), .i64 (BitVec.ofNat 64 okmLen)]
        (shaInv ∗ HkdfCallerFrame saltPtr ikmPtr infoPtr dqSalt dqIkm dqInfo salt ikm info ∗
          ptsTo okmPtr .full ((hkdfExpandTail F prk info 0 okmLen).take (32 * ctr)) ∗
          ptsToUninit (okmPtr + BitVec.ofNat 64 (32 * ctr)) rem ∗
          LoopAllocaInv F prk info prkTail ab ctr)
        (tailPost := tailPost) from this rem0 ctr0 hctr0 hrem0 hsum0
  intro rem; induction rem using Nat.strongRecOn with | ind rem ih =>
  intro ctr hctr1 hrem1 hsum
  have hih' : ∀ rem' ctr', rem' < rem → 1 ≤ ctr' → 1 ≤ rem' → 32 * ctr' + rem' = okmLen → _ :=
    fun rem' ctr' hlt hc hr hs => ih rem' hlt ctr' hc hr hs
  obtain ⟨ha8, ha560, ha_k⟩ := alloca560_facts hab
  have h384a : (ab 0 + 384#64).toNat % 4 = 0 := (ha_k 384 (by decide)).2.2 (by decide)
  have h384n : (ab 0 + 384#64).toNat + 32 ≤ 2 ^ 64 := by have := (ha_k 384 (by decide)).1; omega
  have h320n : (ab 0 + 320#64).toNat + 64 ≤ 2 ^ 64 := by have := (ha_k 320 (by decide)).1; omega
  have h352n : (ab 0 + 352#64).toNat + 32 ≤ 2 ^ 64 := by have := (ha_k 352 (by decide)).1; omega
  set bs0 := HmacSha256Bytes [] prkTail (F sha256IV (hmacIpad F prk)) 1 (F sha256IV (hmacOpad F prk))
  have hbs0 : bs0.length = 144 := length_hmacSha256Bytes (pending := []) (tail := prkTail) (by simpa using hpt)
  set prev := hkdfBlockAt F prk info (ctr - 1)
  have hprevL : prev.length = 32 := length_hkdfBlockAt F prk info (ctr - 1)
  have hsp320 : ptsToUninit (ab 0 + 320#64) 156 = (ptsToUninit (ab 0 + 320#64) 144 ∗ ptsToUninit (ab 0 + 464#64) 12) := by
    rw [show (156 : Nat) = 144 + 12 from rfl, ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add]
  unfold LoopAllocaInv
  hk_blk spqrHkdfToSlice_ir_25
  refine wpOps_sub (A := ptsToUninit (ab 0) 176) (by ir_pull_frame) (Entails.of_eq (ptsToUninit_split_blk12_scr (ab 0))) ?_
  refine wpOps_sub (A := ptsToUninit (ab 0 + 320#64) 156) (by ir_pull_frame)
    (Entails.of_eq (by rw [hsp320, ptsToUninit_split5 (ab 0 + 320#64)])) ?_
  hk_loadQ bs0, 104; hk_loadQ bs0, 120
  refine wpOps_load64_slice_val (bs := bs0) (off := 96) (v := 1#64) (by omega) (by omega) (hmacBytes_u64_96 hpt)
    (by ir_pull_frame) (by simp [envGet, BitVec.add_assoc]) ?_; ir_pure
  refine wpOps_load64_slice_val (bs := bs0) (off := 136) (v := 1#64) (by omega) (by omega) (hmacBytes_u64_136 hpt)
    (by ir_pull_frame) (by simp [envGet, BitVec.add_assoc]) ?_; ir_pure
  hk_storeQ (ab 0 + 40#64); hk_storeQ (ab 0 + 56#64); hk_loadPQ bs0, 64
  refine wpOps_store64_uninit_at (addr := ab 0 + 32#64) (newV := 1#64) (by simp [envGet]) rfl (by ir_pull_frame) ?_; ir_pure
  refine wpOps_store64_uninit_at (addr := ab 0 + 72#64) (newV := 1#64) (by simp [envGet]) rfl (by ir_pull_frame) ?_; ir_pure
  hk_storePQ (ab 0); hk_storePQ (ab 0 + 384#64)
  have hm48 : (ptsToU64 (ab 0 + 32#64) .full 1#64 ∗
      ptsTo (ab 0 + 40#64) .full (leBytes128 (word128OfBytesLE ((bs0.drop 104).take 16) 0)) ∗
      ptsTo (ab 0 + 56#64) .full (leBytes128 (word128OfBytesLE ((bs0.drop 120).take 16) 0)) ∗
      ptsToU64 (ab 0 + 72#64) .full 1#64) = ptsTo (ab 0 + 32#64) .full ((bs0.drop 96).take 48) := by
    simp only [leBytes128_chunk (by omega : 104 + 16 ≤ bs0.length), leBytes128_chunk (by omega : 120 + 16 ≤ bs0.length)]
    have h40 := ptsTo_merge_tail40 (ab 0 + 40#64) bs0 hbs0
    have h48' := ptsTo_merge_tail48 (ab 0 + 32#64) bs0 hbs0
    simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at h40 h48'
    rw [show (bs0.drop 136).take 8 = leBytes64 1#64 from hmacBytes_u64_136 hpt] at h40
    rw [show (bs0.drop 96).take 8 = leBytes64 1#64 from hmacBytes_u64_96 hpt] at h48'
    rw [← h48', ← h40]; unfold ptsToU64; sep_perm
  have h48L : ((bs0.drop 96).take 48).length = 48 := by simp; omega
  refine wpOps_sub (A := ptsToU64 (ab 0 + 32#64) .full 1#64 ∗ _ ∗ _ ∗ ptsToU64 (ab 0 + 72#64) .full 1#64)
    (by ir_pull_frame) (Entails.of_eq hm48) ?_
  hk_loadPQ ((bs0.drop 96).take 48), 0; hk_storePQ (ab 0 + 416#64)
  hk_loadPQ bs0, 32; hk_loadQ ((bs0.drop 96).take 48), 32
  hk_storePQ (ab 0 + 352#64); hk_storeQ (ab 0 + 448#64)
  refine wpOps_load8_slice (base := ab 0 + 368#64) (bs := (bs0.drop 48).take 16) (off := 15) (by simp; omega) (by simp)
    (by rw [leBytes128_chunk (by omega : 48 + 16 ≤ bs0.length)]; ir_pull_frame)
    (by simp [envGet, BitVec.add_assoc]) ?_; ir_pure
  rw [hmacBytes_byte63 hpt]
  hk_loadPQ bs0, 0; hk_storePQ (ab 0 + 320#64)
  simp only [drop_take_drop_take bs0 96 0 16 48 (by decide), drop_take_drop_take bs0 96 16 16 48 (by decide),
    drop_take_drop_take bs0 96 32 16 48 (by decide), Nat.reduceAdd, AtomSep.atomAddr_add_off_add]
  have hmWork := ptsTo_merge_144_leBytes (ab 0 + 320#64) bs0 hbs0
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hmWork
  rw [leBytes128_chunk (by omega : 48 + 16 ≤ bs0.length)] at hmWork
  refine wpTerm_condBr_sub (A := ptsTo (ab 0 + 320#64) .full bs0) (by rw [← hmWork]; ir_pull_frame) Entails.rfl ?_
  refine wpTerm_condBr_bupd_sub (A := ptsTo (ab 0) .full ((bs0.drop 64).take 16) ∗
      ptsTo (ab 0 + 16#64) .full ((bs0.drop 80).take 16) ∗
      ptsTo (ab 0 + 32#64) .full ((bs0.drop 96).take 48) ∗ ptsToUninit (ab 0 + 80#64) 96)
    (by simp only [leBytes128_chunk (by omega : 64 + 16 ≤ bs0.length),
          leBytes128_chunk (by omega : 80 + 16 ≤ bs0.length)]; ir_pull_frame)
    (demote_scr_176 (ab 0) bs0 hbs0) ?_
  rw [csel_min32_ir (by unfold hkdfMaxOkmLen at hokmLe; omega)]
  refine ir_br_false (by decide) ?_
  -- Block 26: copy 32-byte prev from ab 0 + 476 to ab 0 + 320, set pos = 32, branch info.length < 32
  hk_blk spqrHkdfToSlice_ir_26
  have hspBs0 := hmacBytes_unpack_nil (ab 0 + 320#64) (tail := prkTail)
    (inSt := F sha256IV (hmacIpad F prk)) (opSt := F sha256IV (hmacOpad F prk)) (n := 1) hpt
  have hspTail := ptsTo_split_at (ab 0 + 320#64) .full prkTail 32 (by omega) (by omega)
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hspBs0 hspTail
  refine wpOps_sub (A := ptsTo (ab 0 + 320#64) .full bs0) (by ir_pull_frame)
    (Entails.of_eq (by rw [hspBs0, hspTail])) ?_
  hk_loadPQ prev, 0
  refine wpOps_storePairQ_full_at (addr := ab 0 + 320#64) (oldBs := prkTail.take 32)
    (by simp [envGet]) rfl rfl (by simp [hpt]) (by ir_pull_frame) ?_; ir_pure
  have hmPrev := ptsTo_merge_32_leBytes (ab 0 + 320#64) prev hprevL
  refine wpOps_sub (A := ptsTo (ab 0 + 320#64) .full _ ∗ ptsTo (ab 0 + 320#64 + 16#64) .full _)
    (by ir_pull_frame) (Entails.of_eq hmPrev) ?_
  refine wpOps_store8_at (addr := ab 0 + 383#64) (oldB := 0#8)
    (by simp [envGet, BitVec.add_assoc]) (by simp [envGet]; rfl) (by ir_pull_frame) ?_; ir_pure
  have hpos32_eq : (((BitVec.zeroExtend 64 (BitVec.zeroExtend 32 0#8)).truncate 32) ||| 32#32) = 32#32 := rfl
  have hpos32_b : (32#32 : BitVec 32).truncate 8 = 32#8 := rfl
  rw [hpos32_eq, hpos32_b]
  have hfoldNil : F sha256IV (hmacIpad F prk) = (chunks64 (hmacIpad F prk ++ [])).foldl F sha256IV := by
    rw [List.append_nil, foldl_chunks64_single F sha256IV (length_hmacIpad F prk)]
  by_cases hlt32 : info.length < 32
  · have hcc : ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 info.length)
        (64#64 - (0#32 ||| 32#32).zeroExtend 64)) = true := by
      rw [show (64#64 : BitVec 64) - (0#32 ||| 32#32).zeroExtend 64 = 32#64 from rfl,
          VDec.IR.conditionHolds_CC_subPState_toNat, decide_eq_true_eq, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : info.length < 2 ^ 64)]
      exact hlt32
    refine ir_br_true hcc ?_
    hk_blk spqrHkdfToSlice_ir_33
    refine wpOps_bupd_sub (A := ptsTo (ab 0 + 352#64) .full (prkTail.drop 32)) (by ir_pull_frame)
      (demote_take_at (ab 0 + 352#64) (prkTail.drop 32) info.length (by simp [hpt]; omega) (by simp [hpt])) ?_
    refine wpOps_call_memcpy (dst := ab 0 + 352#64) (src := infoPtr) (srcBs := info) (n := info.length)
      (by simp [envGet, BitVec.add_assoc]) (by simp [envGet]) (by simp [envGet]; rfl)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
      ⟨rfl, by omega, hinfoNw⟩ (by unfold HkdfCallerFrame; ir_pull_frame) fun _ => ?_; ir_pure
    refine wpOps_store8_at (addr := ab 0 + 383#64) (oldB := 32#8)
      (by simp [envGet, BitVec.add_assoc]) (by simp [envGet]; rfl) (by ir_pull_frame) ?_; ir_pure
    have hmgPI : (ptsTo (ab 0 + 320#64) .full prev ∗ ptsTo (ab 0 + 352#64) .full info) =
        ptsTo (ab 0 + 320#64) .full (prev ++ info) := by
      rw [show ab 0 + 352#64 = (ab 0 + 320#64) + 32#64 by bv_omega]
      exact ptsTo_merge_at (ab 0 + 320#64) .full prev info 32 hprevL (by omega)
    have htr32 : (32#32 + BitVec.ofNat 32 info.length).truncate 8 = BitVec.ofNat 8 (prev ++ info).length := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat, hprevL]
    rw [htr32]
    refine IRReaches.conseq ?_
      (hkdf_loop_blk34_ir F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info prkTail
        okmLen csn ab hab hokmLe hokmNw hpt ctr rem hctr1 hrem1 hsum [] (prev ++ info)
        ((prkTail.drop 32).drop info.length) rfl rfl (by simp [hprevL]; omega)
        (by simp [hpt, hprevL]) (by decide) hih')
    rw [← hmgPI, ← hfoldNil, show ab 0 + 320#64 + BitVec.ofNat 64 (prev ++ info).length =
      ab 0 + 352#64 + BitVec.ofNat 64 info.length by rw [List.length_append, hprevL]; bv_omega]
    unfold HkdfCallerFrame; simp only [List.length_nil, Nat.zero_div, Nat.add_zero]; sep_perm
  · have hge32 : 32 ≤ info.length := by omega
    have hcc : ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 info.length)
        (64#64 - (0#32 ||| 32#32).zeroExtend 64)) = false := by
      rw [show (64#64 : BitVec 64) - (0#32 ||| 32#32).zeroExtend 64 = 32#64 from rfl,
          VDec.IR.conditionHolds_CC_subPState_toNat, decide_eq_false_iff_not]
      simp [BitVec.toNat_ofNat]; omega
    refine ir_br_false hcc ?_
    hk_blk spqrHkdfToSlice_ir_27
    refine ir_br_false (by decide) ?_
    hk_blk spqrHkdfToSlice_ir_28
    set rest := info.drop 32; set q := rest.length / 64; set r := rest.length % 64
    have hrestL : rest.length = info.length - 32 := List.length_drop
    have hinfoSp := ptsTo_split_at infoPtr dqInfo info 32 hge32 (by omega)
    have hrestNw : (infoPtr + 32#64).toNat + rest.length ≤ 2 ^ 64 := by
      rcases Nat.eq_zero_or_pos rest.length with hr0 | hrp
      · rw [hr0, Nat.add_zero]; exact Nat.le_of_lt (BitVec.isLt _)
      · rw [show (infoPtr + 32#64).toNat = infoPtr.toNat + 32 by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp; omega, hrestL]; omega
    have hdem32 : (ptsTo (ab 0 + 352#64) .full (prkTail.drop 32) ∗ ptsToU8 (ab 0 + 383#64) .full 32#8) ⊢
        |==> ptsToUninit (ab 0 + 352#64) 32 := by
      rw [show ab 0 + 383#64 = (ab 0 + 352#64) + 31#64 by bv_omega, ptsToU8,
          ptsTo_merge_at (ab 0 + 352#64) .full (prkTail.drop 32) [32#8] 31 (by simp [hpt]) (by simp [hpt])]
      exact ptsTo_demote_eq (ab 0 + 352#64) _ (by simp [hpt])
    refine wpOps_bupd_sub (A := ptsTo (ab 0 + 352#64) .full (prkTail.drop 32) ∗ ptsToU8 (ab 0 + 383#64) .full 32#8)
      (by ir_pull_frame) hdem32 ?_
    refine wpOps_call_memcpy (dst := ab 0 + 352#64) (src := infoPtr) (srcBs := info.take 32) (n := 32)
      (by simp [envGet, BitVec.add_assoc]) (by simp [envGet]) (by simp [envGet]; rfl) (by decide)
      ⟨by simp; omega, h352n, by omega⟩ (by unfold HkdfCallerFrame; rw [hinfoSp]; ir_pull_frame) fun _ => ?_; ir_pure
    refine wpOps_load64 (v := 1#64)
      (by simp [envGet, BitVec.add_assoc]; ir_pull_frame) ?_; ir_pure
    refine wpOps_store64 (oldV := 1#64)
      (by simp [envGet, BitVec.add_assoc]; ir_pull_frame) ?_; ir_pure
    have hblk0 : (ptsTo (ab 0 + 320#64) .full prev ∗ ptsTo (ab 0 + 352#64) .full (info.take 32)) =
        ptsTo (ab 0 + 320#64) .full (prev ++ info.take 32) := by
      rw [show ab 0 + 352#64 = (ab 0 + 320#64) + 32#64 by bv_omega]
      exact ptsTo_merge_at (ab 0 + 320#64) .full prev (info.take 32) 32 hprevL (by simp; omega)
    refine wpOps_call_sha256 (stPtr := ab 0 + 384#64) (blkPtr := ab 0 + 320#64) (n := 1)
      (bs := prev ++ info.take 32) (by simp [envGet]) (by simp [envGet]) (by simp [envGet])
      ⟨h384a, h384n, by simp [hprevL]; omega, Nat.le_refl 1, by decide, by simp [hprevL]; omega⟩
      (by rw [← hblk0]; ir_pull_frame) ?_; ir_pure
    have hblk0Sp : ptsTo (ab 0 + 320#64) .full (prev ++ info.take 32) =
        (ptsTo (ab 0 + 320#64) .full ((prev ++ info.take 32).take 63) ∗
          ptsToU8 (ab 0 + 383#64) .full ((prev ++ info.take 32)[63]'(by simp [hprevL]; omega))) := by
      have h := ptsTo_split_at (ab 0 + 320#64) .full (prev ++ info.take 32) 63 (by simp [hprevL]; omega) (by simp [hprevL]; omega)
      rw [AtomSep.atomAddr_add_off_add, List.drop_eq_getElem_cons (by simp [hprevL]; omega),
          List.drop_eq_nil_of_le (by simp [hprevL]; omega)] at h; exact h
    refine wpOps_store8_at (addr := ab 0 + 383#64) (oldB := (prev ++ info.take 32)[63]'(by simp [hprevL]; omega))
      (by simp [envGet, BitVec.add_assoc]) (by simp [envGet]; rfl) (by rw [hblk0Sp]; ir_pull_frame) ?_; ir_pure
    have hrestSub : BitVec.ofNat 64 info.length - (64#64 - BitVec.zeroExtend 64 32#32) = BitVec.ofNat 64 rest.length := by
      rw [show (64#64 : BitVec 64) - BitVec.zeroExtend 64 32#32 = 32#64 from rfl, hrestL]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, BitVec.toNat_ofNat]; omega)]
      simp [BitVec.toNat_ofNat]; omega
    have hptr32 : infoPtr + (64#64 - BitVec.zeroExtend 64 32#32) = infoPtr + 32#64 := rfl
    rw [hrestSub, hptr32]
    set buf63 := (prev ++ info.take 32).take 63
    have hbuf63L : buf63.length = 63 := by simp [buf63, hprevL]; omega
    set st1 := (chunks64 (prev ++ info.take 32)).foldl F (F sha256IV (hmacIpad F prk))
    have hst1Eq : st1 = (chunks64 (hmacIpad F prk ++ (prev ++ info.take 32))).foldl F sha256IV := by
      dsimp only [st1]
      rw [foldl_chunks64_append_of_dvd F sha256IV (by rw [length_hmacIpad]),
          foldl_chunks64_single F sha256IV (length_hmacIpad F prk)]
    have hrestSp := ptsTo_split_at (infoPtr + 32#64) dqInfo rest (64 * q) (Nat.mul_div_le _ 64) (by omega)
    have hblk31 : IRReaches spqrHkdfToSliceIR (hkdfCallees pl F shaInv csn) ab
        (HkdfIRPost F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info okmLen csn args ab)
        31 [.i64 (BitVec.ofNat 64 rest.length), .i64 (infoPtr + 32#64),
            .i64 (BitVec.ofNat 64 info.length), .i64 (BitVec.ofNat 64 ctr),
            .i64 (okmPtr + BitVec.ofNat 64 (32 * ctr)), .i64 (BitVec.ofNat 64 (min rem 32)),
            .i64 (BitVec.ofNat 64 rem), .i64 (BitVec.ofNat 64 okmLen), .i64 infoPtr]
        (shaInv ∗ HkdfCallerFrame saltPtr ikmPtr infoPtr dqSalt dqIkm dqInfo salt ikm info ∗
          ptsTo okmPtr .full ((hkdfExpandTail F prk info 0 okmLen).take (32 * ctr)) ∗
          ptsToUninit (okmPtr + BitVec.ofNat 64 (32 * ctr)) rem ∗
          ptsToUninit (ab 0) 176 ∗ ptsTo (ab 0 + 176#64) .full bs0 ∗
          ptsTo (ab 0 + 320#64) .full buf63 ∗ ptsToU8 (ab 0 + 383#64) .full 0#8 ∗
          ptsTo (ab 0 + 384#64) .full (shaStateBytes ((chunks64 (rest.take (64 * q))).foldl F st1)) ∗
          ptsToU64 (ab 0 + 416#64) .full (2#64 + BitVec.ofNat 64 q) ∗
          ptsTo (ab 0 + 424#64) .full (shaStateBytes (F sha256IV (hmacOpad F prk))) ∗
          ptsToU64 (ab 0 + 456#64) .full 1#64 ∗
          ptsToUninit (ab 0 + 464#64) 12 ∗ ptsTo (ab 0 + 476#64) .full prev ∗
          ptsToUninit (ab 0 + 508#64) 52)
        (tailPost := tailPost) := by
      hk_blk spqrHkdfToSlice_ir_31
      rw [and_mask64_of_lt61 (by omega : rest.length < 2 ^ 61), and_63_of_lt64 (by omega : rest.length < 2 ^ 64)]
      refine wpOps_store8_at (addr := ab 0 + 383#64) (oldB := 0#8)
        (by simp [envGet, BitVec.add_assoc]) (by simp [envGet]; rfl) (by ir_pull_frame) ?_; ir_pure
      have htrR : (BitVec.ofNat 32 r).truncate 8 = BitVec.ofNat 8 r := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
      have hrL : (rest.drop (64 * q)).length = r := by simp [q, r]; omega
      have hr64 : r < 64 := Nat.mod_lt _ (by decide)
      have hremNw : ((infoPtr + 32#64) + BitVec.ofNat 64 (64 * q)).toNat + r ≤ 2 ^ 64 := by
        rcases Nat.eq_zero_or_pos r with hr0 | hrp
        · rw [hr0, Nat.add_zero]; exact Nat.le_of_lt (BitVec.isLt _)
        · have hdm : 64 * q + r = rest.length := Nat.div_add_mod rest.length 64
          rw [show ((infoPtr + 32#64) + BitVec.ofNat 64 (64 * q)).toNat = (infoPtr + 32#64).toNat + 64 * q by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 64 * q < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]]; omega
      refine wpOps_bupd_sub (A := ptsTo (ab 0 + 320#64) .full buf63) (by ir_pull_frame)
        (demote_take_at (ab 0 + 320#64) buf63 r (by omega) (by omega)) ?_
      refine wpOps_call_memcpy (dst := ab 0 + 320#64) (src := (infoPtr + 32#64) + BitVec.ofNat 64 (64 * q))
        (srcBs := rest.drop (64 * q)) (n := r) (by simp [envGet]) (by simp [envGet]; rfl) (by simp [envGet]; rfl)
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
        ⟨hrL, by omega, hremNw⟩ (by unfold HkdfCallerFrame; rw [hinfoSp, hrestSp]; ir_pull_frame) fun _ => ?_; ir_pure
      have hprocEq : (prev ++ info.take 32 ++ rest.take (64 * q)) ++ rest.drop (64 * q) = prev ++ info := by
        rw [List.append_assoc, List.append_assoc, List.take_append_drop]
        dsimp only [rest]; rw [List.take_append_drop]
      have hfoldAll : (chunks64 (rest.take (64 * q))).foldl F st1 =
          (chunks64 (hmacIpad F prk ++ (prev ++ info.take 32 ++ rest.take (64 * q)))).foldl F sha256IV := by
        rw [hst1Eq, ← List.append_assoc (hmacIpad F prk) (prev ++ info.take 32)]
        exact (foldl_chunks64_append_of_dvd F sha256IV (xs := hmacIpad F prk ++ (prev ++ info.take 32)) (ys := rest.take (64 * q))
          (by simp [length_hmacIpad, hprevL]; omega)).symm
      have hcntAll : (2#64 : BitVec 64) + BitVec.ofNat 64 q =
          BitVec.ofNat 64 (1 + (prev ++ info.take 32 ++ rest.take (64 * q)).length / 64) := by
        rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]
        congr 1; simp [hprevL]; omega
      refine IRReaches.conseq ?_
        (hkdf_loop_blk34_ir F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info prkTail
          okmLen csn ab hab hokmLe hokmNw hpt ctr rem hctr1 hrem1 hsum
          (prev ++ info.take 32 ++ rest.take (64 * q)) (rest.drop (64 * q)) (buf63.drop r)
          hprocEq (by simp [hprevL]; omega)
          (by omega) (by simp [hrL, hbuf63L])
          (by simp [hprevL]; omega) hih')
      rw [← hfoldAll, ← hcntAll, htrR, hrL]
      unfold HkdfCallerFrame; rw [hinfoSp, hrestSp]; sep_perm
    hk_blk spqrHkdfToSlice_ir_29
    rw [lsr6_of_lt61 (by omega : rest.length < 2 ^ 61)]
    by_cases hq0 : q = 0
    · refine ir_br_true (by change (BitVec.ofNat 64 q == 0#64) = true; rw [hq0]; rfl) ?_
      refine IRReaches.conseq ?_ hblk31
      rw [hq0, Nat.mul_zero, List.take_zero, chunks64_of_lt (by decide), List.foldl_nil,
          show (2#64 : BitVec 64) + BitVec.ofNat 64 0 = 2#64 from rfl,
          show ab 0 + 560#64 + 0xffffffffffffff70#64 = ab 0 + 416#64 by bv_omega]
      unfold HkdfCallerFrame; rw [hinfoSp]; sep_perm
    · have hq1 : 1 ≤ q := by omega
      have hqNe : (BitVec.ofNat 64 q == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro heq
        have h := congrArg BitVec.toNat heq
        simp [BitVec.toNat_ofNat] at h; exact hq0 (by omega)
      refine ir_br_false hqNe ?_
      hk_blk spqrHkdfToSlice_ir_30
      refine wpOps_load64 (v := 2#64)
        (by simp [envGet, BitVec.add_assoc]; ir_pull_frame) ?_; ir_pure
      refine wpOps_store64 (oldV := 2#64)
        (by simp [envGet, BitVec.add_assoc]; ir_pull_frame) ?_; ir_pure
      refine wpOps_call_sha256 (stPtr := ab 0 + 384#64) (blkPtr := infoPtr + 32#64) (n := q)
        (bs := rest.take (64 * q)) (by simp [envGet]) (by simp [envGet]) (by simp [envGet]; rfl)
        ⟨h384a, h384n, List.length_take_of_le (Nat.mul_div_le _ 64), hq1, by omega,
          by rw [List.length_take_of_le (Nat.mul_div_le _ 64)]; omega⟩
        (by rw [hrestSp]; ir_pull_frame) ?_; ir_pure
      refine IRReaches.conseq ?_ hblk31
      rw [show ab 0 + 560#64 + 0xffffffffffffff70#64 = ab 0 + 416#64 by bv_omega]
      unfold HkdfCallerFrame; rw [hinfoSp, hrestSp]; sep_perm

/-! ## 5. Block-0 (`T(1)`) & Extract Prefix (Blocks 0–9, 12–22) -/

private theorem hkdf_blk21_ir {pl : LinkPlacement} (F : ShaState → List (BitVec 8) → ShaState)
    (shaInv : SepProp) (saltPtr ikmPtr infoPtr okmPtr : BitVec 64)
    (dqSalt dqIkm dqInfo : Dfrac) (salt ikm info prkTail : List (BitVec 8))
    (okmLen csn : Nat) {args : List Val} (ab : AllocaId → BitVec 64)
    {tailPost : List Val → SepProp} (hab : AllocaBaseOk [560] ab)
    (hinfoNw : infoPtr.toNat + info.length ≤ 2 ^ 64) (hinfoLt : info.length < 2 ^ 60)
    (hokm1 : 1 ≤ okmLen) (hokmLe : okmLen ≤ hkdfMaxOkmLen) (hokmNw : okmPtr.toNat + okmLen ≤ 2 ^ 64)
    (hpt : prkTail.length = 63)
    (proc pend tailW : List (BitVec 8)) (oldPos : BitVec 8)
    (hmsg : proc ++ pend = info ++ [1#8]) (hproc64 : proc.length % 64 = 0)
    (hpendLe : pend.length ≤ 63) (htailW : tailW.length = 63 - pend.length)
    (hblkLt : 1 + proc.length / 64 < 2 ^ 55) :
    let prk := hkdfExtractBytes F salt ikm
    let chunk1 := min okmLen 32
    IRReaches spqrHkdfToSliceIR (hkdfCallees pl F shaInv csn) ab
      (HkdfIRPost F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info okmLen csn args ab)
      21 [.i64 (BitVec.ofNat 64 pend.length), .i64 okmPtr, .i64 (BitVec.ofNat 64 chunk1),
          .i64 (BitVec.ofNat 64 (okmLen - chunk1)), .i64 (BitVec.ofNat 64 info.length),
          .i64 (BitVec.ofNat 64 info.length), .i64 infoPtr, .i64 (BitVec.ofNat 64 okmLen)]
      (shaInv ∗ HkdfCallerFrame saltPtr ikmPtr infoPtr dqSalt dqIkm dqInfo salt ikm info ∗
        ptsToUninit okmPtr okmLen ∗
        ptsToUninit (ab 0) 176 ∗
        ptsTo (ab 0 + 176#64) .full (HmacSha256Bytes [] prkTail (F sha256IV (hmacIpad F prk)) 1 (F sha256IV (hmacOpad F prk))) ∗
        ptsTo (ab 0 + 320#64) .full pend ∗ ptsTo (ab 0 + 320#64 + BitVec.ofNat 64 pend.length) .full tailW ∗
        ptsToU8 (ab 0 + 383#64) .full oldPos ∗
        ptsTo (ab 0 + 384#64) .full (shaStateBytes ((chunks64 (hmacIpad F prk ++ proc)).foldl F sha256IV)) ∗
        ptsToU64 (ab 0 + 416#64) .full (BitVec.ofNat 64 (1 + proc.length / 64)) ∗
        ptsTo (ab 0 + 424#64) .full (shaStateBytes (F sha256IV (hmacOpad F prk))) ∗
        ptsToU64 (ab 0 + 456#64) .full 1#64 ∗
        ptsToUninit (ab 0 + 464#64) 96)
      (tailPost := tailPost) := by
  intro prk chunk1
  obtain ⟨ha8, ha560, ha_k⟩ := alloca560_facts hab
  set inSt := (chunks64 (hmacIpad F prk ++ proc)).foldl F sha256IV
  set opSt := F sha256IV (hmacOpad F prk)
  set wBs := HmacSha256Bytes pend tailW inSt (1 + proc.length / 64) opSt
  have hwLen : wBs.length = 144 := length_hmacSha256Bytes (by omega)
  have hblk0 : hmacWith F prk (proc ++ pend) = hkdfBlockAt F prk info 0 := by rw [hmsg]; rfl
  have hsp0 : ptsToUninit (ab 0) 176 = (ptsToUninit (ab 0) 144 ∗ ptsToUninit (ab 0 + 144#64) 32) := by
    rw [show (176 : Nat) = 144 + 32 from rfl, ptsToUninit_add (by decide)]
  have hsp464 : ptsToUninit (ab 0 + 464#64) 96 =
      (ptsToUninit (ab 0 + 464#64) 12 ∗ ptsToUninit (ab 0 + 476#64) 32 ∗
        ptsToUninit (ab 0 + 508#64) 32 ∗ ptsToUninit (ab 0 + 540#64) 20) := by
    rw [show (96 : Nat) = 12 + (32 + (32 + 20)) from rfl,
        ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
    simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
  have hpackW := hmacBytes_unpack_full (ab 0 + 320#64) (pend := pend) (tail := tailW)
    (inSt := inSt) (opSt := opSt) (n := 1 + proc.length / 64) (by omega)
  have h96 := hmacBytes_drop96_ptsTo (ab 0 + 320#64) (pend := pend) (tail := tailW)
    (inSt := inSt) (opSt := opSt) (n := 1 + proc.length / 64) (by omega)
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hpackW h96
  rw [← AtomSep.atomAddr_add_off_add (ab 0) 320 pend.length] at hpackW
  have hw96L : (wBs.drop 96).length = 48 := by simp [hwLen]
  hk_blk spqrHkdfToSlice_ir_21
  refine wpOps_sub (A := ptsToU64 (ab 0 + 416#64) .full _ ∗ ptsTo (ab 0 + 424#64) .full _ ∗ ptsToU64 (ab 0 + 456#64) .full _)
    (by ir_pull_frame) (Entails.of_eq h96) ?_
  hk_loadPQ (wBs.drop 96), 0
  refine wpOps_store8_at (addr := ab 0 + 383#64) (oldB := oldPos) (by simp [envGet, BitVec.add_assoc])
    (by simp [envGet]; rfl) (by ir_pull_frame) ?_; ir_pure
  have htrP : (BitVec.ofNat 32 pend.length).truncate 8 = BitVec.ofNat 8 pend.length := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
  rw [htrP]
  have hpackW' : (ptsTo (ab 0 + 320#64) .full pend ∗ ptsTo (ab 0 + 320#64 + BitVec.ofNat 64 pend.length) .full tailW ∗
      ptsToU8 (ab 0 + 383#64) .full (BitVec.ofNat 8 pend.length) ∗ ptsTo (ab 0 + 384#64) .full (shaStateBytes inSt) ∗
      ptsTo (ab 0 + 416#64) .full (wBs.drop 96)) = ptsTo (ab 0 + 320#64) .full wBs := by
    rw [← h96, ← hpackW]
  refine wpOps_sub (A := ptsTo (ab 0 + 320#64) .full pend ∗ ptsTo (ab 0 + 320#64 + BitVec.ofNat 64 pend.length) .full tailW ∗
      ptsToU8 (ab 0 + 383#64) .full (BitVec.ofNat 8 pend.length) ∗ ptsTo (ab 0 + 384#64) .full (shaStateBytes inSt) ∗
      ptsTo (ab 0 + 416#64) .full (wBs.drop 96)) (by ir_pull_frame) (Entails.of_eq hpackW') ?_
  refine wpOps_sub (A := ptsToUninit (ab 0) 176) (by ir_pull_frame)
    (Entails.of_eq (by rw [hsp0, ptsToUninit_split5 (ab 0)])) ?_
  refine wpOps_sub (A := ptsToUninit (ab 0 + 464#64) 96) (by ir_pull_frame) (Entails.of_eq hsp464) ?_
  hk_loadQ wBs, 128; hk_storePQ (ab 0 + 96#64)
  hk_loadPQ wBs, 32; hk_storeQ (ab 0 + 128#64); hk_storePQ (ab 0 + 32#64)
  hk_loadPQ wBs, 64; hk_storePQ (ab 0 + 64#64)
  hk_loadPQ wBs, 0; hk_storePQ (ab 0)
  simp only [List.drop_drop, Nat.reduceAdd, AtomSep.atomAddr_add_off_add]
  have hm0 := ptsTo_merge_144_leBytes (ab 0) wBs hwLen
  refine wpOps_sub (A := ptsTo (ab 0) .full wBs) (by rw [← hm0]; ir_pull_frame)
    (hmacOwn_of_ptsTo (ab 0) pend tailW inSt opSt (1 + proc.length / 64) ha8 (by omega) hpendLe htailW hblkLt) ?_
  refine wpOps_call_hmacFin (outPtr := ab 0 + 508#64) (hmacPtr := ab 0) (key := prk) (proc := proc) (pend := pend)
    (by simp [envGet]) (by simp [envGet])
    ⟨by have := (ha_k 508 (by decide)).1; omega, hproc64, hpendLe, hblkLt⟩ (by ir_pull_frame) fun _ => ?_; ir_pure
  rw [hblk0]
  have hokmSp : ptsToUninit okmPtr okmLen =
      (ptsToUninit okmPtr chunk1 ∗ ptsToUninit (okmPtr + BitVec.ofNat 64 chunk1) (okmLen - chunk1)) := by
    have : okmLen = chunk1 + (okmLen - chunk1) := by omega
    conv_lhs => rw [this, ptsToUninit_add (by omega)]
  have h508Nw : (ab 0 + 508#64).toNat + chunk1 ≤ 2 ^ 64 := by have := (ha_k 508 (by decide)).1; omega
  have hTsp := ptsTo_split_at (ab 0 + 508#64) .full (hkdfBlockAt F prk info 0) chunk1 (by simp; omega) (by simp)
  refine wpOps_sub (A := ptsToUninit okmPtr okmLen) (by ir_pull_frame) (Entails.of_eq hokmSp) ?_
  refine wpOps_call_memcpy (dst := okmPtr) (src := ab 0 + 508#64)
    (srcBs := (hkdfBlockAt F prk info 0).take chunk1) (n := chunk1)
    (by simp [envGet]) (by simp [envGet]) (by simp [envGet]; rfl)
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    ⟨by simp; omega, by omega, h508Nw⟩ (by rw [hTsp]; ir_pull_frame) fun mcRet => ?_; ir_pure
  refine wpOps_sub (A := ptsTo (ab 0 + 508#64) .full ((hkdfBlockAt F prk info 0).take chunk1) ∗
      ptsTo (ab 0 + 508#64 + BitVec.ofNat 64 chunk1) .full ((hkdfBlockAt F prk info 0).drop chunk1))
    (by ir_pull_frame) (Entails.of_eq hTsp.symm) ?_
  have hTlen : (hkdfBlockAt F prk info 0).length = 32 := length_hkdfBlockAt _ _ _ _
  hk_loadQ (hkdfBlockAt F prk info 0), 0; hk_loadQ (hkdfBlockAt F prk info 0), 16
  hk_storePQ (ab 0 + 476#64)
  have hmT := ptsTo_merge_32_leBytes (ab 0 + 476#64) (hkdfBlockAt F prk info 0) (length_hkdfBlockAt _ _ _ _)
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hmT
  have hdemW : (ptsToUninit (ab 0) 144 ∗ ptsToUninit (ab 0 + 144#64) 32 ∗
      ptsTo (ab 0 + 320#64) .full wBs ∗ ptsToUninit (ab 0 + 464#64) 12 ∗
      ptsTo (ab 0 + 508#64) .full (hkdfBlockAt F prk info 0) ∗ ptsToUninit (ab 0 + 540#64) 20) ⊢
      |==> (ptsToUninit (ab 0) 176 ∗ ptsToUninit (ab 0 + 320#64) 156 ∗ ptsToUninit (ab 0 + 508#64) 52) := by
    refine Entails.trans (bupd_sep_pair (bupd_intro _) (bupd_sep_pair (bupd_intro _)
      (bupd_sep_pair (ptsTo_demote_eq (ab 0 + 320#64) wBs hwLen)
        (bupd_sep_pair (bupd_intro _) (bupd_sep_pair (ptsTo_demote_eq (ab 0 + 508#64) _ (length_hkdfBlockAt _ _ _ _))
          (bupd_intro _)))))) (bupd_mono (Entails.of_eq ?_))
    rw [hsp0, show (156 : Nat) = 144 + 12 from rfl, ptsToUninit_add (by decide),
        show (52 : Nat) = 32 + 20 from rfl, ptsToUninit_add (by decide)]
    simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]; sep_perm
  refine wpTerm_condBr_sub (A := ptsTo (ab 0 + 476#64) .full _ ∗ ptsTo (ab 0 + 492#64) .full _)
    (by ir_pull_frame) (Entails.of_eq hmT) ?_
  refine wpTerm_condBr_bupd_sub (A := ptsToUninit (ab 0) 144 ∗ ptsToUninit (ab 0 + 144#64) 32 ∗
      ptsTo (ab 0 + 320#64) .full wBs ∗ ptsToUninit (ab 0 + 464#64) 12 ∗
      ptsTo (ab 0 + 508#64) .full (hkdfBlockAt F prk info 0) ∗ ptsToUninit (ab 0 + 540#64) 20)
    (by ir_pull_frame) hdemW ?_
  have htake1 : (hkdfBlockAt F prk info 0).take chunk1 =
      (hkdfExpandTail F prk info 0 okmLen).take chunk1 := by
    have h := hkdfExpandTail_take_step F prk info okmLen 0 chunk1 (by omega) (by omega)
    simpa using h.symm
  by_cases hdone : okmLen - chunk1 = 0
  · refine ir_br_true (by simp [hdone]) ?_
    have hfull : chunk1 = okmLen := by omega
    have hokmEq : (hkdfBlockAt F prk info 0).take chunk1 = hkdfToSliceUnchecked F salt ikm info okmLen := by
      rw [htake1, hfull, List.take_of_length_le (by rw [KdfExpandPure.length_hkdfExpandTail]),
          hkdfToSliceUnchecked_eq_expandTail]
    refine ir_bupd_sub (A := LoopAllocaInv F prk info prkTail ab 1)
      (by unfold LoopAllocaInv; sep_perm) (demote_loop_alloca F prk info prkTail ab 1 hpt) ?_
    refine IRReaches.conseq ?_ (hkdf_blk11_ir F shaInv saltPtr ikmPtr infoPtr okmPtr mcRet
      dqSalt dqIkm dqInfo salt ikm info okmLen csn ab)
    rw [hdone, ptsToUninit_zero, AtomSep.emp_sepConj, ← hokmEq]; sep_perm
  · have hrem1 : 1 ≤ okmLen - chunk1 := by omega
    have hch32 : chunk1 = 32 := by omega
    have hne : (BitVec.ofNat 64 (okmLen - chunk1) == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      have h := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold hkdfMaxOkmLen at hokmLe; omega)] at h
      exact hdone h
    refine ir_br_false hne ?_
    hk_blk spqrHkdfToSlice_ir_22
    rw [show BitVec.zeroExtend 64 0x40#32 = 64#64 from rfl,
        show BitVec.zeroExtend 64 1#32 = BitVec.ofNat 64 1 from rfl, hch32]
    refine IRReaches.conseq ?_
      (hkdf_loop_blk25_ir F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info prkTail
        okmLen csn ab hab hinfoNw hinfoLt hokmLe hokmNw hpt (okmLen - 32) 1 (by decide) (by omega) (by omega))
    rw [hch32] at htake1; rw [htake1]; unfold LoopAllocaInv; simp only [Nat.mul_one, Nat.sub_self]; sep_perm

private theorem hkdf_blk14_ir {pl : LinkPlacement} (F : ShaState → List (BitVec 8) → ShaState)
    (shaInv : SepProp) (saltPtr ikmPtr infoPtr okmPtr : BitVec 64)
    (dqSalt dqIkm dqInfo : Dfrac) (salt ikm info prkTail : List (BitVec 8))
    (okmLen csn : Nat) {args : List Val} (ab : AllocaId → BitVec 64)
    {tailPost : List Val → SepProp} (hab : AllocaBaseOk [560] ab)
    (hinfoNw : infoPtr.toNat + info.length ≤ 2 ^ 64) (hinfoLt : info.length < 2 ^ 60)
    (hokm1 : 1 ≤ okmLen) (hokmLe : okmLen ≤ hkdfMaxOkmLen) (hokmNw : okmPtr.toNat + okmLen ≤ 2 ^ 64)
    (hpt : prkTail.length = 63)
    (proc pend tailW : List (BitVec 8))
    (hmsg : proc ++ pend = info) (hproc64 : proc.length % 64 = 0)
    (hpendLt : pend.length < 63) (htailW : tailW.length = 63 - pend.length)
    (hblkLt : 1 + proc.length / 64 < 2 ^ 55) :
    let prk := hkdfExtractBytes F salt ikm
    let chunk1 := min okmLen 32
    IRReaches spqrHkdfToSliceIR (hkdfCallees pl F shaInv csn) ab
      (HkdfIRPost F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info okmLen csn args ab)
      14 [.i64 (BitVec.ofNat 64 pend.length), .i64 1#64, .i64 okmPtr, .i64 (BitVec.ofNat 64 chunk1),
          .i64 (BitVec.ofNat 64 (okmLen - chunk1)), .i64 (BitVec.ofNat 64 info.length),
          .i64 (BitVec.ofNat 64 info.length), .i64 infoPtr, .i64 (BitVec.ofNat 64 okmLen)]
      (shaInv ∗ HkdfCallerFrame saltPtr ikmPtr infoPtr dqSalt dqIkm dqInfo salt ikm info ∗
        ptsToUninit okmPtr okmLen ∗ ptsToUninit (ab 0) 176 ∗
        ptsTo (ab 0 + 176#64) .full (HmacSha256Bytes [] prkTail (F sha256IV (hmacIpad F prk)) 1 (F sha256IV (hmacOpad F prk))) ∗
        ptsTo (ab 0 + 320#64) .full pend ∗ ptsTo (ab 0 + 320#64 + BitVec.ofNat 64 pend.length) .full tailW ∗
        ptsToU8 (ab 0 + 383#64) .full (BitVec.ofNat 8 pend.length) ∗
        ptsTo (ab 0 + 384#64) .full (shaStateBytes ((chunks64 (hmacIpad F prk ++ proc)).foldl F sha256IV)) ∗
        ptsToU64 (ab 0 + 416#64) .full (BitVec.ofNat 64 (1 + proc.length / 64)) ∗
        ptsTo (ab 0 + 424#64) .full (shaStateBytes (F sha256IV (hmacOpad F prk))) ∗
        ptsToU64 (ab 0 + 456#64) .full 1#64 ∗ ptsToUninit (ab 0 + 464#64) 96)
      (tailPost := tailPost) := by
  intro prk chunk1
  hk_blk spqrHkdfToSlice_ir_14
  obtain ⟨b0, tail', htw⟩ : ∃ b0 tail', tailW = b0 :: tail' := by
    cases tailW with | nil => simp at htailW; omega | cons b0 tail' => exact ⟨b0, tail', rfl⟩
  have hspT : ptsTo (ab 0 + 320#64 + BitVec.ofNat 64 pend.length) .full tailW =
      (ptsToU8 (ab 0 + 320#64 + BitVec.ofNat 64 pend.length) .full b0 ∗
        ptsTo (ab 0 + 320#64 + BitVec.ofNat 64 (pend.length + 1)) .full tail') := by
    rw [htw, show b0 :: tail' = [b0] ++ tail' from rfl,
        ptsTo_append (by simp; rw [htw] at htailW; simp at htailW; omega)]
    simp only [List.length_singleton, BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
  refine wpOps_sub (A := ptsTo (ab 0 + 320#64 + BitVec.ofNat 64 pend.length) .full tailW)
    (by ir_pull_frame) (Entails.of_eq hspT) ?_
  refine wpOps_store8_at (addr := ab 0 + 320#64 + BitVec.ofNat 64 pend.length) (oldB := b0)
    (by simp [envGet]) (by simp [envGet]; rfl) (by ir_pull_frame) ?_; ir_pure
  have hp1 : ((BitVec.ofNat 64 pend.length).truncate 32 + 1#32).zeroExtend 64 =
      BitVec.ofNat 64 (pend ++ [1#8]).length := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hp1, show (1#32 : BitVec 32).truncate 8 = 1#8 from rfl]
  have hmgP : (ptsTo (ab 0 + 320#64) .full pend ∗ ptsToU8 (ab 0 + 320#64 + BitVec.ofNat 64 pend.length) .full 1#8) =
      ptsTo (ab 0 + 320#64) .full (pend ++ [1#8]) :=
    ptsTo_merge_at (ab 0 + 320#64) .full pend [1#8] pend.length rfl (by simp; omega)
  refine IRReaches.conseq ?_
    (hkdf_blk21_ir F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info prkTail
      okmLen csn ab hab hinfoNw hinfoLt hokm1 hokmLe hokmNw hpt proc (pend ++ [1#8]) tail'
      (BitVec.ofNat 8 pend.length) (by rw [← List.append_assoc, hmsg]) hproc64 (by simp; omega)
      (by rw [htw] at htailW; simp at htailW ⊢; omega) hblkLt)
  rw [← hmgP, show (pend ++ [1#8]).length = pend.length + 1 by simp]; sep_perm

private theorem hkdf_blk20_ir {pl : LinkPlacement} (F : ShaState → List (BitVec 8) → ShaState)
    (shaInv : SepProp) (saltPtr ikmPtr infoPtr okmPtr : BitVec 64)
    (dqSalt dqIkm dqInfo : Dfrac) (salt ikm info prkTail : List (BitVec 8))
    (okmLen csn : Nat) {args : List Val} (ab : AllocaId → BitVec 64)
    {tailPost : List Val → SepProp} (hab : AllocaBaseOk [560] ab)
    (hinfoNw : infoPtr.toNat + info.length ≤ 2 ^ 64) (hinfoLt : info.length < 2 ^ 60)
    (hokm1 : 1 ≤ okmLen) (hokmLe : okmLen ≤ hkdfMaxOkmLen) (hokmNw : okmPtr.toNat + okmLen ≤ 2 ^ 64)
    (hpt : prkTail.length = 63)
    (proc pend : List (BitVec 8))
    (hmsg : proc ++ pend = info) (hproc64 : proc.length % 64 = 0)
    (hpend63 : pend.length = 63) (hblkLt : 2 + proc.length / 64 < 2 ^ 55) :
    let prk := hkdfExtractBytes F salt ikm
    let chunk1 := min okmLen 32
    IRReaches spqrHkdfToSliceIR (hkdfCallees pl F shaInv csn) ab
      (HkdfIRPost F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info okmLen csn args ab)
      20 [.i64 63#64, .i64 okmPtr, .i64 (BitVec.ofNat 64 chunk1),
          .i64 (BitVec.ofNat 64 (okmLen - chunk1)), .i64 (BitVec.ofNat 64 info.length),
          .i64 (BitVec.ofNat 64 info.length), .i64 infoPtr, .i64 (BitVec.ofNat 64 okmLen)]
      (shaInv ∗ HkdfCallerFrame saltPtr ikmPtr infoPtr dqSalt dqIkm dqInfo salt ikm info ∗
        ptsToUninit okmPtr okmLen ∗ ptsToU8 (ab 0) .full 1#8 ∗ ptsToUninit (ab 0 + 1#64) 175 ∗
        ptsTo (ab 0 + 176#64) .full (HmacSha256Bytes [] prkTail (F sha256IV (hmacIpad F prk)) 1 (F sha256IV (hmacOpad F prk))) ∗
        ptsTo (ab 0 + 320#64) .full pend ∗ ptsToU8 (ab 0 + 383#64) .full 63#8 ∗
        ptsTo (ab 0 + 384#64) .full (shaStateBytes ((chunks64 (hmacIpad F prk ++ proc)).foldl F sha256IV)) ∗
        ptsToU64 (ab 0 + 416#64) .full (BitVec.ofNat 64 (1 + proc.length / 64)) ∗
        ptsTo (ab 0 + 424#64) .full (shaStateBytes (F sha256IV (hmacOpad F prk))) ∗
        ptsToU64 (ab 0 + 456#64) .full 1#64 ∗ ptsToUninit (ab 0 + 464#64) 96)
      (tailPost := tailPost) := by
  intro prk chunk1
  obtain ⟨ha8, ha560, ha_k⟩ := alloca560_facts hab
  have h384a : (ab 0 + 384#64).toNat % 4 = 0 := (ha_k 384 (by decide)).2.2 (by decide)
  have h384n : (ab 0 + 384#64).toNat + 32 ≤ 2 ^ 64 := by have := (ha_k 384 (by decide)).1; omega
  have h383n : (ab 0 + 383#64).toNat + 1 ≤ 2 ^ 64 := by have := (ha_k 383 (by decide)).1; omega
  have h320n : (ab 0 + 320#64).toNat + 64 ≤ 2 ^ 64 := by have := (ha_k 320 (by decide)).1; omega
  hk_blk spqrHkdfToSlice_ir_20
  refine wpOps_bupd_sub (A := ptsToU8 (ab 0 + 383#64) .full 63#8) (by ir_pull_frame)
    (ptsTo_demote_eq (ab 0 + 383#64) [63#8] rfl) ?_
  refine wpOps_call_memcpy (dst := ab 0 + 383#64) (src := ab 0) (srcBs := [1#8]) (n := 1)
    (by simp [envGet, BitVec.add_assoc]) (by simp [envGet]) (by simp [envGet]; rfl) (by decide)
    ⟨rfl, h383n, by omega⟩ (by ir_pull_frame) fun _ => ?_; ir_pure
  refine wpOps_load64 (v := BitVec.ofNat 64 (1 + proc.length / 64))
    (by simp [envGet, BitVec.add_assoc]; ir_pull_frame) ?_; ir_pure
  refine wpOps_store64 (oldV := BitVec.ofNat 64 (1 + proc.length / 64))
    (by simp [envGet, BitVec.add_assoc]; ir_pull_frame) ?_; ir_pure
  have hblk64 : (ptsTo (ab 0 + 320#64) .full pend ∗ ptsTo (ab 0 + 383#64) .full [1#8]) =
      ptsTo (ab 0 + 320#64) .full (pend ++ [1#8]) := by
    rw [show ab 0 + 383#64 = (ab 0 + 320#64) + 63#64 by bv_omega]
    exact ptsTo_merge_at (ab 0 + 320#64) .full pend [1#8] 63 hpend63 (by simp [hpend63])
  refine wpOps_call_sha256 (stPtr := ab 0 + 384#64) (blkPtr := ab 0 + 320#64) (n := 1)
    (bs := pend ++ [1#8]) (by simp [envGet]) (by simp [envGet]) (by simp [envGet])
    ⟨h384a, h384n, by simp [hpend63], Nat.le_refl 1, by decide, by simp [hpend63]; omega⟩
    (by rw [← hblk64]; ir_pull_frame) ?_; ir_pure
  refine ir_bupd_sub (A := ptsToU8 (ab 0) .full 1#8 ∗ ptsToUninit (ab 0 + 1#64) 175)
    (by ir_pull_frame) (demote_b1_176 (ab 0) 1#8) ?_
  have hfold : (chunks64 (pend ++ [1#8])).foldl F ((chunks64 (hmacIpad F prk ++ proc)).foldl F sha256IV) =
      (chunks64 (hmacIpad F prk ++ (proc ++ (pend ++ [1#8])))).foldl F sha256IV := by
    rw [← List.append_assoc (hmacIpad F prk) proc]
    exact (foldl_chunks64_append_of_dvd F sha256IV (xs := hmacIpad F prk ++ proc) (ys := pend ++ [1#8])
      (by rw [List.length_append, length_hmacIpad]; exact Nat.dvd_add (by decide) (Nat.dvd_of_mod_eq_zero hproc64))).symm
  have hcnt : BitVec.ofNat 64 (1 + proc.length / 64) + 1#64 =
      BitVec.ofNat 64 (1 + (proc ++ (pend ++ [1#8])).length / 64) := by
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
    congr 1; simp [List.length_append, hpend63]; omega
  have hsp64 : ptsTo (ab 0 + 320#64) .full (pend ++ [1#8]) =
      (ptsTo (ab 0 + 320#64) .full ((pend ++ [1#8]).take 63) ∗ ptsToU8 (ab 0 + 383#64) .full 1#8) := by
    have h := ptsTo_split_at (ab 0 + 320#64) .full (pend ++ [1#8]) 63 (by simp [hpend63]) (by simp [hpend63])
    rw [AtomSep.atomAddr_add_off_add, List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append] at h
    exact h
  rw [show BitVec.zeroExtend 64 0#32 = BitVec.ofNat 64 ([] : List (BitVec 8)).length from rfl]
  refine IRReaches.conseq ?_
    (hkdf_blk21_ir F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info prkTail
      okmLen csn ab hab hinfoNw hinfoLt hokm1 hokmLe hokmNw hpt
      (proc ++ (pend ++ [1#8])) [] ((pend ++ [1#8]).take 63) 1#8
      (by rw [List.append_nil, ← List.append_assoc, hmsg]) (by simp [List.length_append, hpend63]; omega)
      (by decide) (by simp [hpend63]) (by simp [List.length_append, hpend63]; omega))
  rw [hfold, hcnt, hsp64, show ab 0 + 560#64 + 0xffffffffffffff70#64 = ab 0 + 416#64 by bv_omega]
  simp only [List.length_nil, ptsTo_nil, AtomSep.emp_sepConj, BitVec.add_zero]; sep_perm

set_option maxHeartbeats 800000 in
private theorem hkdf_blk12_ir {pl : LinkPlacement} (F : ShaState → List (BitVec 8) → ShaState)
    (shaInv : SepProp) (saltPtr ikmPtr infoPtr okmPtr : BitVec 64)
    (dqSalt dqIkm dqInfo : Dfrac) (salt ikm info prkTail : List (BitVec 8))
    (okmLen csn : Nat) {args : List Val} (ab : AllocaId → BitVec 64)
    {tailPost : List Val → SepProp} (hab : AllocaBaseOk [560] ab)
    (hinfoNw : infoPtr.toNat + info.length ≤ 2 ^ 64) (hinfoLt : info.length < 2 ^ 60)
    (hokm1 : 1 ≤ okmLen) (hokmLe : okmLen ≤ hkdfMaxOkmLen) (hokmNw : okmPtr.toNat + okmLen ≤ 2 ^ 64)
    (hpt : prkTail.length = 63) :
    let prk := hkdfExtractBytes F salt ikm
    IRReaches spqrHkdfToSliceIR (hkdfCallees pl F shaInv csn) ab
      (HkdfIRPost F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info okmLen csn args ab)
      12 [.i64 (BitVec.ofNat 64 okmLen), .i64 (BitVec.ofNat 64 info.length), .i64 infoPtr,
          .i64 (BitVec.ofNat 64 info.length), .i64 okmPtr]
      (shaInv ∗ HkdfCallerFrame saltPtr ikmPtr infoPtr dqSalt dqIkm dqInfo salt ikm info ∗
        ptsToUninit okmPtr okmLen ∗ ptsToUninit (ab 0) 176 ∗
        ptsTo (ab 0 + 176#64) .full (HmacSha256Bytes [] prkTail (F sha256IV (hmacIpad F prk)) 1 (F sha256IV (hmacOpad F prk))) ∗
        ptsToUninit (ab 0 + 320#64) 240)
      (tailPost := tailPost) := by
  intro prk
  obtain ⟨ha8, ha560, ha_k⟩ := alloca560_facts hab
  have h384a : (ab 0 + 384#64).toNat % 4 = 0 := (ha_k 384 (by decide)).2.2 (by decide)
  have h384n : (ab 0 + 384#64).toNat + 32 ≤ 2 ^ 64 := by have := (ha_k 384 (by decide)).1; omega
  have h320n : (ab 0 + 320#64).toNat + 64 ≤ 2 ^ 64 := by have := (ha_k 320 (by decide)).1; omega
  set bs0 := HmacSha256Bytes [] prkTail (F sha256IV (hmacIpad F prk)) 1 (F sha256IV (hmacOpad F prk))
  have hbs0 : bs0.length = 144 := length_hmacSha256Bytes (pending := []) (tail := prkTail) (by simpa using hpt)
  have hsp320 : ptsToUninit (ab 0 + 320#64) 240 =
      (ptsToUninit (ab 0 + 320#64) 144 ∗ ptsToUninit (ab 0 + 464#64) 96) := by
    rw [show (240 : Nat) = 144 + 96 from rfl, ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add]
  hk_blk spqrHkdfToSlice_ir_12
  refine wpOps_sub (A := ptsToUninit (ab 0) 176) (by ir_pull_frame) (Entails.of_eq (ptsToUninit_split_blk12_scr (ab 0))) ?_
  refine wpOps_sub (A := ptsToUninit (ab 0 + 320#64) 240) (by ir_pull_frame)
    (Entails.of_eq (by rw [hsp320, ptsToUninit_split_blk12_dst (ab 0 + 320#64)])) ?_
  hk_loadQ bs0, 120
  refine wpOps_load64_slice_val (bs := bs0) (off := 136) (v := 1#64) (by omega) (by omega) (hmacBytes_u64_136 hpt)
    (by ir_pull_frame) (by simp [envGet, BitVec.add_assoc]) ?_; ir_pure
  hk_loadQ bs0, 104
  refine wpOps_load64_slice_val (bs := bs0) (off := 96) (v := 1#64) (by omega) (by omega) (hmacBytes_u64_96 hpt)
    (by ir_pull_frame) (by simp [envGet, BitVec.add_assoc]) ?_; ir_pure
  hk_storeQ (ab 0 + 56#64)
  refine wpOps_store64_uninit_at (addr := ab 0 + 72#64) (newV := 1#64) (by simp [envGet]) rfl (by ir_pull_frame) ?_; ir_pure
  hk_storeQ (ab 0 + 40#64); hk_loadPQ bs0, 64
  have hm40 : (ptsTo (ab 0 + 40#64) .full (leBytes128 (word128OfBytesLE ((bs0.drop 104).take 16) 0)) ∗
      ptsTo (ab 0 + 56#64) .full (leBytes128 (word128OfBytesLE ((bs0.drop 120).take 16) 0)) ∗
      ptsToU64 (ab 0 + 72#64) .full 1#64) = ptsTo (ab 0 + 40#64) .full ((bs0.drop 104).take 40) := by
    simp only [leBytes128_chunk (by omega : 104 + 16 ≤ bs0.length), leBytes128_chunk (by omega : 120 + 16 ≤ bs0.length)]
    have h40 := ptsTo_merge_tail40 (ab 0 + 40#64) bs0 hbs0
    simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at h40
    rw [show (bs0.drop 136).take 8 = leBytes64 1#64 from hmacBytes_u64_136 hpt] at h40
    rw [← h40]; unfold ptsToU64; sep_perm
  have h40L : ((bs0.drop 104).take 40).length = 40 := by simp; omega
  refine wpOps_sub (A := ptsTo (ab 0 + 40#64) .full _ ∗ ptsTo (ab 0 + 56#64) .full _ ∗ ptsToU64 (ab 0 + 72#64) .full 1#64)
    (by ir_pull_frame) (Entails.of_eq hm40) ?_
  hk_loadPQ ((bs0.drop 104).take 40), 8
  refine wpOps_store64_uninit_at (addr := ab 0 + 32#64) (newV := 1#64) (by simp [envGet]) rfl (by ir_pull_frame) ?_; ir_pure
  hk_storePQ (ab 0); hk_storePQ (ab 0 + 432#64)
  have hm48 : (ptsToU64 (ab 0 + 32#64) .full 1#64 ∗ ptsTo (ab 0 + 40#64) .full ((bs0.drop 104).take 40)) =
      ptsTo (ab 0 + 32#64) .full ((bs0.drop 96).take 48) := by
    have h48 := ptsTo_merge_tail48 (ab 0 + 32#64) bs0 hbs0
    simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at h48
    rw [show (bs0.drop 96).take 8 = leBytes64 1#64 from hmacBytes_u64_96 hpt] at h48
    rw [← h48]; unfold ptsToU64; rfl
  have h48L : ((bs0.drop 96).take 48).length = 48 := by simp; omega
  refine wpOps_sub (A := ptsToU64 (ab 0 + 32#64) .full 1#64 ∗ ptsTo (ab 0 + 40#64) .full ((bs0.drop 104).take 40))
    (by ir_pull_frame) (Entails.of_eq hm48) ?_
  hk_loadQ ((bs0.drop 96).take 48), 0; hk_storePQ (ab 0 + 400#64)
  hk_loadPQ bs0, 32; hk_storePQ (ab 0 + 368#64)
  hk_loadPQ bs0, 0
  refine wpOps_load8_slice (base := ab 0 + 368#64) (bs := (bs0.drop 48).take 16) (off := 15) (by simp; omega) (by simp)
    (by rw [leBytes128_chunk (by omega : 48 + 16 ≤ bs0.length)]; ir_pull_frame)
    (by simp [envGet, BitVec.add_assoc]) ?_; ir_pure
  rw [hmacBytes_byte63 hpt]
  hk_storePQ (ab 0 + 336#64); hk_storeQ (ab 0 + 320#64)
  simp only [drop_take_drop_take bs0 104 8 16 40 (by decide), drop_take_drop_take bs0 104 24 16 40 (by decide),
    drop_take_drop_take bs0 96 0 16 48 (by decide), Nat.reduceAdd, AtomSep.atomAddr_add_off_add]
  have hmWork := ptsTo_merge_144_leBytes (ab 0 + 320#64) bs0 hbs0
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hmWork
  rw [leBytes128_chunk (by omega : 48 + 16 ≤ bs0.length)] at hmWork
  have hspBs0 := hmacBytes_unpack_nil (ab 0 + 320#64) (tail := prkTail)
    (inSt := F sha256IV (hmacIpad F prk)) (opSt := F sha256IV (hmacOpad F prk)) (n := 1) hpt
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hspBs0
  refine wpTerm_condBr_sub (A := ptsTo (ab 0 + 320#64) .full bs0) (by rw [← hmWork]; ir_pull_frame) (Entails.of_eq hspBs0) ?_
  refine wpTerm_condBr_bupd_sub (A := ptsTo (ab 0) .full ((bs0.drop 64).take 16) ∗
      ptsTo (ab 0 + 16#64) .full ((bs0.drop 80).take 16) ∗
      ptsTo (ab 0 + 32#64) .full ((bs0.drop 96).take 48) ∗ ptsToUninit (ab 0 + 80#64) 96)
    (by simp only [leBytes128_chunk (by omega : 64 + 16 ≤ bs0.length),
          leBytes128_chunk (by omega : 80 + 16 ≤ bs0.length)]; ir_pull_frame)
    (demote_scr_176 (ab 0) bs0 hbs0) ?_
  rw [csel_min32_ir (by unfold hkdfMaxOkmLen at hokmLe; omega)]
  have hfoldNil : F sha256IV (hmacIpad F prk) = (chunks64 (hmacIpad F prk ++ [])).foldl F sha256IV := by
    rw [List.append_nil, foldl_chunks64_single F sha256IV (length_hmacIpad F prk)]
  have hsubOkm : BitVec.ofNat 64 okmLen - BitVec.ofNat 64 (min okmLen 32) = BitVec.ofNat 64 (okmLen - min okmLen 32) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, BitVec.toNat_ofNat]; unfold hkdfMaxOkmLen at hokmLe; omega),
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold hkdfMaxOkmLen at hokmLe; omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by unfold hkdfMaxOkmLen at hokmLe; omega)]
  by_cases hge64 : 64 ≤ info.length
  · -- Block 15 -> 17 -> (18) -> 19 -> (14 | 20)
    have hcs : ConditionHolds .CS (AtomSep.subPState (BitVec.ofNat 64 info.length)
        (BitVec.zeroExtend 64 0x40#32 - ((0#8 : BitVec 8).zeroExtend 32).zeroExtend 64)) = true := by
      rw [show BitVec.zeroExtend 64 0x40#32 - ((0#8 : BitVec 8).zeroExtend 32).zeroExtend 64 = 64#64 from rfl,
          VDec.IR.conditionHolds_CS_subPState_toNat, decide_eq_true_eq]
      simp [BitVec.toNat_ofNat]; omega
    refine ir_br_true hcs ?_
    hk_blk spqrHkdfToSlice_ir_15
    refine ir_br_true (by decide) ?_
    set q := info.length / 64; set r := info.length % 64
    have hq1 : 1 ≤ q := by omega
    have hr64 : r < 64 := Nat.mod_lt _ (by decide)
    have hinfoSp := ptsTo_split_at infoPtr dqInfo info (64 * q) (Nat.mul_div_le _ 64) (by omega)
    hk_blk spqrHkdfToSlice_ir_17
    rw [lsr6_of_lt61 (by omega), and_mask64_of_lt61 (by omega), and_63_of_lt64 (by omega)]
    have hqNe : (BitVec.ofNat 64 q == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      have h := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat] at h; omega
    refine ir_br_false hqNe ?_
    hk_blk spqrHkdfToSlice_ir_18
    refine wpOps_load64 (v := 1#64)
      (by simp [envGet, BitVec.add_assoc]; ir_pull_frame) ?_; ir_pure
    refine wpOps_store64 (oldV := 1#64)
      (by simp [envGet, BitVec.add_assoc]; ir_pull_frame) ?_; ir_pure
    refine wpOps_call_sha256 (stPtr := ab 0 + 384#64) (blkPtr := infoPtr) (n := q)
      (bs := info.take (64 * q)) (by simp [envGet]) (by simp [envGet]) (by simp [envGet]; rfl)
      ⟨h384a, h384n, List.length_take_of_le (Nat.mul_div_le _ 64), hq1, by omega,
        by rw [List.length_take_of_le (Nat.mul_div_le _ 64)]; omega⟩
      (by unfold HkdfCallerFrame; rw [hinfoSp]; ir_pull_frame) ?_; ir_pure
    hk_blk spqrHkdfToSlice_ir_19
    refine wpOps_store8_at (addr := ab 0 + 383#64) (oldB := 0#8)
      (by simp [envGet, BitVec.add_assoc]) (by simp [envGet]; rfl) (by ir_pull_frame) ?_; ir_pure
    have htrR : (BitVec.ofNat 32 r).truncate 8 = BitVec.ofNat 8 r := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
    rw [htrR]
    have hrL : (info.drop (64 * q)).length = r := by simp [q, r]; omega
    have hremNw : (infoPtr + BitVec.ofNat 64 (64 * q)).toNat + r ≤ 2 ^ 64 := by
      rcases Nat.eq_zero_or_pos r with hr0 | hrp
      · rw [hr0, Nat.add_zero]; exact Nat.le_of_lt (BitVec.isLt _)
      · have hdm : 64 * q + r = info.length := Nat.div_add_mod info.length 64
        rw [show (infoPtr + BitVec.ofNat 64 (64 * q)).toNat = infoPtr.toNat + 64 * q by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 64 * q < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]]; omega
    refine wpOps_bupd_sub (A := ptsTo (ab 0 + 320#64) .full prkTail) (by ir_pull_frame)
      (demote_take_at (ab 0 + 320#64) prkTail r (by omega) (by omega)) ?_
    refine wpOps_call_memcpy (dst := ab 0 + 320#64) (src := infoPtr + BitVec.ofNat 64 (64 * q))
      (srcBs := info.drop (64 * q)) (n := r) (by simp [envGet]) (by simp [envGet]; rfl) (by simp [envGet]; rfl)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
      ⟨hrL, by omega, hremNw⟩ (by ir_pull_frame) fun _ => ?_; ir_pure
    refine wpOps_load8_u8 (addr := ab 0 + 383#64) (by simp [envGet, BitVec.add_assoc]) (by ir_pull_frame) ?_; ir_pure
    have hsp0_1 : ptsToUninit (ab 0) 176 = (ptsToUninit (ab 0) 1 ∗ ptsToUninit (ab 0 + 1#64) 175) := by
      rw [show (176 : Nat) = 1 + 175 from rfl, ptsToUninit_add (by decide)]
    refine wpOps_sub (A := ptsToUninit (ab 0) 176) (by ir_pull_frame) (Entails.of_eq hsp0_1) ?_
    refine wpOps_store8_uninit_at (addr := ab 0) (by simp [envGet]) rfl (by ir_pull_frame) ?_; ir_pure
    have hfoldQ : (chunks64 (info.take (64 * q))).foldl F (F sha256IV (hmacIpad F prk)) =
        (chunks64 (hmacIpad F prk ++ info.take (64 * q))).foldl F sha256IV := by
      rw [foldl_chunks64_append_of_dvd F sha256IV (by rw [length_hmacIpad]),
          foldl_chunks64_single F sha256IV (length_hmacIpad F prk)]
    have hcntQ : (1#64 : BitVec 64) + BitVec.ofNat 64 q =
        BitVec.ofNat 64 (1 + (info.take (64 * q)).length / 64) := by
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      congr 1; rw [List.length_take_of_le (Nat.mul_div_le _ 64)]; omega
    have hr32 : (BitVec.ofNat 8 r).zeroExtend 32 = BitVec.ofNat 32 r := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
    have hr64' : ((BitVec.ofNat 8 r).zeroExtend 32).zeroExtend 64 = BitVec.ofNat 64 r := by
      rw [hr32]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
    rw [hsubOkm, show (1#32 : BitVec 32).truncate 8 = 1#8 from rfl]
    by_cases hr63 : r = 63
    · have hne : ConditionHolds .NE (AtomSep.subPState ((BitVec.ofNat 8 r).zeroExtend 32) 0x3f#32) = false := by
        rw [hr32, hr63, AtomSep.conditionHolds_NE_subPState]; decide
      refine ir_br_false hne ?_
      rw [show ((BitVec.ofNat 8 r).zeroExtend 32).zeroExtend 64 = 63#64 by rw [hr32, hr63]; decide]
      refine IRReaches.conseq ?_
        (hkdf_blk20_ir F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info prkTail
          okmLen csn ab hab hinfoNw hinfoLt hokm1 hokmLe hokmNw hpt
          (info.take (64 * q)) (info.drop (64 * q)) (List.take_append_drop _ _)
          (by rw [List.length_take_of_le (Nat.mul_div_le _ 64)]; omega) (by omega)
          (by rw [List.length_take_of_le (Nat.mul_div_le _ 64)]; omega))
      rw [← hfoldQ, ← hcntQ, show ab 0 + 560#64 + 0xffffffffffffff70#64 = ab 0 + 416#64 by bv_omega,
          show prkTail.drop r = [] from List.eq_nil_of_length_eq_zero (by simp [hpt, hr63]),
          ptsTo_nil, AtomSep.emp_sepConj, hr63]
      unfold HkdfCallerFrame; rw [hinfoSp]; sep_perm
    · have hne : ConditionHolds .NE (AtomSep.subPState ((BitVec.ofNat 8 r).zeroExtend 32) 0x3f#32) = true := by
        rw [hr32, AtomSep.conditionHolds_NE_subPState, bne_iff_ne]; intro heq
        have h := congrArg BitVec.toNat heq
        simp [BitVec.toNat_ofNat] at h; exact hr63 (by omega)
      refine ir_br_true hne ?_
      refine ir_bupd_sub (A := ptsToU8 (ab 0) .full 1#8 ∗ ptsToUninit (ab 0 + 1#64) 175)
        (by sep_perm) (demote_b1_176 (ab 0) 1#8) ?_
      rw [hr64', show BitVec.zeroExtend 64 1#32 = 1#64 from rfl, ← hrL]
      refine IRReaches.conseq ?_
        (hkdf_blk14_ir F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info prkTail
          okmLen csn ab hab hinfoNw hinfoLt hokm1 hokmLe hokmNw hpt
          (info.take (64 * q)) (info.drop (64 * q)) (prkTail.drop r)
          (List.take_append_drop _ _) (by rw [List.length_take_of_le (Nat.mul_div_le _ 64)]; omega)
          (by omega) (by simp [hpt, hrL]) (by rw [List.length_take_of_le (Nat.mul_div_le _ 64)]; omega))
      rw [← hfoldQ, ← hcntQ, hrL, show ab 0 + 560#64 + 0xffffffffffffff70#64 = ab 0 + 416#64 by bv_omega]
      unfold HkdfCallerFrame; rw [hinfoSp]; sep_perm
  · -- Block 13 -> (20 | 14)
    have hlt64 : info.length < 64 := by omega
    have hcs : ConditionHolds .CS (AtomSep.subPState (BitVec.ofNat 64 info.length)
        (BitVec.zeroExtend 64 0x40#32 - ((0#8 : BitVec 8).zeroExtend 32).zeroExtend 64)) = false := by
      rw [show BitVec.zeroExtend 64 0x40#32 - ((0#8 : BitVec 8).zeroExtend 32).zeroExtend 64 = 64#64 from rfl,
          VDec.IR.conditionHolds_CS_subPState_toNat, decide_eq_false_iff_not]
      simp [BitVec.toNat_ofNat]; omega
    refine ir_br_false hcs ?_
    hk_blk spqrHkdfToSlice_ir_13
    refine wpOps_bupd_sub (A := ptsTo (ab 0 + 320#64) .full prkTail) (by ir_pull_frame)
      (demote_take_at (ab 0 + 320#64) prkTail info.length (by omega) (by omega)) ?_
    refine wpOps_call_memcpy (dst := ab 0 + 320#64) (src := infoPtr) (srcBs := info) (n := info.length)
      (by simp [envGet]) (by simp [envGet]) (by simp [envGet]; rfl)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
      ⟨rfl, by omega, hinfoNw⟩ (by unfold HkdfCallerFrame; ir_pull_frame) fun _ => ?_; ir_pure
    refine wpOps_store8_at (addr := ab 0 + 383#64) (oldB := 0#8)
      (by simp [envGet, BitVec.add_assoc]) (by simp [envGet]; rfl) (by ir_pull_frame) ?_; ir_pure
    have hsp0_1 : ptsToUninit (ab 0) 176 = (ptsToUninit (ab 0) 1 ∗ ptsToUninit (ab 0 + 1#64) 175) := by
      rw [show (176 : Nat) = 1 + 175 from rfl, ptsToUninit_add (by decide)]
    refine wpOps_sub (A := ptsToUninit (ab 0) 176) (by ir_pull_frame) (Entails.of_eq hsp0_1) ?_
    refine wpOps_store8_uninit_at (addr := ab 0) (by simp [envGet]) rfl (by ir_pull_frame) ?_; ir_pure
    have hiSum32 : ((((0#8 : BitVec 8).zeroExtend 32).zeroExtend 64).truncate 32) + (BitVec.ofNat 64 info.length).truncate 32 =
        BitVec.ofNat 32 info.length := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
    have hiTr8 : (BitVec.ofNat 32 info.length).truncate 8 = BitVec.ofNat 8 info.length := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
    have hiZext64 : (BitVec.ofNat 32 info.length).zeroExtend 64 = BitVec.ofNat 64 info.length := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
    rw [hiSum32, hiTr8, hsubOkm, show (1#32 : BitVec 32).truncate 8 = 1#8 from rfl]
    by_cases hi63 : info.length = 63
    · have heq63 : ConditionHolds .EQ (AtomSep.subPState (BitVec.ofNat 32 info.length) 0x3f#32) = true := by
        rw [hi63, AtomSep.conditionHolds_EQ_subPState]; decide
      refine ir_br_true heq63 ?_
      rw [show (BitVec.ofNat 32 info.length).zeroExtend 64 = 63#64 by rw [hiZext64, hi63]]
      refine IRReaches.conseq ?_
        (hkdf_blk20_ir F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info prkTail
          okmLen csn ab hab hinfoNw hinfoLt hokm1 hokmLe hokmNw hpt [] info rfl rfl hi63 (by decide))
      rw [← hfoldNil, show prkTail.drop info.length = [] from List.eq_nil_of_length_eq_zero (by simp [hpt, hi63]),
          ptsTo_nil, AtomSep.emp_sepConj, hi63]
      unfold HkdfCallerFrame; simp only [List.length_nil, Nat.zero_div, Nat.add_zero]; sep_perm
    · have hne63 : ConditionHolds .EQ (AtomSep.subPState (BitVec.ofNat 32 info.length) 0x3f#32) = false := by
        rw [AtomSep.conditionHolds_EQ_subPState, beq_eq_false_iff_ne]; intro heq
        have h := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h; change info.length = 63 at h; exact hi63 h
      refine ir_br_false hne63 ?_
      refine ir_bupd_sub (A := ptsToU8 (ab 0) .full 1#8 ∗ ptsToUninit (ab 0 + 1#64) 175)
        (by sep_perm) (demote_b1_176 (ab 0) 1#8) ?_
      rw [hiZext64, show BitVec.zeroExtend 64 1#32 = 1#64 from rfl]
      refine IRReaches.conseq ?_
        (hkdf_blk14_ir F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info prkTail
          okmLen csn ab hab hinfoNw hinfoLt hokm1 hokmLe hokmNw hpt [] info (prkTail.drop info.length)
          rfl rfl (by omega) (by simp [hpt]) (by decide))
      rw [← hfoldNil]; unfold HkdfCallerFrame; simp only [List.length_nil, Nat.zero_div, Nat.add_zero]; sep_perm

set_option maxHeartbeats 800000 in
private theorem hkdf_blk8_ir {pl : LinkPlacement} (F : ShaState → List (BitVec 8) → ShaState)
    (shaInv : SepProp) (saltPtr ikmPtr infoPtr okmPtr : BitVec 64)
    (dqSalt dqIkm dqInfo : Dfrac) (salt ikm info : List (BitVec 8))
    (okmLen csn : Nat) {args : List Val} (ab : AllocaId → BitVec 64)
    {tailPost : List Val → SepProp} (hab : AllocaBaseOk [560] ab)
    (hinfoNw : infoPtr.toNat + info.length ≤ 2 ^ 64) (hinfoLt : info.length < 2 ^ 60)
    (hokmLe : okmLen ≤ hkdfMaxOkmLen) (hokmNw : okmPtr.toNat + okmLen ≤ 2 ^ 64)
    (proc pend tailE : List (BitVec 8))
    (hmsg : proc ++ pend = ikm) (hproc64 : proc.length % 64 = 0)
    (hpendLe : pend.length ≤ 63) (htailE : tailE.length = 63 - pend.length)
    (hblkLt : 1 + proc.length / 64 < 2 ^ 55) :
    IRReaches spqrHkdfToSliceIR (hkdfCallees pl F shaInv csn) ab
      (HkdfIRPost F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info okmLen csn args ab)
      8 [.i64 (BitVec.ofNat 64 okmLen), .i64 infoPtr, .i64 (BitVec.ofNat 64 info.length),
         .i64 (BitVec.ofNat 64 info.length), .i64 okmPtr]
      (shaInv ∗ HkdfCallerFrame saltPtr ikmPtr infoPtr dqSalt dqIkm dqInfo salt ikm info ∗
        ptsToUninit okmPtr okmLen ∗ ptsToUninit (ab 0) 176 ∗
        ptsTo (ab 0 + 176#64) .full pend ∗ ptsTo (ab 0 + 176#64 + BitVec.ofNat 64 pend.length) .full tailE ∗
        ptsToU8 (ab 0 + 239#64) .full (BitVec.ofNat 8 pend.length) ∗
        ptsTo (ab 0 + 240#64) .full (shaStateBytes ((chunks64 (hmacIpad F salt ++ proc)).foldl F sha256IV)) ∗
        ptsToU64 (ab 0 + 272#64) .full (BitVec.ofNat 64 (1 + proc.length / 64)) ∗
        ptsTo (ab 0 + 280#64) .full (shaStateBytes (F sha256IV (hmacOpad F salt))) ∗
        ptsToU64 (ab 0 + 312#64) .full 1#64 ∗ ptsToUninit (ab 0 + 320#64) 240)
      (tailPost := tailPost) := by
  obtain ⟨ha8, ha560, ha_k⟩ := alloca560_facts hab
  set inSt := (chunks64 (hmacIpad F salt ++ proc)).foldl F sha256IV
  set opSt := F sha256IV (hmacOpad F salt)
  set eBs := HmacSha256Bytes pend tailE inSt (1 + proc.length / 64) opSt
  have heLen : eBs.length = 144 := length_hmacSha256Bytes (by omega)
  have hpackE := hmacBytes_unpack_full (ab 0 + 176#64) (pend := pend) (tail := tailE)
    (inSt := inSt) (opSt := opSt) (n := 1 + proc.length / 64) (by omega)
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hpackE
  rw [← AtomSep.atomAddr_add_off_add (ab 0) 176 pend.length] at hpackE
  have hsp0 : ptsToUninit (ab 0) 176 = (ptsToUninit (ab 0) 144 ∗ ptsToUninit (ab 0 + 144#64) 32) := by
    rw [show (176 : Nat) = 144 + 32 from rfl, ptsToUninit_add (by decide)]
  have hsp320 : ptsToUninit (ab 0 + 320#64) 240 =
      (ptsToUninit (ab 0 + 320#64) 152 ∗ ptsToUninit (ab 0 + 472#64) 3 ∗
        ptsToUninit (ab 0 + 475#64) 32 ∗ ptsToUninit (ab 0 + 507#64) 53) := by
    rw [show (240 : Nat) = 152 + (3 + (32 + 53)) from rfl,
        ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
    simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
  hk_blk spqrHkdfToSlice_ir_8
  refine wpOps_sub (A := ptsTo (ab 0 + 176#64) .full pend ∗ ptsTo (ab 0 + 176#64 + BitVec.ofNat 64 pend.length) .full tailE ∗
      ptsToU8 (ab 0 + 239#64) .full (BitVec.ofNat 8 pend.length) ∗ ptsTo (ab 0 + 240#64) .full (shaStateBytes inSt) ∗
      ptsToU64 (ab 0 + 272#64) .full (BitVec.ofNat 64 (1 + proc.length / 64)) ∗
      ptsTo (ab 0 + 280#64) .full (shaStateBytes opSt) ∗ ptsToU64 (ab 0 + 312#64) .full 1#64)
    (by ir_pull_frame) (Entails.of_eq hpackE.symm) ?_
  refine wpOps_sub (A := ptsToUninit (ab 0) 176) (by ir_pull_frame)
    (Entails.of_eq (by rw [hsp0, ptsToUninit_split5 (ab 0)])) ?_
  refine wpOps_sub (A := ptsToUninit (ab 0 + 320#64) 240) (by ir_pull_frame) (Entails.of_eq hsp320) ?_
  hk_loadPQ eBs, 96; hk_loadQ eBs, 128; hk_storePQ (ab 0 + 96#64)
  hk_loadPQ eBs, 32; hk_storeQ (ab 0 + 128#64); hk_storePQ (ab 0 + 32#64)
  hk_loadPQ eBs, 64; hk_storePQ (ab 0 + 64#64)
  hk_loadPQ eBs, 0; hk_storePQ (ab 0)
  have hm0 := ptsTo_merge_144_leBytes (ab 0) eBs heLen
  refine wpOps_sub (A := ptsTo (ab 0) .full eBs) (by rw [← hm0]; ir_pull_frame)
    (hmacOwn_of_ptsTo (ab 0) pend tailE inSt opSt (1 + proc.length / 64) ha8 (by omega) hpendLe htailE hblkLt) ?_
  refine wpOps_call_hmacFin (outPtr := ab 0 + 475#64) (hmacPtr := ab 0) (key := salt) (proc := proc) (pend := pend)
    (by simp [envGet]) (by simp [envGet])
    ⟨by have := (ha_k 475 (by decide)).1; omega, hproc64, hpendLe, hblkLt⟩ (by ir_pull_frame) fun _ => ?_; ir_pure
  set prk := hkdfExtractBytes F salt ikm
  have hprkEq : hmacWith F salt (proc ++ pend) = prk := by rw [hmsg]; rfl
  have hprkL : prk.length = 32 := length_hmacWith F salt ikm
  rw [hprkEq]
  refine wpOps_call_hmacNew (sret := ab 0 + 320#64) (keyPtr := ab 0 + 475#64) (dqK := .full) (key := prk)
    (by simp [envGet]) (by simp [envGet]) (by simp [envGet, hprkL])
    ⟨(ha_k 320 (by decide)).2.1 (by decide), by have := (ha_k 320 (by decide)).1; omega,
      by have := (ha_k 475 (by decide)).1; omega, by omega⟩
    (by ir_pull_frame) fun newRet => ?_; ir_pure
  refine wpOps_load64 (v := 0#64)
    (by simp [envGet, BitVec.add_assoc]; ir_pull_frame) ?_; ir_pure
  refine ir_br_false (by decide) ?_
  -- Unpack HmacSha256Own (ab 0 + 328) to get prkTail
  refine IRReaches.conseq (P' := ∃ₛ prkTail : List (BitVec 8),
      ⌜(ab 0 + 328#64).toNat % 8 = 0 ∧ (ab 0 + 328#64).toNat + 144 ≤ 2 ^ 64 ∧
        ([] : List (BitVec 8)).length ≤ 63 ∧ prkTail.length = 63 - ([] : List (BitVec 8)).length ∧ 1 < 2 ^ 55⌝ ∗
      ptsTo (ab 0 + 328#64) .full (HmacSha256Bytes [] prkTail (F sha256IV (hmacIpad F prk)) 1 (F sha256IV (hmacOpad F prk))) ∗
      (shaInv ∗ HkdfCallerFrame saltPtr ikmPtr infoPtr dqSalt dqIkm dqInfo salt ikm info ∗
        ptsToUninit okmPtr okmLen ∗ ptsToUninit (ab 0) 144 ∗ ptsToUninit (ab 0 + 144#64) 32 ∗
        ptsTo (ab 0 + 176#64) .full eBs ∗ ptsToU64 (ab 0 + 320#64) .full 0#64 ∗
        ptsToUninit (ab 0 + 472#64) 3 ∗ ptsTo (ab 0 + 475#64) .full prk ∗ ptsToUninit (ab 0 + 507#64) 53)) ?_ ?_
  · refine Entails.trans (Q := HmacSha256Own (ab 0 + 328#64) .full [] (F sha256IV (hmacIpad F prk)) 1
        (F sha256IV (hmacOpad F prk)) ∗
        (shaInv ∗ HkdfCallerFrame saltPtr ikmPtr infoPtr dqSalt dqIkm dqInfo salt ikm info ∗
          ptsToUninit okmPtr okmLen ∗ ptsToUninit (ab 0) 144 ∗ ptsToUninit (ab 0 + 144#64) 32 ∗
          ptsTo (ab 0 + 176#64) .full eBs ∗ ptsToU64 (ab 0 + 320#64) .full 0#64 ∗
          ptsToUninit (ab 0 + 472#64) 3 ∗ ptsTo (ab 0 + 475#64) .full prk ∗ ptsToUninit (ab 0 + 507#64) 53))
      (by rw [show ab 0 + 560#64 + 0xffffffffffffff10#64 = ab 0 + 320#64 by bv_omega]; sep_perm) ?_
    unfold HmacSha256Own
    rw [sepExists_sepConj_left]; exact AtomSep.sepExists_mono fun _ => by sep_perm
  refine IRReaches.exists_left fun prkTail => IRReaches.pure_left fun ⟨_, _, _, hpt', _⟩ => ?_
  have hpt : prkTail.length = 63 := by simpa using hpt'
  set bs0 := HmacSha256Bytes [] prkTail (F sha256IV (hmacIpad F prk)) 1 (F sha256IV (hmacOpad F prk))
  have hbs0 : bs0.length = 144 := length_hmacSha256Bytes (pending := []) (tail := prkTail) (by simpa using hpt)
  -- Demote eBs at 176 -> 144 uninit so Block 9 can copy bs0 from 328 into 176 via 32..176
  refine ir_bupd_sub (A := ptsTo (ab 0 + 176#64) .full eBs) (by sep_perm) (ptsTo_demote_eq (ab 0 + 176#64) eBs heLen) ?_
  have hsp0_b9 : (ptsToUninit (ab 0) 144 ∗ ptsToUninit (ab 0 + 144#64) 32) =
      (ptsToUninit (ab 0) 32 ∗ ptsToUninit (ab 0 + 32#64) 32 ∗ ptsToUninit (ab 0 + 64#64) 32 ∗
        ptsToUninit (ab 0 + 96#64) 32 ∗ ptsToUninit (ab 0 + 128#64) 32 ∗ ptsToUninit (ab 0 + 160#64) 16) := by
    rw [← hsp0, show (176 : Nat) = 32 + (32 + (32 + (32 + (32 + 16)))) from rfl,
        ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide),
        ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
    simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
  -- Block 9: copy bs0 from ab 0 + 328 to ab 0 + 176 via staging ab 0 + 32..176
  hk_blk spqrHkdfToSlice_ir_9
  refine wpOps_sub (A := ptsToUninit (ab 0) 144 ∗ ptsToUninit (ab 0 + 144#64) 32)
    (by ir_pull_frame) (Entails.of_eq hsp0_b9) ?_
  refine wpOps_sub (A := ptsToUninit (ab 0 + 176#64) 144) (by ir_pull_frame)
    (Entails.of_eq (ptsToUninit_split_blk9_dst (ab 0 + 176#64))) ?_
  hk_loadQ bs0, 96; hk_loadQ bs0, 80; hk_loadQ bs0, 112; hk_loadQ bs0, 128
  hk_storePQ (ab 0 + 128#64)
  hk_loadQ bs0, 32; hk_loadQ bs0, 48
  hk_storeQ (ab 0 + 160#64); hk_storePQ (ab 0 + 64#64)
  hk_loadQ bs0, 64; hk_loadQ bs0, 16
  refine wpOps_loadQ_slice (bs := leBytes128 (word128OfBytesLE ((bs0.drop 128).take 16) 0)) (off := 0)
    (by simp) (by simp) (by ir_pull_frame) (by simp [envGet]) ?_; ir_pure
  hk_storePQ (ab 0 + 96#64)
  hk_loadQ bs0, 0; hk_storePQ (ab 0 + 32#64)
  have hm128 : (ptsTo (ab 0 + 128#64) .full (leBytes128 (word128OfBytesLE ((bs0.drop 96).take 16) 0)) ∗
      ptsTo (ab 0 + 144#64) .full (leBytes128 (word128OfBytesLE ((bs0.drop 112).take 16) 0))) =
      ptsTo (ab 0 + 128#64) .full ((bs0.drop 96).take 32) := by
    rw [leBytes128_chunk (by omega), leBytes128_chunk (by omega),
        show ab 0 + 144#64 = (ab 0 + 128#64) + 16#64 by bv_omega,
        ptsTo_merge_at (ab 0 + 128#64) .full _ _ 16 (by simp; omega) (by simp; omega)]
    congr 1; rw [← show ((bs0.drop 96).take 32).take 16 = (bs0.drop 96).take 16 by rw [List.take_take]; simp,
      ← show ((bs0.drop 96).take 32).drop 16 = (bs0.drop 112).take 16 by rw [List.drop_take, List.drop_drop],
      List.take_append_drop]
  have hm80 : (ptsTo (ab 0 + 80#64) .full (leBytes128 (word128OfBytesLE ((bs0.drop 48).take 16) 0)) ∗
      ptsTo (ab 0 + 96#64) .full (leBytes128 (word128OfBytesLE ((bs0.drop 64).take 16) 0))) =
      ptsTo (ab 0 + 80#64) .full ((bs0.drop 48).take 32) := by
    rw [leBytes128_chunk (by omega), leBytes128_chunk (by omega),
        show ab 0 + 96#64 = (ab 0 + 80#64) + 16#64 by bv_omega,
        ptsTo_merge_at (ab 0 + 80#64) .full _ _ 16 (by simp; omega) (by simp; omega)]
    congr 1; rw [← show ((bs0.drop 48).take 32).take 16 = (bs0.drop 48).take 16 by rw [List.take_take]; simp,
      ← show ((bs0.drop 48).take 32).drop 16 = (bs0.drop 64).take 16 by rw [List.drop_take, List.drop_drop],
      List.take_append_drop]
  have h32L : ((bs0.drop 96).take 32).length = 32 := by simp; omega
  have h32L' : ((bs0.drop 48).take 32).length = 32 := by simp; omega
  refine wpOps_sub (A := ptsTo (ab 0 + 128#64) .full _ ∗ ptsTo (ab 0 + 144#64) .full _) (by ir_pull_frame) (Entails.of_eq hm128) ?_
  hk_loadPQ ((bs0.drop 96).take 32), 0; hk_storePQ (ab 0 + 256#64)
  refine wpOps_loadQ_slice (bs := leBytes128 (word128OfBytesLE ((bs0.drop 32).take 16) 0)) (off := 0)
    (by simp) (by simp) (by ir_pull_frame) (by simp [envGet]) ?_; ir_pure
  hk_storePQ (ab 0 + 288#64)
  refine wpOps_sub (A := ptsTo (ab 0 + 80#64) .full _ ∗ ptsTo (ab 0 + 96#64) .full _) (by ir_pull_frame) (Entails.of_eq hm80) ?_
  hk_loadPQ ((bs0.drop 48).take 32), 0
  refine wpOps_loadQ_slice (bs := leBytes128 (word128OfBytesLE ((bs0.drop 0).take 16) 0)) (off := 0)
    (by simp) (by simp) (by ir_pull_frame) (by simp [envGet]) ?_; ir_pure
  hk_storeQ (ab 0 + 240#64); hk_storePQ (ab 0 + 176#64); hk_storePQ (ab 0 + 208#64)
  -- Normalize all 9 chunks at ab 0 + 176..320 to bs0, and demote ab 0..176 & ab 0 + 320..560
  have hL96_0 : (((bs0.drop 96).take 32).drop 0).take 16 = (bs0.drop 96).take 16 := by
    rw [List.drop_zero, List.take_take]; simp
  have hL96_16 : (((bs0.drop 96).take 32).drop (0 + 16)).take 16 = (bs0.drop 112).take 16 := by
    rw [Nat.zero_add, List.drop_take, List.drop_drop]; simp
  have hL48_0 : (((bs0.drop 48).take 32).drop 0).take 16 = (bs0.drop 48).take 16 := by
    rw [List.drop_zero, List.take_take]; simp
  have hL48_16 : (((bs0.drop 48).take 32).drop (0 + 16)).take 16 = (bs0.drop 64).take 16 := by
    rw [Nat.zero_add, List.drop_take, List.drop_drop]; simp
  have hL_self (k : Nat) :
      (((bs0.drop k).take 16).drop 0).take 16 = (bs0.drop k).take 16 := by
    rw [List.drop_zero, List.take_of_length_le (by simp)]
  have hm176 := ptsTo_merge_144_leBytes (ab 0 + 176#64) bs0 hbs0
  simp only [leBytes128_chunk (by omega : 0 + 16 ≤ bs0.length), leBytes128_chunk (by omega : 16 + 16 ≤ bs0.length),
    leBytes128_chunk (by omega : 32 + 16 ≤ bs0.length), leBytes128_chunk (by omega : 48 + 16 ≤ bs0.length),
    leBytes128_chunk (by omega : 64 + 16 ≤ bs0.length), leBytes128_chunk (by omega : 80 + 16 ≤ bs0.length),
    leBytes128_chunk (by omega : 96 + 16 ≤ bs0.length), leBytes128_chunk (by omega : 112 + 16 ≤ bs0.length),
    leBytes128_chunk (by omega : 128 + 16 ≤ bs0.length),
    AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hm176
  refine wpTerm_condBr_sub (A := ptsTo (ab 0 + 176#64) .full bs0)
    (by simp only [hL96_0, hL96_16, hL48_0, hL48_16,
          leBytes128_chunk (by omega : 0 + 16 ≤ bs0.length), leBytes128_chunk (by omega : 16 + 16 ≤ bs0.length),
          leBytes128_chunk (by omega : 32 + 16 ≤ bs0.length), leBytes128_chunk (by omega : 48 + 16 ≤ bs0.length),
          leBytes128_chunk (by omega : 64 + 16 ≤ bs0.length), leBytes128_chunk (by omega : 80 + 16 ≤ bs0.length),
          leBytes128_chunk (by omega : 96 + 16 ≤ bs0.length), leBytes128_chunk (by omega : 112 + 16 ≤ bs0.length),
          leBytes128_chunk (by omega : 128 + 16 ≤ bs0.length),
          hL_self 0, hL_self 32, hL_self 128,
          AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
        rw [← hm176]; ir_pull_frame) Entails.rfl ?_
  have hdem0_176 : (ptsToUninit (ab 0) 32 ∗
      ptsTo (ab 0 + 32#64) .full ((bs0.drop 0).take 16) ∗ ptsTo (ab 0 + 48#64) .full ((bs0.drop 16).take 16) ∗
      ptsTo (ab 0 + 64#64) .full ((bs0.drop 32).take 16) ∗ ptsTo (ab 0 + 80#64) .full ((bs0.drop 48).take 32) ∗
      ptsTo (ab 0 + 112#64) .full ((bs0.drop 80).take 16) ∗ ptsTo (ab 0 + 128#64) .full ((bs0.drop 96).take 32) ∗
      ptsTo (ab 0 + 160#64) .full ((bs0.drop 128).take 16)) ⊢ |==> ptsToUninit (ab 0) 176 := by
    refine Entails.trans (bupd_sep_pair (bupd_intro _) (bupd_sep_pair (ptsTo_demote_eq _ _ (n := 16) (by simp; omega))
      (bupd_sep_pair (ptsTo_demote_eq _ _ (n := 16) (by simp; omega)) (bupd_sep_pair (ptsTo_demote_eq _ _ (n := 16) (by simp; omega))
        (bupd_sep_pair (ptsTo_demote_eq _ _ (n := 32) (by simp; omega)) (bupd_sep_pair (ptsTo_demote_eq _ _ (n := 16) (by simp; omega))
          (bupd_sep_pair (ptsTo_demote_eq _ _ (n := 32) (by simp; omega)) (ptsTo_demote_eq _ _ (n := 16) (by simp; omega)))))))))
      (bupd_mono (Entails.of_eq ?_))
    rw [show (176 : Nat) = 32 + (16 + (16 + (16 + (32 + (16 + (32 + 16)))))) from rfl,
        ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide),
        ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
    simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
  have hdem320_560 : (ptsToU64 (ab 0 + 320#64) .full 0#64 ∗ ptsTo (ab 0 + 328#64) .full bs0 ∗
      ptsToUninit (ab 0 + 472#64) 3 ∗ ptsTo (ab 0 + 475#64) .full prk ∗ ptsToUninit (ab 0 + 507#64) 53) ⊢
      |==> ptsToUninit (ab 0 + 320#64) 240 := by
    refine Entails.trans (bupd_sep_pair (ptsTo_demote_eq (ab 0 + 320#64) _ (n := 8) (by simp [AtomSep.Pure.leBytes64_length]))
      (bupd_sep_pair (ptsTo_demote_eq (ab 0 + 328#64) bs0 (n := 144) hbs0) (bupd_sep_pair (bupd_intro _)
        (bupd_sep_pair (ptsTo_demote_eq (ab 0 + 475#64) prk (n := 32) hprkL) (bupd_intro _))))) (bupd_mono (Entails.of_eq ?_))
    rw [show (240 : Nat) = 8 + (144 + (3 + (32 + 53))) from rfl,
        ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
    simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
  refine wpTerm_condBr_bupd_sub (A := ptsToUninit (ab 0) 32 ∗
      ptsTo (ab 0 + 32#64) .full ((bs0.drop 0).take 16) ∗ ptsTo (ab 0 + 48#64) .full ((bs0.drop 16).take 16) ∗
      ptsTo (ab 0 + 64#64) .full ((bs0.drop 32).take 16) ∗ ptsTo (ab 0 + 80#64) .full ((bs0.drop 48).take 32) ∗
      ptsTo (ab 0 + 112#64) .full ((bs0.drop 80).take 16) ∗ ptsTo (ab 0 + 128#64) .full ((bs0.drop 96).take 32) ∗
      ptsTo (ab 0 + 160#64) .full ((bs0.drop 128).take 16)) (by ir_pull_frame) hdem0_176 ?_
  refine wpTerm_condBr_bupd_sub (A := ptsToU64 (ab 0 + 320#64) .full 0#64 ∗ ptsTo (ab 0 + 328#64) .full bs0 ∗
      ptsToUninit (ab 0 + 472#64) 3 ∗ ptsTo (ab 0 + 475#64) .full prk ∗ ptsToUninit (ab 0 + 507#64) 53)
    (by ir_pull_frame) hdem320_560 ?_
  by_cases hokm0 : okmLen = 0
  · subst hokm0
    have hcs : ConditionHolds .CS (AtomSep.subPState (BitVec.ofNat 64 0 + 0xffffffffffffe01f#64) 0xffffffffffffe020#64) = false := by
      rw [VDec.IR.conditionHolds_CS_subPState_toNat, decide_eq_false_iff_not]
      have h := okmLen_zero_add_neg8161_lt; rw [BitVec.le_def] at h; exact h
    refine ir_br_false hcs ?_
    have hdemAll : (ptsToUninit (ab 0) 176 ∗ ptsTo (ab 0 + 176#64) .full bs0 ∗ ptsToUninit (ab 0 + 320#64) 240) ⊢
        |==> ptsToUninit (ab 0) 560 := by
      refine Entails.trans (bupd_sep_pair (bupd_intro _) (bupd_sep_pair (ptsTo_demote_eq (ab 0 + 176#64) bs0 (n := 144) hbs0) (bupd_intro _)))
        (bupd_mono (Entails.of_eq ?_))
      rw [show (560 : Nat) = 176 + (144 + 240) from rfl, ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
      simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
    refine ir_bupd_sub (A := ptsToUninit (ab 0) 176 ∗ ptsTo (ab 0 + 176#64) .full bs0 ∗ ptsToUninit (ab 0 + 320#64) 240)
      (by sep_perm) hdemAll ?_
    refine IRReaches.conseq ?_ (hkdf_blk10_ir F shaInv saltPtr ikmPtr infoPtr okmPtr newRet
      dqSalt dqIkm dqInfo salt ikm info 0 csn ab hokmLe)
    rw [hkdfToSliceUnchecked_eq_expandTail, KdfExpandPure.hkdfExpandTail_zero, ptsTo_nil, ptsToUninit_zero]; sep_perm
  · have hokm1 : 1 ≤ okmLen := by omega
    have hcs : ConditionHolds .CS (AtomSep.subPState (BitVec.ofNat 64 okmLen + 0xffffffffffffe01f#64) 0xffffffffffffe020#64) = true := by
      rw [VDec.IR.conditionHolds_CS_subPState_toNat, decide_eq_true_eq]
      have h := okmLen_add_neg8161_ge hokm1 hokmLe; rw [BitVec.le_def] at h; exact h
    refine ir_br_true hcs ?_
    exact IRReaches.conseq (by sep_perm)
      (hkdf_blk12_ir F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info prkTail
        okmLen csn ab hab hinfoNw hinfoLt hokm1 hokmLe hokmNw hpt)

set_option maxHeartbeats 800000 in
private theorem hkdf_ir_ok {pl : LinkPlacement} (F : ShaState → List (BitVec 8) → ShaState)
    (shaInv : SepProp) (saltPtr ikmPtr infoPtr okmPtr : BitVec 64)
    (dqSalt dqIkm dqInfo : Dfrac) (salt ikm info : List (BitVec 8)) (okmLen csn : Nat) :
    IRFnOkAlloca spqrHkdfToSliceIR (hkdfCallees pl F shaInv csn)
      (abiCallSpec 8 1 (hkdfToSliceSpec F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo
        salt ikm info okmLen csn)) := by
  apply irFnOkAlloca_abi8; intro ab a0 a1 a2 a3 a4 a5 a6 a7 hab
  have hab' : AllocaBaseOk [560] ab := hab
  refine IRReaches.conseq (P' :=
    ⌜a0 = saltPtr ∧ a1 = BitVec.ofNat 64 salt.length ∧ a2 = ikmPtr ∧ a3 = BitVec.ofNat 64 ikm.length ∧
      a4 = infoPtr ∧ a5 = BitVec.ofNat 64 info.length ∧ a6 = okmPtr ∧ a7 = BitVec.ofNat 64 okmLen ∧
      saltPtr.toNat + salt.length ≤ 2 ^ 64 ∧ salt.length < 2 ^ 60 ∧
      ikmPtr.toNat + ikm.length ≤ 2 ^ 64 ∧ ikm.length < 2 ^ 60 ∧
      infoPtr.toNat + info.length ≤ 2 ^ 64 ∧ info.length < 2 ^ 60 ∧
      okmPtr.toNat + okmLen ≤ 2 ^ 64 ∧ okmLen ≤ hkdfMaxOkmLen⌝ ∗
    (shaInv ∗ HkdfCallerFrame saltPtr ikmPtr infoPtr dqSalt dqIkm dqInfo salt ikm info ∗
      ptsToUninit okmPtr okmLen ∗ ptsToUninit (ab 0) 560))
    (by dsimp only [hkdfToSliceSpec]; rw [show spqrHkdfToSliceIR.allocas = [560] from rfl]
        dsimp only [allocasUninit, HkdfCallerFrame]; sep_perm) ?_
  refine IRReaches.pure_left fun ⟨h0, h1, h2, h3, h4, h5, h6, h7, hsb, hsl, hib, hil, hnb, hnl, hob, hokmLe⟩ => ?_
  subst a0 a1 a2 a3 a4 a5 a6 a7
  obtain ⟨ha8, ha560, ha_k⟩ := alloca560_facts hab'
  have h240a : (ab 0 + 240#64).toNat % 4 = 0 := (ha_k 240 (by decide)).2.2 (by decide)
  have h240n : (ab 0 + 240#64).toNat + 32 ≤ 2 ^ 64 := by have := (ha_k 240 (by decide)).1; omega
  have h176n : (ab 0 + 176#64).toNat + 64 ≤ 2 ^ 64 := by have := (ha_k 176 (by decide)).1; omega
  have hsp560 : ptsToUninit (ab 0) 560 =
      (ptsToUninit (ab 0) 152 ∗ ptsToUninit (ab 0 + 152#64) 24 ∗
        ptsToUninit (ab 0 + 176#64) 144 ∗ ptsToUninit (ab 0 + 320#64) 240) := by
    rw [show (560 : Nat) = 152 + (24 + (144 + 240)) from rfl,
        ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
    simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
  -- Block 0: call hmacNewFromSlice(ab 0, saltPtr, salt.length), check tag != 1
  hk_blk spqrHkdfToSlice_ir_0
  refine wpOps_sub (A := ptsToUninit (ab 0) 560) (by ir_pull_frame) (Entails.of_eq hsp560) ?_
  refine wpOps_call_hmacNew (sret := ab 0) (keyPtr := saltPtr) (dqK := dqSalt) (key := salt)
    (by simp [envGet]) (by simp [envGet]) (by simp [envGet])
    ⟨ha8, by omega, hsb, by omega⟩ (by unfold HkdfCallerFrame; ir_pull_frame) fun _ => ?_; ir_pure
  refine wpOps_load64 (v := 0#64) (by simp [envGet]; ir_pull_frame) ?_; ir_pure
  refine ir_br_false (by decide) ?_
  -- Unpack HmacSha256Own (ab 0 + 8) to obtain saltTail
  refine IRReaches.conseq (P' := ∃ₛ saltTail : List (BitVec 8),
      ⌜(ab 0 + 8#64).toNat % 8 = 0 ∧ (ab 0 + 8#64).toNat + 144 ≤ 2 ^ 64 ∧
        ([] : List (BitVec 8)).length ≤ 63 ∧ saltTail.length = 63 - ([] : List (BitVec 8)).length ∧ 1 < 2 ^ 55⌝ ∗
      ptsTo (ab 0 + 8#64) .full (HmacSha256Bytes [] saltTail (F sha256IV (hmacIpad F salt)) 1 (F sha256IV (hmacOpad F salt))) ∗
      (shaInv ∗ HkdfCallerFrame saltPtr ikmPtr infoPtr dqSalt dqIkm dqInfo salt ikm info ∗
        ptsToUninit okmPtr okmLen ∗ ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 152#64) 24 ∗
        ptsToUninit (ab 0 + 176#64) 144 ∗ ptsToUninit (ab 0 + 320#64) 240)) ?_ ?_
  · refine Entails.trans (Q := HmacSha256Own (ab 0 + 8#64) .full [] (F sha256IV (hmacIpad F salt)) 1
        (F sha256IV (hmacOpad F salt)) ∗
        (shaInv ∗ HkdfCallerFrame saltPtr ikmPtr infoPtr dqSalt dqIkm dqInfo salt ikm info ∗
          ptsToUninit okmPtr okmLen ∗ ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 152#64) 24 ∗
          ptsToUninit (ab 0 + 176#64) 144 ∗ ptsToUninit (ab 0 + 320#64) 240))
      (by unfold HkdfCallerFrame; sep_perm) ?_
    unfold HmacSha256Own
    rw [sepExists_sepConj_left]; exact AtomSep.sepExists_mono fun _ => by sep_perm
  refine IRReaches.exists_left fun saltTail => IRReaches.pure_left fun ⟨_, _, _, hst', _⟩ => ?_
  have hst : saltTail.length = 63 := by simpa using hst'
  set sBs := HmacSha256Bytes [] saltTail (F sha256IV (hmacIpad F salt)) 1 (F sha256IV (hmacOpad F salt))
  have hsBsL : sBs.length = 144 := length_hmacSha256Bytes (pending := []) (tail := saltTail) (by simpa using hst)
  -- Block 1: copy 144-byte sBs from ab 0 + 8 to ab 0 + 176
  hk_blk spqrHkdfToSlice_ir_1
  refine wpOps_sub (A := ptsToUninit (ab 0 + 176#64) 144) (by ir_pull_frame)
    (Entails.of_eq (ptsToUninit_split5 (ab 0 + 176#64))) ?_
  hk_loadQ sBs, 96; hk_loadQ sBs, 112; hk_loadQ sBs, 32; hk_storePQ (ab 0 + 272#64)
  hk_loadQ sBs, 48; hk_loadQ sBs, 128; hk_storePQ (ab 0 + 208#64)
  hk_loadQ sBs, 16; hk_loadQ sBs, 80; hk_storeQ (ab 0 + 304#64)
  refine wpOps_load8_slice (base := ab 0 + 224#64) (bs := (sBs.drop 48).take 16) (off := 15) (by simp; omega) (by simp)
    (by rw [leBytes128_chunk (by omega : 48 + 16 ≤ sBs.length)]; ir_pull_frame)
    (by simp [envGet, BitVec.add_assoc]) ?_; ir_pure
  rw [hmacBytes_byte63 hst]
  hk_loadQ sBs, 0; hk_storePQ (ab 0 + 176#64)
  hk_loadQ sBs, 64; hk_storePQ (ab 0 + 240#64)
  have hm176 := ptsTo_merge_144_leBytes (ab 0 + 176#64) sBs hsBsL
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hm176
  rw [leBytes128_chunk (by omega : 48 + 16 ≤ sBs.length)] at hm176
  have hspS := hmacBytes_unpack_nil (ab 0 + 176#64) (tail := saltTail)
    (inSt := F sha256IV (hmacIpad F salt)) (opSt := F sha256IV (hmacOpad F salt)) (n := 1) hst
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hspS
  have hdem0 : (ptsToU64 (ab 0) .full 0#64 ∗ ptsTo (ab 0 + 8#64) .full sBs ∗ ptsToUninit (ab 0 + 152#64) 24) ⊢
      |==> ptsToUninit (ab 0) 176 := by
    refine Entails.trans (bupd_sep_pair (ptsTo_demote_eq (ab 0) _ (n := 8) (by simp [AtomSep.Pure.leBytes64_length]))
      (bupd_sep_pair (ptsTo_demote_eq (ab 0 + 8#64) sBs (n := 144) hsBsL) (bupd_intro _))) (bupd_mono (Entails.of_eq ?_))
    rw [show (176 : Nat) = 8 + (144 + 24) from rfl, ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
    simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
  refine wpTerm_condBr_sub (A := ptsTo (ab 0 + 176#64) .full sBs) (by rw [← hm176]; ir_pull_frame) (Entails.of_eq hspS) ?_
  refine wpTerm_condBr_bupd_sub (A := ptsToU64 (ab 0) .full 0#64 ∗ ptsTo (ab 0 + 8#64) .full sBs ∗ ptsToUninit (ab 0 + 152#64) 24)
    (by ir_pull_frame) hdem0 ?_
  have hfoldNil : F sha256IV (hmacIpad F salt) = (chunks64 (hmacIpad F salt ++ [])).foldl F sha256IV := by
    rw [List.append_nil, foldl_chunks64_single F sha256IV (length_hmacIpad F salt)]
  by_cases hikm64 : 64 ≤ ikm.length
  · -- Block 3 -> Block 5 -> (Block 6) -> Block 7 -> Block 8
    have hcs : ConditionHolds .CS (AtomSep.subPState (BitVec.ofNat 64 ikm.length)
        (BitVec.zeroExtend 64 0x40#32 - ((0#8 : BitVec 8).zeroExtend 32).zeroExtend 64)) = true := by
      rw [show BitVec.zeroExtend 64 0x40#32 - ((0#8 : BitVec 8).zeroExtend 32).zeroExtend 64 = 64#64 from rfl,
          VDec.IR.conditionHolds_CS_subPState_toNat, decide_eq_true_eq]
      simp [BitVec.toNat_ofNat]; omega
    refine ir_br_true hcs ?_
    hk_blk spqrHkdfToSlice_ir_3
    refine ir_br_true (by decide) ?_
    set q := ikm.length / 64; set r := ikm.length % 64
    have hq1 : 1 ≤ q := by omega
    have hr64 : r < 64 := Nat.mod_lt _ (by decide)
    have hikmSp := ptsTo_split_at ikmPtr dqIkm ikm (64 * q) (Nat.mul_div_le _ 64) (by omega)
    hk_blk spqrHkdfToSlice_ir_5
    rw [lsr6_of_lt61 (by omega), and_mask64_of_lt61 (by omega), and_63_of_lt64 (by omega)]
    have hqNe : (BitVec.ofNat 64 q == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      have h := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat] at h; omega
    refine ir_br_false hqNe ?_
    hk_blk spqrHkdfToSlice_ir_6
    refine wpOps_load64 (v := 1#64) (by simp [envGet]; ir_pull_frame) ?_; ir_pure
    refine wpOps_store64 (oldV := 1#64) (by simp [envGet]; ir_pull_frame) ?_; ir_pure
    refine wpOps_call_sha256 (stPtr := ab 0 + 240#64) (blkPtr := ikmPtr) (n := q)
      (bs := ikm.take (64 * q)) (by simp [envGet]) (by simp [envGet]) (by simp [envGet]; rfl)
      ⟨h240a, h240n, List.length_take_of_le (Nat.mul_div_le _ 64), hq1, by omega,
        by rw [List.length_take_of_le (Nat.mul_div_le _ 64)]; omega⟩
      (by unfold HkdfCallerFrame; rw [hikmSp]; ir_pull_frame) ?_; ir_pure
    hk_blk spqrHkdfToSlice_ir_7
    refine wpOps_store8_at (addr := ab 0 + 239#64) (oldB := 0#8) (by simp [envGet]) (by simp [envGet]; rfl)
      (by ir_pull_frame) ?_; ir_pure
    have htrR : (BitVec.ofNat 32 r).truncate 8 = BitVec.ofNat 8 r := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
    have hrL : (ikm.drop (64 * q)).length = r := by simp [q, r]; omega
    have hremNw : (ikmPtr + BitVec.ofNat 64 (64 * q)).toNat + r ≤ 2 ^ 64 := by
      rcases Nat.eq_zero_or_pos r with hr0 | hrp
      · rw [hr0, Nat.add_zero]; exact Nat.le_of_lt (BitVec.isLt _)
      · have hdm : 64 * q + r = ikm.length := Nat.div_add_mod ikm.length 64
        rw [show (ikmPtr + BitVec.ofNat 64 (64 * q)).toNat = ikmPtr.toNat + 64 * q by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 64 * q < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]]; omega
    refine wpOps_bupd_sub (A := ptsTo (ab 0 + 176#64) .full saltTail) (by ir_pull_frame)
      (demote_take_at (ab 0 + 176#64) saltTail r (by omega) (by omega)) ?_
    refine wpOps_call_memcpy (dst := ab 0 + 176#64) (src := ikmPtr + BitVec.ofNat 64 (64 * q))
      (srcBs := ikm.drop (64 * q)) (n := r) (by simp [envGet]) (by simp [envGet]; rfl) (by simp [envGet]; rfl)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
      ⟨hrL, by omega, hremNw⟩ (by ir_pull_frame) fun _ => ?_; ir_pure
    have hfoldQ : (chunks64 (ikm.take (64 * q))).foldl F (F sha256IV (hmacIpad F salt)) =
        (chunks64 (hmacIpad F salt ++ ikm.take (64 * q))).foldl F sha256IV := by
      rw [foldl_chunks64_append_of_dvd F sha256IV (by rw [length_hmacIpad]),
          foldl_chunks64_single F sha256IV (length_hmacIpad F salt)]
    have hcntQ : (1#64 : BitVec 64) + BitVec.ofNat 64 q =
        BitVec.ofNat 64 (1 + (ikm.take (64 * q)).length / 64) := by
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      congr 1; rw [List.length_take_of_le (Nat.mul_div_le _ 64)]; omega
    refine IRReaches.conseq ?_
      (hkdf_blk8_ir F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info okmLen csn ab hab'
        hnb hnl hokmLe hob (ikm.take (64 * q)) (ikm.drop (64 * q)) (saltTail.drop r)
        (List.take_append_drop _ _) (by rw [List.length_take_of_le (Nat.mul_div_le _ 64)]; omega)
        (by omega) (by simp [hst, hrL]) (by rw [List.length_take_of_le (Nat.mul_div_le _ 64)]; omega))
    rw [← hfoldQ, ← hcntQ, htrR, hrL]; unfold HkdfCallerFrame; rw [hikmSp]; sep_perm
  · -- Block 2 -> Block 8
    have hlt64 : ikm.length < 64 := by omega
    have hcs : ConditionHolds .CS (AtomSep.subPState (BitVec.ofNat 64 ikm.length)
        (BitVec.zeroExtend 64 0x40#32 - ((0#8 : BitVec 8).zeroExtend 32).zeroExtend 64)) = false := by
      rw [show BitVec.zeroExtend 64 0x40#32 - ((0#8 : BitVec 8).zeroExtend 32).zeroExtend 64 = 64#64 from rfl,
          VDec.IR.conditionHolds_CS_subPState_toNat, decide_eq_false_iff_not]
      simp [BitVec.toNat_ofNat]; omega
    refine ir_br_false hcs ?_
    hk_blk spqrHkdfToSlice_ir_2
    refine wpOps_bupd_sub (A := ptsTo (ab 0 + 176#64) .full saltTail) (by ir_pull_frame)
      (demote_take_at (ab 0 + 176#64) saltTail ikm.length (by omega) (by omega)) ?_
    refine wpOps_call_memcpy (dst := ab 0 + 176#64) (src := ikmPtr) (srcBs := ikm) (n := ikm.length)
      (by simp [envGet]) (by simp [envGet]) (by simp [envGet]; rfl)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
      ⟨rfl, by omega, hib⟩ (by unfold HkdfCallerFrame; ir_pull_frame) fun _ => ?_; ir_pure
    refine wpOps_store8_at (addr := ab 0 + 239#64) (oldB := 0#8) (by simp [envGet]) (by simp [envGet]; rfl)
      (by ir_pull_frame) ?_; ir_pure
    have htrI : (BitVec.ofNat 32 ikm.length).truncate 8 = BitVec.ofNat 8 ikm.length := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
    rw [htrI]
    refine IRReaches.conseq ?_
      (hkdf_blk8_ir F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info okmLen csn ab hab'
        hnb hnl hokmLe hob [] ikm (saltTail.drop ikm.length) rfl rfl (by omega) (by simp [hst]) (by decide))
    rw [← hfoldNil]; unfold HkdfCallerFrame; simp only [List.length_nil, Nat.zero_div, Nat.add_zero]; sep_perm

/-! ## 6. Top-Level `hkdf_to_slice_atom_ok` -/

set_option maxHeartbeats 800000 in
/-- `0-sorry` `AbiCallOk` contract for `spqr::kdf::hkdf_to_slice` (`hkdfToSliceAtom`). -/
theorem hkdf_to_slice_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaState → List (BitVec 8) → ShaState) (shaInv : SepProp)
    (saltPtr ikmPtr infoPtr okmPtr : BitVec 64) (dqSalt dqIkm dqInfo : Dfrac)
    (salt ikm info : List (BitVec 8)) (okmLen compressStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded hkdfToSliceAtom pl)
    (hven_ns1 : pl.veneerAt hkdfToSliceAtom.id 0x44 = none) (hven_mc0 : pl.veneerAt hkdfToSliceAtom.id 0xb8 = none)
    (hven_cp0 : pl.veneerAt hkdfToSliceAtom.id 0x12c = none) (hven_mc1 : pl.veneerAt hkdfToSliceAtom.id 0x140 = none)
    (hven_fin0 : pl.veneerAt hkdfToSliceAtom.id 0x178 = none) (hven_ns2 : pl.veneerAt hkdfToSliceAtom.id 0x188 = none)
    (hven_mc_s : pl.veneerAt hkdfToSliceAtom.id 0x304 = none) (hven_cp_l : pl.veneerAt hkdfToSliceAtom.id 0x3a0 = none)
    (hven_mc_l : pl.veneerAt hkdfToSliceAtom.id 0x3b4 = none) (hven_mc_63 : pl.veneerAt hkdfToSliceAtom.id 0x3ec = none)
    (hven_cp_63 : pl.veneerAt hkdfToSliceAtom.id 0x408 = none) (hven_fin_b0 : pl.veneerAt hkdfToSliceAtom.id 0x444 = none)
    (hven_mc_b0 : pl.veneerAt hkdfToSliceAtom.id 0x454 = none) (hven_mc_f : pl.veneerAt hkdfToSliceAtom.id 0x494 = none)
    (hven_cp_f : pl.veneerAt hkdfToSliceAtom.id 0x4b0 = none) (hven_fin : pl.veneerAt hkdfToSliceAtom.id 0x4fc = none)
    (hven_mc_o : pl.veneerAt hkdfToSliceAtom.id 0x50c = none) (hven_mc_ge : pl.veneerAt hkdfToSliceAtom.id 0x5e8 = none)
    (hven_cp_ge1 : pl.veneerAt hkdfToSliceAtom.id 0x604 = none) (hven_cp_ge2 : pl.veneerAt hkdfToSliceAtom.id 0x630 = none)
    (hven_mc_ge2 : pl.veneerAt hkdfToSliceAtom.id 0x648 = none) (hven_mc_lt : pl.veneerAt hkdfToSliceAtom.id 0x6d8 = none)
    (hven_d0 : pl.veneerAt hkdfToSliceAtom.id 0xdc = none) (hven_d1 : pl.veneerAt hkdfToSliceAtom.id 0xf8 = none)
    (hven_d2 : pl.veneerAt hkdfToSliceAtom.id 0x354 = none) (hven_d3 : pl.veneerAt hkdfToSliceAtom.id 0x370 = none)
    (hven_d4 : pl.veneerAt hkdfToSliceAtom.id 0x670 = none) (hven_d5 : pl.veneerAt hkdfToSliceAtom.id 0x690 = none)
    (hven_d6 : pl.veneerAt hkdfToSliceAtom.id 0x6ac = none)
    (hnew : ∀ (sret keyPtr : BitVec 64) (dqK : Dfrac) (key : List (BitVec 8)),
      AbiCallOk onExit (pl.atomAddr hmacNewFromSliceAtom.id) ctx
        (hmacNewFromSliceSpec F shaInv sret keyPtr dqK key compressStackNeed))
    (hfin : ∀ (outPtr hmacPtr : BitVec 64) (key proc pend : List (BitVec 8)),
      AbiCallOk onExit (pl.atomAddr hmacFinalizeFixedAtom.id) ctx
        (hmacFinalizeFixedSpec F shaInv outPtr hmacPtr key proc pend compressStackNeed))
    (hmemcpy : ∀ (dq : Dfrac) (src : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec dq src))
    (hcomp : ∀ (stPtr blkPtr : BitVec 64) (dq : Dfrac) (st : ShaState) (bs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr extSha256CompressSym) ctx
        (sha256CompressSpec F shaInv stPtr blkPtr dq st bs compressStackNeed)) :
    AbiCallOk onExit (pl.atomAddr hkdfToSliceAtom.id) ctx
      (hkdfToSliceSpec F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo
        salt ikm info okmLen compressStackNeed) := by
  refine liftFnAtom_abi_sound_withMaxCalleeStack_alloca
    hkdfToSliceAtom spqrHkdfToSliceMachCFG spqrHkdfToSliceHints spqrHkdfToSliceIR
    (hkdfCallees pl F shaInv compressStackNeed)
    (hkdfToSliceSpec F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo
      salt ikm info okmLen compressStackNeed)
    8 1 (544 + compressStackNeed) hcode
    spqrHkdfToSlice_decompiled spqrHkdfToSlice_all64 rfl rfl rfl ?_ ?_
    (hkdfCallees_ok F shaInv compressStackNeed
      hven_ns1 hven_mc0 hven_cp0 hven_mc1 hven_fin0 hven_ns2 hven_mc_s hven_cp_l hven_mc_l
      hven_mc_63 hven_cp_63 hven_fin_b0 hven_mc_b0 hven_mc_f hven_cp_f hven_fin hven_mc_o
      hven_mc_ge hven_cp_ge1 hven_cp_ge2 hven_mc_ge2 hven_mc_lt
      hven_d0 hven_d1 hven_d2 hven_d3 hven_d4 hven_d5 hven_d6
      hnew hfin hmemcpy hcomp)
    (hkdf_ir_ok F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info okmLen compressStackNeed)
    (hnonnull := by simp [VDec.Lift.FrameLayout.allAllocasNonNull])
  · have hfs : spqrHkdfToSliceHints.layout.frameSize = 688 := rfl
    dsimp only [hkdfToSliceSpec]; rw [hfs]; omega
  · refine ⟨fun rb => ?_, fun _ _ => rfl⟩
    dsimp only [hkdfToSliceSpec]
    rw [VDec.Lift.readCallArgVals_8, VDec.Lift.regsOfArgs_8]

end LibsignalBinary.Proofs.Spqr.KdfExpand
