/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh3a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust

/-!
# `<Pqxdh as Handshake>::accept` Ciphertext Stage & Error Helpers (`LibsignalBinary.Proofs.Protocol.Pqxdh3b`)

Proves `AcceptRetPost`, the `dh4 == 0` and `ctBs` header validation error paths (`+0x2d8`, `+0x5c4`),
and the ciphertext + `kpkSec` stack-staging helper (`+0x31c..+0x398`) for
`<Pqxdh as Handshake>::accept` (`P122`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.Pqxdh3b

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp SepPersistent
  Entails Reaches regsOwn emp ptsTo ptsToU8 ptsToU64 ptsToUninit ptsTo_append
  sepExists_intro sepConj_assoc emp_sepConj sepConj_mono_right)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Common (fpInv recoverXEven edSmul)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpy_uninit_sym_ok memcpyUninitSpec_frameX16
  memcpyUninitSpec_frameX30)
open CryptoGames.RFC7748 (x25519Ref)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey KeyPair IdentityKey
  SignalProtocolError)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolRatchetPqxdhCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (speTagBaseWord isSpeCopyTag SpeRuntimeVal
  SpeMatchesModel RustBoxSliceOwn PublicKeyAt KeyPairAt IdentityKeyAt IdentityKeyPairAt
  KemKeyPairOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (publicKeyIsCanonicalPure)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (OptKeyPairAt RecipientParamsOwn
  pqxdhDeriveKeys pqxdhBobPreDecapsOk pqxdhAcceptEval)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (pqxdhAcceptAtom PqxdhAcceptResultOwn
  simdCsEq_trans_csp)
open LibsignalBinary.Proofs.Protocol.Pqxdh3a (orr_one_of_align16 and32_ff_word64_head3
  AcceptSavedRegs reaches_merge_uninit' pqxdh_accept_dealloc_5e0_ok pack_pqxdh_copy_err
  split_sret104_copy_err)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (SimdCsEq simdCsEq_v8_15 pure_eq_emp
  reaches_mat_uninit reaches_forget_ptsTo)

attribute [local irreducible] fpInv recoverXEven edSmul
attribute [local simp] memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30

/-! ## 1. Standard Return Postcondition & `dh4` / `ctBs` Error Helpers (`+0x2d8`, `+0x5c4`) -/

@[expose] def AcceptRetPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl) (rb0 : MachineRegs)
    (sretPtr paramsPtr ctBoxPtr : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (physAvail slotsAvail physNeed slotsNeed subStack : Nat) (pc' : BitVec 64) : SepProp :=
  ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
    ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
    StackBelow rb0.sp (4944 + subStack) ∗
    (∃ₛ pa' sa' : Nat,
      ⌜physAvail - physNeed ≤ pa' ∧ slotsAvail - slotsNeed ≤ sa'⌝ ∗
      PqxdhAcceptResultOwn m.Block sretPtr .full
        (pqxdhAcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp) ∗
      RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
      RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
      m.Heap pa' sa')

theorem pqxdh_accept_dh4_err_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P R : SepProp} [SepPersistent ctx] {r2d8 : MachineRegs}
    (m : MallocngIface onExit pl) (rb0 : MachineRegs)
    (sretPtr secBuf : BitVec 64) (p7 : List (BitVec 8))
    (pa sa physAvail slotsAvail physNeed slotsNeed subStack : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hfree : m.freeStackNeed ≤ subStack)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4944 ≤ rb0.sp.toNat)
    (_hsretAl : sretPtr.toNat % 8 = 0) (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (hsecNe : secBuf ≠ 0#64) (hp7 : p7.length = 7)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa)
    (hpre : P ⊢ ctx ∗ regsOwn r2d8 ∗ StackBelow (rb0.sp - 4944#64) subStack ∗
      ptsToUninit (rb0.sp - 4944#64) 8 ∗ ptsTo ((rb0.sp - 4944#64) + 8#64) .full (leBytes64 192#64) ∗
      ptsTo ((rb0.sp - 4944#64) + 16#64) .full (leBytes64 secBuf) ∗
      ptsToUninit ((rb0.sp - 4944#64) + 24#64) 4840 ∗
      AcceptSavedRegs (rb0.sp - 4944#64) rb0 ∗
      ptsToUninit sretPtr 104 ∗
      ptsToUninit secBuf 192 ∗ m.Block secBuf 192 ∗ m.Heap pa sa ∗ R)
    (hr_sp : r2d8.sp = rb0.sp - 4944#64) (hr19 : r2d8.x19 = sretPtr)
    (hr22 : r2d8.x22 = word64OfBytesLE (3#8 :: p7) 0)
    (hr25 : r2d8.x25 = rb0.x25) (hr26 : r2d8.x26 = rb0.x26) (hr27 : r2d8.x27 = rb0.x27)
    (hsimd : SimdCsEq rb0 r2d8) :
    Reaches onExit (pl.atomAddr pqxdhAcceptAtom.id + 0x2d8#64) P
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (4944 + subStack) ∗
        (∃ₛ pa' sa' : Nat,
          ⌜physAvail - physNeed ≤ pa' ∧ slotsAvail - slotsNeed ≤ sa'⌝ ∗
          PqxdhAcceptResultOwn m.Block sretPtr .full (.error .invalidKeyAgreement) ∗
          R ∗ m.Heap pa' sa')) := by
  refine Reaches.mono_pre hpre ?_
  have hcode : ctx ⊢ CodeAtomLoaded pqxdhAcceptAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have hsp_lt := rb0.sp.isLt
  rw [split_sret104_copy_err sretPtr]
  have hr_eq : r2d8 =
      { r2d8 with sp := rb0.sp - 4944#64, x19 := sretPtr,
                  x22 := word64OfBytesLE (3#8 :: p7) 0,
                  x25 := rb0.x25, x26 := rb0.x26, x27 := rb0.x27 } := by
    cases r2d8; subst hr_sp hr19 hr22 hr25 hr26 hr27; rfl
  rw [hr_eq]; clear hr_eq
  sym_steps to 0x2e0
  rw [and32_ff_word64_head3 p7 hp7]
  sym_branch hbr_gt
  sym_steps to 0x554
  sym_branch hbr_ne2
  sym_steps to 0x5b8
  sym_branch hbr_nz
  refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 8#64) 8
    (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_merge_uninit' (rb0.sp - 4944#64) 8 8 16 rfl
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_mat_uninit (sretPtr + 4#64) 4 (by sep_frame; exact Entails.rfl) fun pad4 hpad4 => ?_
  refine reaches_mat_uninit (sretPtr + 24#64) 32 (by sep_frame; exact Entails.rfl) fun mid32 hmid32 => ?_
  refine reaches_mat_uninit (sretPtr + 56#64) 48 (by sep_frame; exact Entails.rfl) fun tail48 htail48 => ?_
  conv in (ptsTo sretPtr .full _) => arg 3; change leBytes32 1#32
  conv in (ptsTo (sretPtr + 8#64) .full _) =>
    arg 3; change leBytes64 (speTagBaseWord + BitVec.ofNat 64 10) ++ leBytes64 0#64
  have hpack := pack_pqxdh_copy_err m.Block sretPtr 10 1#32
    (speTagBaseWord + BitVec.ofNat 64 10) 0#64 pad4 mid32 tail48
    .invalidKeyAgreement hsret104 hpad4 hmid32 htail48 rfl rfl (by decide) (fun _ h => h) (by decide)
  apply Reaches.mono_post; swap
  · apply pqxdh_accept_dealloc_5e0_ok m rb0 secBuf pa sa subStack
      hpl hrat hrt hm hfree hsp0 hsp_bound hsecNe
      (R := PqxdhAcceptResultOwn m.Block sretPtr .full (.error .invalidKeyAgreement) ∗ R)
    · sep_rw [hpack]; sep_cancel
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact simdCsEq_v8_15 hsimd
  · intro _
    refine sepConj_mono_right _ (Carbon.sepExists_mono fun rb' => ?_)
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine Entails.trans ?_ (sepExists_intro _ pa)
    refine Entails.trans ?_ (sepExists_intro _ sa)
    rw [pure_eq_emp ⟨hpa, hsa⟩, emp_sepConj]
    sep_frame

theorem pqxdh_accept_ct_err_5c4_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P R : SepProp} [SepPersistent ctx] {r5c4 : MachineRegs}
    (m : MallocngIface onExit pl) (rb0 : MachineRegs)
    (sretPtr secBuf : BitVec 64) (tag : Nat) (err : SignalProtocolError)
    (pa sa physAvail slotsAvail physNeed slotsNeed subStack : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hfree : m.freeStackNeed ≤ subStack)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4944 ≤ rb0.sp.toNat)
    (_hsretAl : sretPtr.toNat % 8 = 0) (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (hsecNe : secBuf ≠ 0#64)
    (hcopy : isSpeCopyTag tag = true) (hne23 : tag ≠ 23)
    (hmatch : ∀ rv : SpeRuntimeVal, (∀ pl40, rv ≠ .copy 23 pl40) → SpeMatchesModel rv err)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa)
    (hpre : P ⊢ ctx ∗ regsOwn r5c4 ∗ StackBelow (rb0.sp - 4944#64) subStack ∗
      ptsToUninit (rb0.sp - 4944#64) 8 ∗ ptsTo ((rb0.sp - 4944#64) + 8#64) .full (leBytes64 192#64) ∗
      ptsTo ((rb0.sp - 4944#64) + 16#64) .full (leBytes64 secBuf) ∗
      ptsToUninit ((rb0.sp - 4944#64) + 24#64) 4840 ∗
      AcceptSavedRegs (rb0.sp - 4944#64) rb0 ∗
      ptsToUninit sretPtr 104 ∗
      ptsToUninit secBuf 192 ∗ m.Block secBuf 192 ∗ m.Heap pa sa ∗ R)
    (hr_sp : r5c4.sp = rb0.sp - 4944#64) (hr19 : r5c4.x19 = sretPtr)
    (hr9 : r5c4.x9 = speTagBaseWord + BitVec.ofNat 64 tag)
    (hr25 : r5c4.x25 = rb0.x25) (hr26 : r5c4.x26 = rb0.x26) (hr27 : r5c4.x27 = rb0.x27)
    (hsimd : SimdCsEq rb0 r5c4) :
    Reaches onExit (pl.atomAddr pqxdhAcceptAtom.id + 0x5c4#64) P
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (4944 + subStack) ∗
        (∃ₛ pa' sa' : Nat,
          ⌜physAvail - physNeed ≤ pa' ∧ slotsAvail - slotsNeed ≤ sa'⌝ ∗
          PqxdhAcceptResultOwn m.Block sretPtr .full (.error err) ∗
          R ∗ m.Heap pa' sa')) := by
  refine Reaches.mono_pre hpre ?_
  have hcode : ctx ⊢ CodeAtomLoaded pqxdhAcceptAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have hsp_lt := rb0.sp.isLt
  have hsplit_sret :
      ptsToUninit sretPtr 104 =
        (ptsToUninit sretPtr 4 ∗ ptsToUninit (sretPtr + 4#64) 4 ∗
          ptsToUninit (sretPtr + 8#64) 16 ∗ ptsToUninit (sretPtr + 24#64) 8 ∗
          ptsToUninit (sretPtr + 32#64) 24 ∗ ptsToUninit (sretPtr + 56#64) 48) := by
    rw [split_sret104_copy_err sretPtr,
        Carbon.ptsToUninit_add (addr := sretPtr + 24#64) (m := 8) (n := 24) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  rw [hsplit_sret]
  let w1 := r5c4.x8
  have hr_eq : r5c4 =
      { r5c4 with sp := rb0.sp - 4944#64, x19 := sretPtr,
                  x9 := speTagBaseWord + BitVec.ofNat 64 tag,
                  x25 := rb0.x25, x26 := rb0.x26, x27 := rb0.x27 } := by
    cases r5c4; subst hr_sp hr19 hr9 hr25 hr26 hr27; rfl
  rw [hr_eq]; clear hr_eq
  sym_steps to 0x5dc
  sym_branch hbr_z
  refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 8#64) 8
    (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_merge_uninit' (rb0.sp - 4944#64) 8 8 16 rfl
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_mat_uninit (sretPtr + 4#64) 4 (by sep_frame; exact Entails.rfl) fun pad4 hpad4 => ?_
  refine reaches_mat_uninit (sretPtr + 32#64) 24 (by sep_frame; exact Entails.rfl) fun mid24 hmid24 => ?_
  refine reaches_mat_uninit (sretPtr + 56#64) 48 (by sep_frame; exact Entails.rfl) fun tail48 htail48 => ?_
  conv in (ptsTo sretPtr .full _) => arg 3; change leBytes32 1#32
  conv in (ptsTo (sretPtr + 24#64) .full _) => arg 3; change leBytes64 1568#64
  have hmerge32 :
      (ptsTo (sretPtr + 24#64) .full (leBytes64 1568#64) ∗
        ptsTo (sretPtr + 32#64) .full mid24) =
      ptsTo (sretPtr + 24#64) .full (leBytes64 1568#64 ++ mid24) := by
    rw [ptsTo_append (addr := sretPtr + 24#64) (bs1 := leBytes64 1568#64) (bs2 := mid24)
          (by simp [hmid24]),
        show (leBytes64 1568#64).length = 8 by simp,
        show (sretPtr + 24#64) + 8#64 = sretPtr + 32#64 by bv_omega]
  have hpack := pack_pqxdh_copy_err m.Block sretPtr tag 1#32
    (speTagBaseWord + BitVec.ofNat 64 tag) w1 pad4 (leBytes64 1568#64 ++ mid24) tail48
    err hsret104 hpad4 (by simp [hmid24]) htail48 rfl rfl hcopy hmatch hne23
  apply Reaches.mono_post; swap
  · apply pqxdh_accept_dealloc_5e0_ok m rb0 secBuf pa sa subStack
      hpl hrat hrt hm hfree hsp0 hsp_bound hsecNe
      (R := PqxdhAcceptResultOwn m.Block sretPtr .full (.error err) ∗ R)
    · sep_rw [Entails.of_eq hmerge32]; sep_rw [hpack]
      sep_cancel
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact simdCsEq_v8_15 hsimd
  · intro _
    refine sepConj_mono_right _ (Carbon.sepExists_mono fun rb' => ?_)
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine Entails.trans ?_ (sepExists_intro _ pa)
    refine Entails.trans ?_ (sepExists_intro _ sa)
    rw [pure_eq_emp ⟨hpa, hsa⟩, emp_sepConj]
    sep_frame

/-! ## 2. Ciphertext & `kpkSec` Stack-Staging Stage (`+0x31c .. +0x398`) -/

theorem acceptRetPost_of_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {F : ShaCompress} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {m : MallocngIface onExit pl} {rb0 : MachineRegs}
    {sretPtr paramsPtr ctBoxPtr : BitVec 64} {dqP dqCt : Dfrac}
    {ourIk : IdentityKey} {ourIdSk : PrivateKey} {ourSpkKp : KeyPair}
    {theirIk : IdentityKey} {theirEk : PublicKey}
    {kpkPub kpkSec ctBs : List (BitVec 8)} {ourOpkKp : Option KeyPair} {selfSess : Bool}
    {physAvail slotsAvail physNeed slotsNeed subStack : Nat}
    {err : SignalProtocolError} {post : BitVec 64 → SepProp}
    (heval : pqxdhAcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp = .error err)
    (herr : ∀ pc', AcceptRetPost F kyberDecaps m rb0 sretPtr paramsPtr ctBoxPtr dqP dqCt
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
      physAvail slotsAvail physNeed slotsNeed subStack pc' ⊢ post pc') (pc' : BitVec 64) :
    (⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
      ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
      StackBelow rb0.sp (4944 + subStack) ∗
      (∃ₛ pa' sa' : Nat,
        ⌜physAvail - physNeed ≤ pa' ∧ slotsAvail - slotsNeed ≤ sa'⌝ ∗
        PqxdhAcceptResultOwn m.Block sretPtr .full (.error err) ∗
        (RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
          RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs) ∗
        m.Heap pa' sa')) ⊢ post pc' := by
  refine Entails.trans ?_ (herr pc')
  unfold AcceptRetPost; rw [heval]; simp only [sepConj_assoc]; exact Entails.rfl

private theorem pqxdhAcceptEval_at_ct (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkSec ctBs dh4Part : List (BitVec 8)) (ourOpkKp : Option KeyPair)
    (hc : publicKeyIsCanonicalPure theirEk = true)
    (h1 : ((x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList == List.replicate 32 0#8) = false)
    (h2 : ((x25519Ref ourIdSk.bytes theirEk.bytes).toList == List.replicate 32 0#8) = false)
    (h3 : ((x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList == List.replicate 32 0#8) = false)
    (h4 : (match ourOpkKp with
      | none => Except.ok []
      | some opkKp =>
        let dh4 := (x25519Ref opkKp.privateKey.bytes theirEk.bytes).toList
        if dh4 == List.replicate 32 0#8 then Except.error SignalProtocolError.invalidKeyAgreement
        else Except.ok dh4) = .ok dh4Part) :
    pqxdhAcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp =
      match ctBs with
      | [] => .error .noKeyTypeIdentifier
      | b0 :: ctRest =>
        if b0 != 8#8 then .error (.badKeyType b0)
        else if ctBs.length != 1569 then .error (.badKeyLength ctBs.length)
        else .ok (pqxdhDeriveKeys F (List.replicate 32 0xff#8 ++
          (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList ++
          (x25519Ref ourIdSk.bytes theirEk.bytes).toList ++
          (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList ++ dh4Part ++
          kyberDecaps kpkSec ctRest)) := by
  unfold pqxdhAcceptEval; dsimp only
  simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h1, h2, h3]
  cases ourOpkKp with
  | none => cases h4; rfl
  | some opkKp =>
    dsimp only at h4 ⊢
    split at h4
    · cases h4
    · rename_i hcond; simp only [hcond]; cases h4; rfl

private theorem reaches_reclaim_ct_err {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {post : BitVec 64 → SepProp}
    (sp0 secBuf : BitVec 64) (secPre : List (BitVec 8)) (hsecLen : secPre.length ≤ 192)
    (hperm : P ⊢ (ptsTo (sp0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 secPre.length)) ∗
      ptsToUninit (sp0 + 32#64) 4832 ∗
      ptsTo secBuf .full secPre ∗
      ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length) (192 - secPre.length)) ∗ Frame)
    (hk : Reaches onExit pc (ptsToUninit (sp0 + 24#64) 4840 ∗ ptsToUninit secBuf 192 ∗ Frame) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  refine reaches_forget_ptsTo (sp0 + 24#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_merge_uninit' (sp0 + 24#64) 8 4832 4840 rfl
    (by rw [show (sp0 + 24#64) + BitVec.ofNat 64 8 = sp0 + 32#64 by bv_omega]
        sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo secBuf secPre.length (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit' secBuf secPre.length (192 - secPre.length) 192 (by omega)
    (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by sep_perm) hk

set_option maxHeartbeats 400000 in
theorem pqxdh_accept_ct_stage {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp} {r31c : MachineRegs}
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl) (rb0 : MachineRegs)
    (sretPtr paramsPtr ctBoxPtr secBuf : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs dh4Part secPre : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (pa sa physAvail slotsAvail physNeed slotsNeed subStack : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hfree : m.freeStackNeed ≤ subStack)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4944 ≤ rb0.sp.toNat)
    (hsretAl : sretPtr.toNat % 8 = 0) (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (hsecNe : secBuf ≠ 0#64) (_hsecBnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hsecLen : secPre.length ≤ 160)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa)
    (hcanonOk : publicKeyIsCanonicalPure theirEk = true)
    (hdh1Ok : ((x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList ==
        List.replicate 32 0#8) = false)
    (hdh2Ok : ((x25519Ref ourIdSk.bytes theirEk.bytes).toList ==
        List.replicate 32 0#8) = false)
    (hdh3Ok : ((x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList ==
        List.replicate 32 0#8) = false)
    (hdh4Eq : (match ourOpkKp with
        | none => Except.ok []
        | some opkKp =>
          let dh4 := (x25519Ref opkKp.privateKey.bytes theirEk.bytes).toList
          if dh4 == List.replicate 32 0#8 then Except.error SignalProtocolError.invalidKeyAgreement
          else Except.ok dh4) = .ok dh4Part)
    (hdh4Ok : (match ourOpkKp with
        | none => true
        | some opkKp =>
          (x25519Ref opkKp.privateKey.bytes theirEk.bytes).toList != List.replicate 32 0#8) = true)
    (hpre : P ⊢ ctx ∗ regsOwn r31c ∗ StackBelow (rb0.sp - 4944#64) subStack ∗
      ptsToUninit (rb0.sp - 4944#64) 8 ∗
      ptsTo ((rb0.sp - 4944#64) + 8#64) .full (leBytes64 192#64) ∗
      ptsTo ((rb0.sp - 4944#64) + 16#64) .full (leBytes64 secBuf) ∗
      ptsTo ((rb0.sp - 4944#64) + 24#64) .full (leBytes64 (BitVec.ofNat 64 secPre.length)) ∗
      ptsToUninit ((rb0.sp - 4944#64) + 32#64) 4832 ∗
      AcceptSavedRegs (rb0.sp - 4944#64) rb0 ∗
      ptsToUninit sretPtr 104 ∗
      ptsTo secBuf .full secPre ∗
      ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length) (192 - secPre.length) ∗
      m.Block secBuf 192 ∗
      RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
      RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
      m.Heap pa sa)
    (hr_sp : r31c.sp = rb0.sp - 4944#64) (hr19 : r31c.x19 = sretPtr)
    (hr20 : r31c.x20 = paramsPtr) (hr29 : r31c.x29 = (rb0.sp - 4944#64) + 4864#64)
    (hr25 : r31c.x25 = rb0.x25) (hr26 : r31c.x26 = rb0.x26) (hr27 : r31c.x27 = rb0.x27)
    (hsimd : SimdCsEq rb0 r31c)
    (herr : pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = false →
      ∀ pc', AcceptRetPost F kyberDecaps m rb0 sretPtr paramsPtr ctBoxPtr dqP dqCt
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
        physAvail slotsAvail physNeed slotsNeed subStack pc' ⊢ post pc')
    (hdecaps : ∀ {r398 : MachineRegs} (ctRest : List (BitVec 8)),
      ctBs = 8#8 :: ctRest → ctRest.length = 1568 →
      pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true →
      r398.sp = rb0.sp - 4944#64 →
      r398.x0 = (rb0.sp - 4944#64) + 0x20#64 →
      r398.x1 = (rb0.sp - 4944#64) + 0xc80#64 →
      r398.x8 = (rb0.sp - 4944#64) + 0x12a0#64 →
      r398.x19 = sretPtr →
      r398.x25 = rb0.x25 → r398.x26 = rb0.x26 → r398.x27 = rb0.x27 →
      r398.x29 = (rb0.sp - 4944#64) + 4864#64 →
      SimdCsEq rb0 r398 →
      Reaches onExit (pl.atomAddr pqxdhAcceptAtom.id + 0x398#64)
        (ctx ∗ regsOwn r398 ∗ StackBelow (rb0.sp - 4944#64) subStack ∗
          ptsToUninit (rb0.sp - 4944#64) 8 ∗
          ptsTo ((rb0.sp - 4944#64) + 8#64) .full (leBytes64 192#64) ∗
          ptsTo ((rb0.sp - 4944#64) + 16#64) .full (leBytes64 secBuf) ∗
          ptsTo ((rb0.sp - 4944#64) + 24#64) .full (leBytes64 (BitVec.ofNat 64 secPre.length)) ∗
          ptsTo ((rb0.sp - 4944#64) + 0x20#64) .full kpkSec ∗
          ptsTo ((rb0.sp - 4944#64) + 0xc80#64) .full ctRest ∗
          ptsToUninit ((rb0.sp - 4944#64) + 0x12a0#64) 96 ∗
          AcceptSavedRegs (rb0.sp - 4944#64) rb0 ∗
          ptsToUninit sretPtr 104 ∗
          ptsTo secBuf .full secPre ∗
          ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length) (192 - secPre.length) ∗
          m.Block secBuf 192 ∗
          RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
            ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
          RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
          m.Heap pa sa)
        post) :
    Reaches onExit (pl.atomAddr pqxdhAcceptAtom.id + 0x31c#64) P post := by
  refine Reaches.mono_pre hpre ?_
  have hcode : ctx ⊢ CodeAtomLoaded pqxdhAcceptAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have hsp_lt := rb0.sp.isLt
  have hr_eq : r31c =
      { r31c with sp := rb0.sp - 4944#64, x19 := sretPtr, x20 := paramsPtr,
                  x25 := rb0.x25, x26 := rb0.x26, x27 := rb0.x27,
                  x29 := (rb0.sp - 4944#64) + 4864#64 } := by
    cases r31c; subst hr_sp hr19 hr20 hr25 hr26 hr27 hr29; rfl
  rw [hr_eq]; clear hr_eq
  dsimp only [RecipientParamsOwn, RustBoxSliceOwn]
  sym_open_inv as ⟨pad6, ctBufPtr, hpBnd, hpad6, hctHdrBnd, hctLt63, hctBufNe, hctBufBnd⟩
  have hpack_rp :
      (IdentityKeyPairAt paramsPtr dqP ourIk ourIdSk ∗
        KeyPairAt (paramsPtr + 0x40#64) dqP ourSpkKp ∗
        IdentityKeyAt (paramsPtr + 0x80#64) dqP theirIk ∗
        PublicKeyAt (paramsPtr + 0xa0#64) dqP theirEk ∗
        KemKeyPairOwn m.Block (paramsPtr + 0xc0#64) dqP kpkPub kpkSec ∗
        ptsToU64 (paramsPtr + 0xe0#64) dqP ctBoxPtr ∗
        OptKeyPairAt (paramsPtr + 0xe8#64) dqP ourOpkKp ∗
        ptsToU8 (paramsPtr + 0x129#64) dqP (if selfSess then 1#8 else 0#8) ∗
        ptsTo (paramsPtr + 0x12a#64) dqP pad6) ⊢
      RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess := by
    dsimp only [RecipientParamsOwn]
    refine Entails.trans ?_ (sepExists_intro _ pad6)
    rw [pure_eq_emp ⟨hpBnd, hpad6⟩, emp_sepConj]; sep_frame
  rcases ctBs with _ | ⟨b0, ctRest⟩
  · -- Case 1: `ctBs = []` -> `cbz x10, +0x540` -> `.error .noKeyTypeIdentifier`
    simp only [List.length_nil, ↓reduceIte, emp_sepConj]
    sym_steps to 0x324
    sym_branch hbr_empty
    sym_steps to 0x5c4
    have heval : pqxdhAcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec [] ourOpkKp =
        .error .noKeyTypeIdentifier :=
      pqxdhAcceptEval_at_ct F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec [] dh4Part
        ourOpkKp hcanonOk hdh1Ok hdh2Ok hdh3Ok hdh4Eq
    have hnotOk : pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk [] ourOpkKp = false := by
      simp [pqxdhBobPreDecapsOk]
    have hpack_ct :
        (ptsToU64 ctBoxPtr dqCt ctBufPtr ∗ ptsToU64 (ctBoxPtr + 8#64) dqCt 0#64) ⊢
        RustBoxSliceOwn m.Block ctBoxPtr dqCt [] := by
      dsimp only [RustBoxSliceOwn]
      refine Entails.trans ?_ (sepExists_intro _ ctBufPtr)
      simp only [List.length_nil, ↓reduceIte]
      rw [pure_eq_emp ⟨hctHdrBnd, by decide, hctBufNe, hctBufBnd⟩, emp_sepConj, Carbon.sepConj_emp]
      sep_frame
    refine Reaches.mono_pre (by sep_rw [hpack_rp, hpack_ct]; exact Entails.rfl) ?_
    refine reaches_reclaim_ct_err (rb0.sp - 4944#64) secBuf secPre (by omega)
      (by sep_frame; exact Entails.rfl) ?_
    refine Reaches.mono_post (acceptRetPost_of_err heval (herr hnotOk)) ?_
    apply pqxdh_accept_ct_err_5c4_ok m rb0 sretPtr secBuf 7 .noKeyTypeIdentifier
      pa sa physAvail slotsAvail physNeed slotsNeed subStack
      hpl hrat hrt hm hfree hsp0 hsp_bound hsretAl hsret104 hsecNe
      (by decide) (by decide) (fun _ h => h) hpa hsa
      (R := RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt [])
    · sep_cancel
    · exact rfl
    · exact rfl
    · exact rfl
    · exact rfl
    · exact rfl
    · exact rfl
    · exact simdCsEq_v8_15 hsimd
  · -- `ctBs = b0 :: ctRest`
    have hne0_len : ¬ ((b0 :: ctRest).length = 0) := by simp
    simp only [hne0_len, ↓reduceIte]
    have hsplit_ct1 :
        ptsTo ctBufPtr dqCt (b0 :: ctRest) =
          (ptsTo ctBufPtr dqCt [b0] ∗ ptsTo (ctBufPtr + 1#64) dqCt ctRest) := by
      rw [show (b0 :: ctRest) = [b0] ++ ctRest from rfl,
          ptsTo_append (addr := ctBufPtr) (bs1 := [b0]) (bs2 := ctRest)
            (by simp only [List.length_cons] at hctLt63
                simp only [List.length_singleton]; omega)]
      rfl
    rw [hsplit_ct1]
    sym_steps to 0x324
    sym_branch hbr_empty
    on_goal 1 =>
      exfalso
      have ht := congrArg BitVec.toNat (beq_iff_eq.mp hbr_empty)
      simp only [List.length_cons] at hctLt63
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
      change ctRest.length + 1 = 0 at ht; omega
    sym_steps to 0x334
    have hpack_ct :
        (ptsToU64 ctBoxPtr dqCt ctBufPtr ∗
          ptsToU64 (ctBoxPtr + 8#64) dqCt (BitVec.ofNat 64 (b0 :: ctRest).length) ∗
          ptsTo ctBufPtr dqCt [b0] ∗ ptsTo (ctBufPtr + 1#64) dqCt ctRest ∗
          (if dqCt = .full then m.Block ctBufPtr (b0 :: ctRest).length else emp)) ⊢
        RustBoxSliceOwn m.Block ctBoxPtr dqCt (b0 :: ctRest) := by
      dsimp only [RustBoxSliceOwn]
      refine Entails.trans ?_ (sepExists_intro _ ctBufPtr)
      simp only [hne0_len, ↓reduceIte]
      rw [pure_eq_emp ⟨hctHdrBnd, hctLt63, hctBufNe, hctBufBnd⟩, emp_sepConj]
      sep_rw [← hsplit_ct1]; sep_frame
    sym_branch hbr_b0
    · -- Case 2: `b0 ≠ 8#8` -> `+0x548` -> `.error (.badKeyType b0)`
      have hb0_ne : b0 ≠ 8#8 := by
        intro h; subst h; revert hbr_b0; decide
      have hb0_bne : (b0 != 8#8) = true := bne_iff_ne.mpr hb0_ne
      have heval : pqxdhAcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk
          kpkSec (b0 :: ctRest) ourOpkKp = .error (.badKeyType b0) := by
        rw [pqxdhAcceptEval_at_ct F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec
          (b0 :: ctRest) dh4Part ourOpkKp hcanonOk hdh1Ok hdh2Ok hdh3Ok hdh4Eq]
        dsimp only; rw [hb0_bne]; rfl
      have hnotOk : pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk
          (b0 :: ctRest) ourOpkKp = false := by
        simp [pqxdhBobPreDecapsOk, hb0_ne]
      sym_steps to 0x5c4
      refine Reaches.mono_pre (by sep_rw [hpack_rp, hpack_ct]; exact Entails.rfl) ?_
      refine reaches_reclaim_ct_err (rb0.sp - 4944#64) secBuf secPre (by omega)
        (by sep_frame; exact Entails.rfl) ?_
      refine Reaches.mono_post (acceptRetPost_of_err heval (herr hnotOk)) ?_
      apply pqxdh_accept_ct_err_5c4_ok m rb0 sretPtr secBuf 31 (.badKeyType b0)
        pa sa physAvail slotsAvail physNeed slotsNeed subStack
        hpl hrat hrt hm hfree hsp0 hsp_bound hsretAl hsret104 hsecNe
        (by decide) (by decide) (fun _ h => h) hpa hsa
        (R := RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
          RustBoxSliceOwn m.Block ctBoxPtr dqCt (b0 :: ctRest))
      · sep_cancel
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact simdCsEq_v8_15 hsimd
    · -- `b0 = 8#8`
      have hb0_eq : b0 = 8#8 := by
        clear * - hbr_b0; revert b0 hbr_b0; decide
      subst hb0_eq
      sym_steps to 0x344
      sym_branch hbr_len
      · -- Case 3: `(8#8 :: ctRest).length ≠ 1569` -> `+0x56c` -> `.error (.badKeyLength _)`
        have hlen_ne : (8#8 :: ctRest).length ≠ 1569 := by
          intro h; simp only [List.length_cons] at h
          rw [show ctRest.length = 1568 by omega] at hbr_len
          revert hbr_len; decide
        have hlen_bne : ((8#8 :: ctRest).length != 1569) = true := bne_iff_ne.mpr hlen_ne
        have heval : pqxdhAcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk
            kpkSec (8#8 :: ctRest) ourOpkKp = .error (.badKeyLength (8#8 :: ctRest).length) := by
          rw [pqxdhAcceptEval_at_ct F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec
            (8#8 :: ctRest) dh4Part ourOpkKp hcanonOk hdh1Ok hdh2Ok hdh3Ok hdh4Eq]
          dsimp only; rw [show (8#8 != 8#8) = false by decide, hlen_bne]; rfl
        have hnotOk : pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk
            (8#8 :: ctRest) ourOpkKp = false := by
          unfold pqxdhBobPreDecapsOk; rw [beq_false_of_ne hlen_ne, Bool.and_false]
        sym_steps to 0x5c4
        refine Reaches.mono_pre (by sep_rw [hpack_rp, hpack_ct]; exact Entails.rfl) ?_
        refine reaches_reclaim_ct_err (rb0.sp - 4944#64) secBuf secPre (by omega)
          (by sep_frame; exact Entails.rfl) ?_
        refine Reaches.mono_post (acceptRetPost_of_err heval (herr hnotOk)) ?_
        apply pqxdh_accept_ct_err_5c4_ok m rb0 sretPtr secBuf 34
          (.badKeyLength (8#8 :: ctRest).length)
          pa sa physAvail slotsAvail physNeed slotsNeed subStack
          hpl hrat hrt hm hfree hsp0 hsp_bound hsretAl hsret104 hsecNe
          (by decide) (by decide) (fun _ h => h) hpa hsa
          (R := RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
            ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
            RustBoxSliceOwn m.Block ctBoxPtr dqCt (8#8 :: ctRest))
        · sep_cancel
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · exact simdCsEq_v8_15 hsimd
      · -- Case 4: `(8#8 :: ctRest).length = 1569` (`ctRest.length = 1568`) -> `+0x348 .. +0x398`!
        have hctRest1568 : ctRest.length = 1568 := by
          simp only [bne_eq_false_iff_eq] at hbr_len
          have ht := congrArg BitVec.toNat hbr_len
          simp only [List.length_cons] at hctLt63
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
          change ctRest.length + 1 = 1569 at ht
          omega
        have hpreOk : pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk
            (8#8 :: ctRest) ourOpkKp = true := by
          unfold pqxdhBobPreDecapsOk
          cases ourOpkKp with
          | none =>
            dsimp only [bne]; rw [hcanonOk, hdh1Ok, hdh2Ok, hdh3Ok]; simp [hctRest1568]
          | some opkKp =>
            dsimp only at hdh4Ok ⊢; rw [hdh4Ok]
            dsimp only [bne]; rw [hcanonOk, hdh1Ok, hdh2Ok, hdh3Ok]; simp [hctRest1568]
        rcases ctRest with _ | ⟨c0, ctTail⟩
        · simp at hctRest1568
        have hctTail1567 : ctTail.length = 1567 := by simpa using hctRest1568
        dsimp only [KemKeyPairOwn]
        sym_open_inv as ⟨hkemBnd, hkpkPub1568, hkpkSec3168⟩
        conv in (RustBoxSliceOwn m.Block ((paramsPtr + 0xc0#64) + 16#64) dqP kpkSec) =>
          dsimp only [RustBoxSliceOwn]
        sym_open_inv as ⟨kpkSecPtr, hkSecHdrBnd, hkSecLt63, hkSecPtrNe, hkSecPtrBnd⟩
        rcases kpkSec with _ | ⟨k0, kpkTail⟩
        · simp at hkpkSec3168
        have hkpkTail3167 : kpkTail.length = 3167 := by simpa using hkpkSec3168
        have hkpk_ne0 : ¬ ((k0 :: kpkTail).length = 0) := by simp
        simp only [hkpk_ne0, ↓reduceIte]
        have hsplit_kpk :
            ptsTo kpkSecPtr dqP (k0 :: kpkTail) =
              (ptsTo kpkSecPtr dqP [k0] ∗ ptsTo (kpkSecPtr + 1#64) dqP kpkTail) := by
          rw [show (k0 :: kpkTail) = [k0] ++ kpkTail from rfl,
              ptsTo_append (addr := kpkSecPtr) (bs1 := [k0]) (bs2 := kpkTail)
                (by rw [List.length_singleton, hkpkTail3167]; decide)]
          rfl
        have hsplit_ctRest :
            ptsTo (ctBufPtr + 1#64) dqCt (c0 :: ctTail) =
              (ptsTo (ctBufPtr + 1#64) dqCt [c0] ∗ ptsTo (ctBufPtr + 2#64) dqCt ctTail) := by
          rw [show (c0 :: ctTail) = [c0] ++ ctTail from rfl,
              ptsTo_append (addr := ctBufPtr + 1#64) (bs1 := [c0]) (bs2 := ctTail)
                (by rw [List.length_singleton, hctTail1567]; decide),
              show ([c0] : List (BitVec 8)).length = 1 from rfl,
              show (ctBufPtr + 1#64) + 1#64 = ctBufPtr + 2#64 by bv_omega]
        have hsplit_stk :
            ptsToUninit ((rb0.sp - 4944#64) + 32#64) 4832 =
              (ptsToUninit ((rb0.sp - 4944#64) + 0x20#64) 1 ∗
                ptsToUninit ((rb0.sp - 4944#64) + 33#64) 3167 ∗
                ptsToUninit ((rb0.sp - 4944#64) + 0xc80#64) 1 ∗
                ptsToUninit ((rb0.sp - 4944#64) + 3201#64) 1567 ∗
                ptsToUninit ((rb0.sp - 4944#64) + 0x12a0#64) 96) := by
          rw [Carbon.ptsToUninit_add (addr := (rb0.sp - 4944#64) + 32#64) (m := 1) (n := 4831) (by decide),
              Carbon.ptsToUninit_add (addr := (rb0.sp - 4944#64) + 32#64 + 1#64) (m := 3167) (n := 1664) (by decide),
              Carbon.ptsToUninit_add (addr := (rb0.sp - 4944#64) + 32#64 + 1#64 + 3167#64) (m := 1) (n := 1663) (by decide),
              Carbon.ptsToUninit_add (addr := (rb0.sp - 4944#64) + 32#64 + 1#64 + 3167#64 + 1#64) (m := 1567) (n := 96) (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
        rw [hsplit_kpk, hsplit_ctRest, hsplit_stk, hkpkSec3168,
            show ((paramsPtr + 0xc0#64) + 16#64) + 8#64 = paramsPtr + 0xd8#64 by bv_omega,
            show (paramsPtr + 0xc0#64) + 16#64 = paramsPtr + 0xd0#64 by bv_omega]
        have v36c := hpl.no_veneers pqxdhAcceptAtom.id 0x36c
        have v388 := hpl.no_veneers pqxdhAcceptAtom.id 0x388
        have hmc_kpk : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqP kpkTail) :=
          AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
            (memcpy_uninit_sym_ok dqP kpkTail hpl.runtime.sym_memcpy)
        have hmc_ct : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqCt ctTail) :=
          AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
            (memcpy_uninit_sym_ok dqCt ctTail hpl.runtime.sym_memcpy)
        sym_steps to 0x350
        sym_branch hbr_kpk
        sym_steps to 0x36c
        have hal_sp20 : ((rb0.sp - 4944#64) + 0x20#64).toNat % 16 = 0 := by bv_omega
        have hal_spc80 : ((rb0.sp - 4944#64) + 0xc80#64).toNat % 16 = 0 := by bv_omega
        rw [orr_one_of_align16 ((rb0.sp - 4944#64) + 0x20#64) hal_sp20,
            show ((rb0.sp - 4944#64) + 0x20#64) + 1#64 = (rb0.sp - 4944#64) + 33#64 by bv_omega,
            show BitVec.zeroExtend 64 (BitVec.truncate 32 3167#64) =
              BitVec.ofNat 64 kpkTail.length by rw [hkpkTail3167]; rfl,
            show (3167 : Nat) = (BitVec.ofNat 64 kpkTail.length).toNat by rw [hkpkTail3167]; rfl]
        sym_call hmc_kpk
        have hs1 := simdCsEq_trans_csp hsimd ‹_›
        sym_steps to 0x388
        have hpure_mc_ct :
            (ctBufPtr + 2#64).toNat + (BitVec.ofNat 64 ctTail.length).toNat ≤ 2 ^ 64 := by
          simp only [List.length_cons, hctTail1567] at hctBufBnd
          rw [hctTail1567, show (BitVec.ofNat 64 1567).toNat = 1567 from rfl]
          bv_omega
        rw [orr_one_of_align16 ((rb0.sp - 4944#64) + 0xc80#64) hal_spc80,
            show ((rb0.sp - 4944#64) + 0xc80#64) + 1#64 = (rb0.sp - 4944#64) + 3201#64 by bv_omega,
            show BitVec.zeroExtend 64 (BitVec.truncate 32 1567#64) =
              BitVec.ofNat 64 ctTail.length by rw [hctTail1567]; rfl,
            show (1567 : Nat) = (BitVec.ofNat 64 ctTail.length).toNat by rw [hctTail1567]; rfl]
        sym_call hmc_ct
        have hs2 := simdCsEq_trans_csp hs1 ‹_›
        sym_steps to 0x398
        have hk0_tr : BitVec.truncate 8 (BitVec.zeroExtend 64 k0) = k0 := by
          ext i hi; simp
        have hc0_tr : BitVec.truncate 8 (BitVec.zeroExtend 64 c0) = c0 := by
          ext i hi; simp
        have hmerge_stk_kpk :
            (ptsTo ((rb0.sp - 4944#64) + 0x20#64) .full [k0] ∗
              ptsTo ((rb0.sp - 4944#64) + 33#64) .full kpkTail) =
            ptsTo ((rb0.sp - 4944#64) + 0x20#64) .full (k0 :: kpkTail) := by
          rw [show (k0 :: kpkTail) = [k0] ++ kpkTail from rfl,
              ptsTo_append (addr := (rb0.sp - 4944#64) + 0x20#64) (bs1 := [k0]) (bs2 := kpkTail)
                (by rw [List.length_singleton, hkpkTail3167]; decide),
              show ([k0] : List (BitVec 8)).length = 1 from rfl,
              show ((rb0.sp - 4944#64) + 0x20#64) + 1#64 = (rb0.sp - 4944#64) + 33#64 by bv_omega]
        have hmerge_stk_ct :
            (ptsTo ((rb0.sp - 4944#64) + 0xc80#64) .full [c0] ∗
              ptsTo ((rb0.sp - 4944#64) + 3201#64) .full ctTail) =
            ptsTo ((rb0.sp - 4944#64) + 0xc80#64) .full (c0 :: ctTail) := by
          rw [show (c0 :: ctTail) = [c0] ++ ctTail from rfl,
              ptsTo_append (addr := (rb0.sp - 4944#64) + 0xc80#64) (bs1 := [c0]) (bs2 := ctTail)
                (by rw [List.length_singleton, hctTail1567]; decide),
              show ([c0] : List (BitVec 8)).length = 1 from rfl,
              show ((rb0.sp - 4944#64) + 0xc80#64) + 1#64 = (rb0.sp - 4944#64) + 3201#64 by bv_omega]
        have hpack_kpk_box :
            (ptsToU64 (paramsPtr + 0xd0#64) dqP kpkSecPtr ∗
              ptsToU64 (paramsPtr + 0xd8#64) dqP (BitVec.ofNat 64 3168) ∗
              ptsTo kpkSecPtr dqP [k0] ∗ ptsTo (kpkSecPtr + 1#64) dqP kpkTail ∗
              (if dqP = .full then m.Block kpkSecPtr 3168 else emp)) ⊢
            RustBoxSliceOwn m.Block ((paramsPtr + 0xc0#64) + 16#64) dqP (k0 :: kpkTail) := by
          dsimp only [RustBoxSliceOwn]
          refine Entails.trans ?_ (sepExists_intro _ kpkSecPtr)
          rw [pure_eq_emp ⟨hkSecHdrBnd, hkSecLt63, hkSecPtrNe, hkSecPtrBnd⟩, emp_sepConj]
          simp only [hkpk_ne0, ↓reduceIte]
          rw [show ((paramsPtr + 0xc0#64) + 16#64) + 8#64 = paramsPtr + 0xd8#64 by bv_omega,
              show (paramsPtr + 0xc0#64) + 16#64 = paramsPtr + 0xd0#64 by bv_omega,
              hkpkSec3168]
          sep_rw [← hsplit_kpk]
          sep_frame
        have hpack_kem :
            (RustBoxSliceOwn m.Block (paramsPtr + 0xc0#64) dqP kpkPub ∗
              RustBoxSliceOwn m.Block ((paramsPtr + 0xc0#64) + 16#64) dqP (k0 :: kpkTail)) ⊢
            KemKeyPairOwn m.Block (paramsPtr + 0xc0#64) dqP kpkPub (k0 :: kpkTail) := by
          dsimp only [KemKeyPairOwn]
          rw [pure_eq_emp ⟨hkemBnd, hkpkPub1568, hkpkSec3168⟩, emp_sepConj]
          sep_frame
        have hpack_ct2 :
            (ptsToU64 ctBoxPtr dqCt ctBufPtr ∗
              ptsToU64 (ctBoxPtr + 8#64) dqCt (BitVec.ofNat 64 (8#8 :: c0 :: ctTail).length) ∗
              ptsTo ctBufPtr dqCt [8#8] ∗
              ptsTo (ctBufPtr + 1#64) dqCt [c0] ∗
              ptsTo (ctBufPtr + 2#64) dqCt ctTail ∗
              (if dqCt = .full then m.Block ctBufPtr (8#8 :: c0 :: ctTail).length else emp)) ⊢
            RustBoxSliceOwn m.Block ctBoxPtr dqCt (8#8 :: c0 :: ctTail) := by
          refine Entails.trans ?_ hpack_ct
          sep_rw [← hsplit_ctRest]; sep_frame
        rw [hk0_tr, hc0_tr]
        apply Reaches.mono_pre
        on_goal 2 => apply hdecaps (c0 :: ctTail) rfl hctRest1568 hpreOk
        · sep_rw [hmerge_stk_kpk, hmerge_stk_ct]
          sep_rw [hpack_kpk_box]; sep_rw [hpack_kem]; sep_rw [hpack_rp]; sep_rw [hpack_ct2]
          sep_cancel
        · rfl
        · rfl
        · rfl
        · bv_omega
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · exact simdCsEq_v8_15 hs2

end LibsignalBinary.Proofs.Protocol.Pqxdh3b
