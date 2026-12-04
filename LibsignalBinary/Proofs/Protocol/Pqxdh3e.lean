/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DropGlue -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh3a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh3b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh3c -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh3d -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Runtime.Top
import LibsignalBinary.Proofs.Protocol.Pqxdh4a

/-!
# `<Pqxdh as Handshake>::accept` Entry Stage & `SampleNttStuckPost` (`LibsignalBinary.Proofs.Protocol.Pqxdh3e`)

Proves the entry stage (`+0x00..+0x11c`, chaining through `Pqxdh3d.pqxdh_accept_dh2_stage` to
`+0x398`) and the non-terminating `SampleNttStuckPost` lemmas (`pqxdh_accept_atom_stuck`,
`pqxdh_accept_sym_stuck`) for `<Pqxdh as Handshake>::accept` (`P122`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.Pqxdh3e

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk AbiSpec Dfrac MachineRegs StackBelow SepProp SepPersistent
  Entails Reaches regsOwn ptsTo ptsToU8 ptsToU64 ptsToUninit
  ptsTo_append
  sepExists_intro pure_sepConj_intro_left
  emp_sepConj
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Common (fpInv recoverXEven edSmul)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpy_uninit_sym_ok memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open CryptoGames.RFC7748 (x25519Ref)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey PrivateKey KeyPair IdentityKey
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Runtime.Top (runtime_satisfies)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolCoreCtx ProtocolMergedRoCtx
  ProtocolCodecsCtx ProtocolRatchetPqxdhCtx kyber1024DecapsulateSym
)
open LibsignalBinary.Proofs.Protocol.Placement2 (SampleNttStuckPost)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustBoxSliceOwn PublicKeyAt PrivateKeyAt KeyPairAt IdentityKeyAt IdentityKeyPairAt KemKeyPairOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (EdPointRep ProtocolExtCrypto)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  publicKeyIsCanonicalAtom publicKeyIsCanonicalPure publicKeyIsCanonicalSpec
  ProtocolExtSupplement
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  CurveAgreementResultOwn privateKeyCalculateAgreementSpec_frameX16
  privateKeyCalculateAgreementSpec_frameX30 private_key_calculate_agreement_sym_ok
)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  pqxdhAcceptSym publicKeyIsCanonicalSym OptKeyPairAt RecipientParamsOwn
  pqxdhBobPreDecapsOk pqxdhAcceptEval
)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (
  pqxdhAcceptAtom simdCsEq_trans_csp dealloc_no_refund_ok
)
open LibsignalBinary.Proofs.Protocol.Pqxdh3a (
  pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed pqxdhAcceptSubStack malloc28_le_pqxdhAcceptNeed
  AcceptSavedRegs reaches_merge_uninit' pqxdh_accept_dh123_err_ok pqxdh_accept_not_canonical_ok
)
open LibsignalBinary.Proofs.Protocol.Pqxdh3b (AcceptRetPost acceptRetPost_of_err)
open LibsignalBinary.Proofs.Protocol.Pqxdh3c (reaches_reclaim_sec_and_stk56 split_err_pad15)
open LibsignalBinary.Proofs.Protocol.Pqxdh3d (pqxdh_accept_dh2_stage)
open LibsignalBinary.Proofs.Protocol.Pqxdh4a (step_atom_call26_enter)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  SimdCsEq simdCsEq_refl pure_eq_emp ptsToU64_pair_eq
  reaches_contradict_false reaches_forget_ptsTo reaches_strip_alloc_pure
)

attribute [local irreducible] fpInv recoverXEven edSmul
attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  privateKeyCalculateAgreementSpec_frameX16 privateKeyCalculateAgreementSpec_frameX30

/-! ## 1. Stack Frame Carve & Unified Pre-Decapsulation Theorem (`+0x00 .. +0x398`) -/

private theorem split_prologue_frame (sp0 : BitVec 64) :
    ptsToUninit sp0 4944 =
      (ptsToUninit sp0 768 ∗
        ptsToUninit (sp0 + 768#64) 8 ∗
        ptsToUninit (sp0 + 776#64) 4088 ∗
        ptsToUninit (sp0 + 4864#64) 16 ∗
        ptsToUninit (sp0 + 4880#64) 8 ∗
        ptsToUninit (sp0 + 4888#64) 8 ∗
        ptsToUninit (sp0 + 4896#64) 16 ∗
        ptsToUninit (sp0 + 4912#64) 16 ∗
        ptsToUninit (sp0 + 4928#64) 16) := by
  rw [Carbon.ptsToUninit_add (addr := sp0) (m := 768) (n := 4176) (by decide),
      Carbon.ptsToUninit_add (addr := sp0 + 768#64) (m := 8) (n := 4168) (by decide),
      Carbon.ptsToUninit_add (addr := sp0 + 768#64 + 8#64) (m := 4088) (n := 80) (by decide),
      Carbon.ptsToUninit_add (addr := sp0 + 768#64 + 8#64 + 4088#64) (m := 16) (n := 64) (by decide),
      Carbon.ptsToUninit_add (addr := sp0 + 768#64 + 8#64 + 4088#64 + 16#64) (m := 8) (n := 56) (by decide),
      Carbon.ptsToUninit_add (addr := sp0 + 768#64 + 8#64 + 4088#64 + 16#64 + 8#64) (m := 8) (n := 48) (by decide),
      Carbon.ptsToUninit_add (addr := sp0 + 768#64 + 8#64 + 4088#64 + 16#64 + 8#64 + 8#64) (m := 16) (n := 32) (by decide),
      Carbon.ptsToUninit_add (addr := sp0 + 768#64 + 8#64 + 4088#64 + 16#64 + 8#64 + 8#64 + 16#64) (m := 16) (n := 16) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem ff32_eq_qpair :
    leBytes128 0xffffffffffffffffffffffffffffffff#128 ++
      leBytes128 0xffffffffffffffffffffffffffffffff#128 =
    List.replicate 32 0xff#8 := by
  decide

set_option maxHeartbeats 400000 in
theorem pqxdh_accept_pre_decaps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {heap : Nat → Nat → SepProp} {Rep : EdPointRep}
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl) (rb0 : MachineRegs)
    (sretPtr paramsPtr ctBoxPtr : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx heap F Rep kyberDecaps)
    (hextSupp : ProtocolExtSupplement onExit pl ctx kyberDecaps)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hcanon : ∀ pkPtr dq pk,
      AbiCallOk onExit (pl.atomAddr publicKeyIsCanonicalAtom.id) ctx
        (publicKeyIsCanonicalSpec pkPtr dq pk))
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hx8 : rb0.x8 = sretPtr) (hx0 : rb0.x0 = paramsPtr)
    (hsretAl : sretPtr.toNat % 8 = 0) (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (hpa0 : pqxdhAcceptPhysNeed ≤ physAvail) (hsa0 : pqxdhAcceptSlotsNeed ≤ slotsAvail)
    (herr : pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = false →
      ∀ pc', AcceptRetPost F kyberDecaps m rb0 sretPtr paramsPtr ctBoxPtr dqP dqCt
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
        physAvail slotsAvail pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed
        (pqxdhAcceptSubStack m) pc' ⊢ post pc')
    (hdecaps : ∀ {r398 : MachineRegs} (secBuf' : BitVec 64) (pa' sa' : Nat)
        (dh4Part ctRest : List (BitVec 8)) (_hsp_bound : 4944 ≤ rb0.sp.toNat),
      secBuf' ≠ 0#64 → secBuf'.toNat + 192 ≤ 2 ^ 64 →
      mallocPhysCost 32 ≤ pa' → mallocSlotsCost 32 ≤ sa' →
      physAvail - pqxdhAcceptPhysNeed ≤ pa' - mallocPhysCost 32 →
      slotsAvail - pqxdhAcceptSlotsNeed ≤ sa' - mallocSlotsCost 32 →
      (match ourOpkKp with
        | none => dh4Part = []
        | some opkKp => dh4Part = (x25519Ref opkKp.privateKey.bytes theirEk.bytes).toList) →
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
      let secPre := (((List.replicate 32 0xff#8 ++
        (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList) ++
        (x25519Ref ourIdSk.bytes theirEk.bytes).toList) ++
        (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList) ++ dh4Part
      Reaches onExit (pl.atomAddr pqxdhAcceptAtom.id + 0x398#64)
        (ctx ∗ regsOwn r398 ∗ StackBelow (rb0.sp - 4944#64) (pqxdhAcceptSubStack m) ∗
          ptsToUninit (rb0.sp - 4944#64) 8 ∗
          ptsTo ((rb0.sp - 4944#64) + 8#64) .full (leBytes64 192#64) ∗
          ptsTo ((rb0.sp - 4944#64) + 16#64) .full (leBytes64 secBuf') ∗
          ptsTo ((rb0.sp - 4944#64) + 24#64) .full (leBytes64 (BitVec.ofNat 64 secPre.length)) ∗
          ptsTo ((rb0.sp - 4944#64) + 0x20#64) .full kpkSec ∗
          ptsTo ((rb0.sp - 4944#64) + 0xc80#64) .full ctRest ∗
          ptsToUninit ((rb0.sp - 4944#64) + 0x12a0#64) 96 ∗
          AcceptSavedRegs (rb0.sp - 4944#64) rb0 ∗
          ptsToUninit sretPtr 104 ∗
          ptsTo secBuf' .full secPre ∗
          ptsToUninit (secBuf' + BitVec.ofNat 64 secPre.length) (192 - secPre.length) ∗
          m.Block secBuf' 192 ∗
          RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
            ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
          RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
          m.Heap pa' sa')
        post) :
    Reaches onExit (pl.atomAddr pqxdhAcceptAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (4944 + pqxdhAcceptSubStack m) ∗
        ptsToUninit sretPtr 104 ∗
        RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
        m.Heap physAvail slotsAvail)
      post := by
  have hcode : ctx ⊢ CodeAtomLoaded pqxdhAcceptAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have hsp_lt := rb0.sp.isLt
  have hcanon_sn : ∀ pkPtr dq pk,
      (publicKeyIsCanonicalSpec pkPtr dq pk).stackNeed ≤ pqxdhAcceptSubStack m := by
    intro _ _ _; dsimp only [publicKeyIsCanonicalSpec, pqxdhAcceptSubStack]; omega
  have halloc_sn : 16 + m.mallocStackNeed ≤ pqxdhAcceptSubStack m := by
    unfold pqxdhAcceptSubStack; omega
  have hca_sn : 4256 + m.mallocStackNeed ≤ pqxdhAcceptSubStack m := by
    unfold pqxdhAcceptSubStack; omega
  have hva_sn :
      160 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed) ≤ pqxdhAcceptSubStack m := by
    change 160 + max m.mallocStackNeed (max 64 m.reallocStackNeed) ≤ pqxdhAcceptSubStack m
    unfold pqxdhAcceptSubStack; omega
  have hfree_sn : m.freeStackNeed ≤ pqxdhAcceptSubStack m := by
    unfold pqxdhAcceptSubStack; omega
  have hp192 : mallocPhysCost 192 + 5 * mallocPhysCost 32 = pqxdhAcceptPhysNeed := rfl
  have hs192 : mallocSlotsCost 192 + 5 * mallocSlotsCost 32 = pqxdhAcceptSlotsNeed := rfl
  refine Reaches.mono_pre
    (by sep_perm :
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (4944 + pqxdhAcceptSubStack m) ∗
        ptsToUninit sretPtr 104 ∗
        RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
        m.Heap physAvail slotsAvail) ⊢
      StackBelow rb0.sp (4944 + pqxdhAcceptSubStack m) ∗
        (ctx ∗ regsOwn rb0 ∗ ptsToUninit sretPtr 104 ∗
          RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
            ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
          RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
          m.Heap physAvail slotsAvail)) ?_
  refine Reaches.alloc_stack_frame (frame := 4944) (by omega) fun hsp_bound => ?_
  rw [show 4944 + pqxdhAcceptSubStack m - 4944 = pqxdhAcceptSubStack m by omega,
      show BitVec.ofNat 64 4944 = 4944#64 from rfl,
      split_prologue_frame (rb0.sp - 4944#64)]
  refine Reaches.mono_pre
    (by sep_perm :
      _ ⊢ ctx ∗ regsOwn rb0 ∗ StackBelow (rb0.sp - 4944#64) (pqxdhAcceptSubStack m) ∗
        ptsToUninit (rb0.sp - 4944#64) 768 ∗
        ptsToUninit ((rb0.sp - 4944#64) + 768#64) 8 ∗
        ptsToUninit ((rb0.sp - 4944#64) + 776#64) 4088 ∗
        ptsToUninit ((rb0.sp - 4944#64) + 4864#64) 16 ∗
        ptsToUninit ((rb0.sp - 4944#64) + 4880#64) 8 ∗
        ptsToUninit ((rb0.sp - 4944#64) + 4888#64) 8 ∗
        ptsToUninit ((rb0.sp - 4944#64) + 4896#64) 16 ∗
        ptsToUninit ((rb0.sp - 4944#64) + 4912#64) 16 ∗
        ptsToUninit ((rb0.sp - 4944#64) + 4928#64) 16 ∗
        ptsToUninit sretPtr 104 ∗
        RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
        m.Heap physAvail slotsAvail) ?_
  dsimp only [RecipientParamsOwn, KeyPairAt]
  sym_open_inv as ⟨pad6, hpBnd, hpad6, hspkBnd⟩
  have hpack_rp :
      (IdentityKeyPairAt paramsPtr dqP ourIk ourIdSk ∗
        PublicKeyAt (paramsPtr + 0x40#64) dqP ourSpkKp.publicKey ∗
        PrivateKeyAt ((paramsPtr + 0x40#64) + 32#64) dqP ourSpkKp.privateKey ∗
        IdentityKeyAt (paramsPtr + 0x80#64) dqP theirIk ∗
        PublicKeyAt (paramsPtr + 0xa0#64) dqP theirEk ∗
        KemKeyPairOwn m.Block (paramsPtr + 0xc0#64) dqP kpkPub kpkSec ∗
        ptsToU64 (paramsPtr + 0xe0#64) dqP ctBoxPtr ∗
        OptKeyPairAt (paramsPtr + 0xe8#64) dqP ourOpkKp ∗
        ptsToU8 (paramsPtr + 0x129#64) dqP (if selfSess then 1#8 else 0#8) ∗
        ptsTo (paramsPtr + 0x12a#64) dqP pad6) ⊢
      RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess := by
    dsimp only [RecipientParamsOwn, KeyPairAt]
    refine Entails.trans ?_ (sepExists_intro _ pad6)
    rw [pure_eq_emp ⟨hpBnd, hpad6⟩, emp_sepConj, pure_eq_emp hspkBnd, emp_sepConj]
    sep_frame
  have v030 := hpl.no_veneers pqxdhAcceptAtom.id 0x30
  have v038 := hpl.no_veneers pqxdhAcceptAtom.id 0x38
  have v044 := hpl.no_veneers pqxdhAcceptAtom.id 0x44
  have v074 := hpl.no_veneers pqxdhAcceptAtom.id 0x74
  have v0a4 := hpl.no_veneers pqxdhAcceptAtom.id 0xa4
  have v0bc := hpl.no_veneers pqxdhAcceptAtom.id 0xbc
  sym_steps to 0x30
  rw [hx0, hx8,
      show rb0.sp - 80#64 - 4096#64 - 768#64 = rb0.sp - 4944#64 by bv_omega,
      show rb0.sp - 80#64 = (rb0.sp - 4944#64) + 4864#64 by bv_omega]
  have hfold_saved :
      (ptsTo ((rb0.sp - 4944#64) + 4864#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo ((rb0.sp - 4944#64) + 4880#64) .full (leBytes64 rb0.x28) ∗
        ptsToUninit ((rb0.sp - 4944#64) + 4888#64) 8 ∗
        ptsTo ((rb0.sp - 4944#64) + 4896#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
        ptsTo ((rb0.sp - 4944#64) + 4912#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
        ptsTo ((rb0.sp - 4944#64) + 4928#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ⊢
      AcceptSavedRegs (rb0.sp - 4944#64) rb0 := Entails.rfl
  sep_rw [hfold_saved]
  refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 768#64) 8
    (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_merge_uninit' (rb0.sp - 4944#64) 768 8 776 rfl
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit' (rb0.sp - 4944#64) 776 4088 4864 rfl
    (by sep_frame; exact Entails.rfl) ?_
  have hcanon_sym : AbiCallOk onExit (pl.symAddr publicKeyIsCanonicalSym) ctx
      (publicKeyIsCanonicalSpec (paramsPtr + 0xa0#64) dqP theirEk) := by
    rw [show pl.symAddr publicKeyIsCanonicalSym = pl.atomAddr publicKeyIsCanonicalAtom.id
          from hpl.sym_22]
    exact hcanon (paramsPtr + 0xa0#64) dqP theirEk
  have hcanon_f16 : (publicKeyIsCanonicalSpec (paramsPtr + 0xa0#64) dqP theirEk).FrameX16 :=
    ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  have hcanon_f30 : (publicKeyIsCanonicalSpec (paramsPtr + 0xa0#64) dqP theirEk).FrameX30 :=
    ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  have hp_ek : (paramsPtr + 0xa0#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have hsn_canon := hcanon_sn (paramsPtr + 0xa0#64) dqP theirEk
  sym_call hcanon_sym
  have hs_canon := simdCsEq_trans_csp (simdCsEq_refl rb0) ‹_›
  sym_open_inv as ⟨hx0_canon⟩
  by_cases hcanonOk : publicKeyIsCanonicalPure theirEk = true
  · -- `is_canonical(theirEk) == true`: allocate `192`B `secBuf`, write `0xff^32`, run `dh1` -> `dh2`!
    rw [hcanonOk] at hx0_canon; simp only [↓reduceIte] at hx0_canon
    have hb0 := congrArg (fun v => v.getLsbD 0) hx0_canon; simp at hb0
    sym_branch hbr_tbz
    · simp [hb0] at hbr_tbz
    have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
    sym_call hshim
    have hs_shim := simdCsEq_trans_csp hs_canon ‹_›
    sym_steps to 0x44
    have halloc192 := rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hrt hm
    have hpure_alloc192 :
        1 ≤ (192#64 : BitVec 64).toNat ∧ (192#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
        (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (192#64 : BitVec 64).toNat ∧
        mallocPhysCost (192#64 : BitVec 64).toNat ≤ physAvail ∧
        mallocSlotsCost (192#64 : BitVec 64).toNat ≤ slotsAvail := by
      change 1 ≤ 192 ∧ 192 ≤ MAX_MALLOC_REQ ∧ 1 ≤ 16 ∧ 1 ≤ 192 ∧
        mallocPhysCost 192 ≤ physAvail ∧ mallocSlotsCost 192 ≤ slotsAvail
      exact ⟨by decide, by decide, by decide, by decide, by omega, by omega⟩
    sym_call halloc192
    have hs_alloc := simdCsEq_trans_csp hs_shim ‹_›
    sym_branch hoom192
    · simp only [beq_iff_eq] at hoom192
      simp only [hoom192, ne_eq, not_true_eq_false, false_and]
      exact reaches_contradict_false (by sep_cancel)
    · let secBuf := rb_ret.x0
      rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 192#64)).toNat = 192 from rfl]
      refine reaches_strip_alloc_pure (o := secBuf) (n := 192) (by sep_frame; exact Entails.rfl)
        fun hsecNe _ hsecBnd => ?_
      have hsplit_stk4864 :
          ptsToUninit (rb0.sp - 4944#64) 4864 =
            (ptsToUninit (rb0.sp - 4944#64) 8 ∗
              ptsToUninit ((rb0.sp - 4944#64) + 8#64) 16 ∗
              ptsToUninit ((rb0.sp - 4944#64) + 24#64) 8 ∗
              ptsToUninit ((rb0.sp - 4944#64) + 0x20#64) 24 ∗
              ptsToUninit ((rb0.sp - 4944#64) + 56#64) 4808) := by
        rw [Carbon.ptsToUninit_add (addr := rb0.sp - 4944#64) (m := 8) (n := 4856) (by decide),
            Carbon.ptsToUninit_add (addr := (rb0.sp - 4944#64) + 8#64) (m := 16) (n := 4840) (by decide),
            Carbon.ptsToUninit_add (addr := (rb0.sp - 4944#64) + 8#64 + 16#64) (m := 8) (n := 4832) (by decide),
            Carbon.ptsToUninit_add (addr := (rb0.sp - 4944#64) + 8#64 + 16#64 + 8#64) (m := 24) (n := 4808) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [hsplit_stk4864,
          Carbon.ptsToUninit_add (addr := secBuf) (m := 32) (n := 160) (by decide),
          show (paramsPtr + 0x40#64) + 32#64 = paramsPtr + 0x60#64 by bv_omega]
      dsimp only [IdentityKeyAt]
      sym_steps to 0x74
      rw [ptsTo_append (addr := (rb0.sp - 4944#64) + 8#64)
            (bs1 := leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 192#64)))
            (bs2 := leBytes64 secBuf) (by simp),
          show (BitVec.zeroExtend 64 (BitVec.truncate 32 192#64) : BitVec 64) = 192#64 from rfl,
          show (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) : BitVec 64) = 32#64 from rfl,
          show (leBytes64 192#64).length = 8 by simp,
          show ((rb0.sp - 4944#64) + 8#64) + 8#64 = (rb0.sp - 4944#64) + 16#64 by bv_omega,
          ff32_eq_qpair]
      set pa1 := physAvail - mallocPhysCost 192
      set sa1 := slotsAvail - mallocSlotsCost 192
      have hpure_ca1 :
          ((rb0.sp - 4944#64) + 0x20#64).toNat + 24 ≤ 2 ^ 64 ∧
          mallocPhysCost 32 ≤ pa1 ∧ mallocSlotsCost 32 ≤ sa1 :=
        ⟨by bv_omega, by omega, by omega⟩
      have hca1 := private_key_calculate_agreement_sym_ok m ((rb0.sp - 4944#64) + 0x20#64)
        (paramsPtr + 0x60#64) (paramsPtr + 0x80#64) dqP dqP
        ourSpkKp.privateKey theirIk.publicKey pa1 sa1
        hpl (runtime_satisfies hpl.runtime) hextCrypto hcore hro hrt hm
        hextSupp.subtle_black_box_dalek_ok
      sym_call hca1
      have hs_dh1 := simdCsEq_trans_csp hs_alloc ‹_›
      dsimp only [CurveAgreementResultOwn]
      set dh1 := (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList
      by_cases hdh1Zero : (dh1 == List.replicate 32 0#8) = true
      · -- `dh1 == 0`: `b.eq +0x1a0` IS taken!
        simp only [hdh1Zero, ↓reduceIte]
        sym_open_inv as ⟨pad15, hsret24, hpad15⟩
        sep_rw [split_err_pad15 (rb0.sp - 4944#64) pad15 hsret24 hpad15]
        sym_steps to 0x84
        sym_branch hbr_eq1
        rw [ptsTo_append (addr := (rb0.sp - 4944#64) + 0x20#64)
              (bs1 := leBytes64 1#64)
              (bs2 := leBytes64 (word64OfBytesLE (3#8 :: pad15.take 7) 0))
              (by simp),
            show (leBytes64 1#64).length = 8 by simp,
            show ((rb0.sp - 4944#64) + 0x20#64) + 8#64 = (rb0.sp - 4944#64) + 40#64 by bv_omega,
            show (rb0.sp - 4944#64) + 0x20#64 = (rb0.sp - 4944#64) + 32#64 from rfl,
            show (rb0.sp - 4944#64) + 0x30#64 = (rb0.sp - 4944#64) + 48#64 from rfl]
        have hpack_rp1 :
            (IdentityKeyPairAt paramsPtr dqP ourIk ourIdSk ∗
              PublicKeyAt (paramsPtr + 0x40#64) dqP ourSpkKp.publicKey ∗
              PrivateKeyAt (paramsPtr + 0x60#64) dqP ourSpkKp.privateKey ∗
              PublicKeyAt (paramsPtr + 0x80#64) dqP theirIk.publicKey ∗
              PublicKeyAt (paramsPtr + 0xa0#64) dqP theirEk ∗
              KemKeyPairOwn m.Block (paramsPtr + 0xc0#64) dqP kpkPub kpkSec ∗
              ptsToU64 (paramsPtr + 0xe0#64) dqP ctBoxPtr ∗
              OptKeyPairAt (paramsPtr + 0xe8#64) dqP ourOpkKp ∗
              ptsToU8 (paramsPtr + 0x129#64) dqP (if selfSess then 1#8 else 0#8) ∗
              ptsTo (paramsPtr + 0x12a#64) dqP pad6) ⊢
            RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
              ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess := by
          rw [show paramsPtr + 0x60#64 = (paramsPtr + 0x40#64) + 32#64 by bv_omega]
          exact hpack_rp
        have hnotOk : pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = false := by
          unfold pqxdhBobPreDecapsOk; dsimp only [bne]
          rw [show ((x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList == List.replicate 32 0#8) = true from hdh1Zero]
          simp
        have heval : pqxdhAcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp =
            .error .invalidKeyAgreement := by
          unfold pqxdhAcceptEval; dsimp only
          simp only [hcanonOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, dh1, hdh1Zero]
        refine Reaches.mono_pre (by sep_rw [hpack_rp1]; exact Entails.rfl) ?_
        refine reaches_reclaim_sec_and_stk56 (rb0.sp - 4944#64) secBuf (List.replicate 32 0xff#8) 32 160 32#64
          (leBytes64 1#64) (leBytes64 (word64OfBytesLE (3#8 :: pad15.take 7) 0)) (pad15.drop 7)
          (by simp) rfl (by simp) (by simp) (by simp [hpad15])
          (by sep_frame; exact Entails.rfl) ?_
        refine Reaches.mono_post (acceptRetPost_of_err heval (herr hnotOk)) ?_
        apply pqxdh_accept_dh123_err_ok m rb0 sretPtr secBuf (pad15.take 7)
          pa1 sa1 physAvail slotsAvail pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed (pqxdhAcceptSubStack m)
          hpl hrat hrt hm hfree_sn hsp0 hsp_bound hsretAl hsret104 hsecNe
          (by simp [hpad15]) (by omega) (by omega)
          (R := RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
            ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
            RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs)
        · sep_cancel
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · exact hs_dh1
      · -- `dh1 != 0`: copies `dh1` (`32`B) to `secBuf + 32`, deallocs `dh1Buf`, jumps to `+0x11c` (`dh2`)!
        have hdh1False : (dh1 == List.replicate 32 0#8) = false := Bool.eq_false_iff.mpr hdh1Zero
        have hdh1Len : dh1.length = 32 :=
          (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList_length
        simp only [hdh1False, Bool.false_eq_true, ↓reduceIte]
        conv in RustBoxSliceOwn m.Block (((rb0.sp - 4944#64) + 0x20#64) + 8#64) _ _ =>
          unfold RustBoxSliceOwn
        sym_open_inv as ⟨dh1Buf, _hsret24, _hdh1Hdr, _hdh1Lt63, _hdh1Ne, hdh1Bnd⟩
        simp only [hdh1Len, show ¬(32 = 0) by decide, ↓reduceIte]
        sep_rw [ptsToU64_pair_eq ((rb0.sp - 4944#64) + 0x20#64) 0#64 dh1Buf]
        rw [show ((rb0.sp - 4944#64) + 0x20#64 + 8#64) + 8#64 = (rb0.sp - 4944#64) + 0x30#64 by bv_omega,
            Carbon.ptsToUninit_add (addr := secBuf + 32#64) (m := 32) (n := 128) (by decide),
            show (secBuf + 32#64) + 32#64 = secBuf + 64#64 by bv_omega]
        dsimp only [ptsToU64]
        sym_steps to 0x84
        sym_branch hbr_eq1
        sym_steps to 0x8c
        sym_branch hbr_hs
        sym_steps to 0x94
        sym_branch hbr_z23
        sym_steps to 0xa4
        have hmc1 : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full dh1) :=
          AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
            (memcpy_uninit_sym_ok .full dh1 hpl.runtime.sym_memcpy)
        have ⟨hmc1_dst, hmc1_src⟩ :
            (secBuf + BitVec.ofNat 64 dh1.length).toNat + (BitVec.ofNat 64 dh1.length).toNat ≤ 2 ^ 64 ∧
            dh1Buf.toNat + (BitVec.ofNat 64 dh1.length).toNat ≤ 2 ^ 64 := by
          rw [hdh1Len] at hdh1Bnd ⊢
          rw [show (BitVec.ofNat 64 32).toNat = 32 from rfl,
              show BitVec.ofNat 64 32 = 32#64 from rfl]
          exact ⟨by bv_omega, hdh1Bnd⟩
        dsimp only [secBuf] at hmc1_dst
        rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = 32#64 from rfl,
            show (32#64 : BitVec 64) = BitVec.ofNat 64 dh1.length by rw [hdh1Len]]
        sym_call hmc1
        have hs_mc1 := simdCsEq_trans_csp hs_dh1 ‹_›
        rw [hdh1Len]
        sym_steps to 0xbc
        refine reaches_forget_ptsTo dh1Buf 32 (by sep_frame; exact Entails.rfl) hdh1Len ?_
        have hdealloc := dealloc_no_refund_ok m dh1Buf 32
          (pa1 - mallocPhysCost 32) (sa1 - mallocSlotsCost 32) hpl hrt hm
        sym_call hdealloc
        have hs_d1 := simdCsEq_trans_csp hs_mc1 ‹_›
        sym_steps to 0x11c
        refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 0x20#64) 16
          (by sep_frame; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 0x30#64) 8
          (by sep_frame; exact Entails.rfl) (by simp) ?_
        refine reaches_merge_uninit' ((rb0.sp - 4944#64) + 0x20#64) 16 8 24 rfl
          (by rw [show ((rb0.sp - 4944#64) + 0x20#64) + BitVec.ofNat 64 16 =
                    (rb0.sp - 4944#64) + 0x30#64 by bv_omega]
              sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit' ((rb0.sp - 4944#64) + 0x20#64) 24 4808 4832 rfl
          (by rw [show ((rb0.sp - 4944#64) + 0x20#64) + BitVec.ofNat 64 24 =
                    (rb0.sp - 4944#64) + 56#64 by bv_omega]
              sep_frame; exact Entails.rfl) ?_
        have hmerge_sec :
            (ptsTo secBuf .full (List.replicate 32 0xff#8) ∗ ptsTo (secBuf + 32#64) .full dh1) ⊢
            ptsTo secBuf .full (List.replicate 32 0xff#8 ++ dh1) := by
          rw [ptsTo_append (addr := secBuf) (bs1 := List.replicate 32 0xff#8) (bs2 := dh1)
                (by rw [List.length_replicate, hdh1Len]; decide),
              List.length_replicate]
          exact Entails.rfl
        have hpack_rp1 :
            (IdentityKeyPairAt paramsPtr dqP ourIk ourIdSk ∗
              PublicKeyAt (paramsPtr + 0x40#64) dqP ourSpkKp.publicKey ∗
              PrivateKeyAt (paramsPtr + 0x60#64) dqP ourSpkKp.privateKey ∗
              PublicKeyAt (paramsPtr + 0x80#64) dqP theirIk.publicKey ∗
              PublicKeyAt (paramsPtr + 0xa0#64) dqP theirEk ∗
              KemKeyPairOwn m.Block (paramsPtr + 0xc0#64) dqP kpkPub kpkSec ∗
              ptsToU64 (paramsPtr + 0xe0#64) dqP ctBoxPtr ∗
              OptKeyPairAt (paramsPtr + 0xe8#64) dqP ourOpkKp ∗
              ptsToU8 (paramsPtr + 0x129#64) dqP (if selfSess then 1#8 else 0#8) ∗
              ptsTo (paramsPtr + 0x12a#64) dqP pad6) ⊢
            RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
              ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess := by
          rw [show paramsPtr + 0x60#64 = (paramsPtr + 0x40#64) + 32#64 by bv_omega]
          exact hpack_rp
        refine pqxdh_accept_dh2_stage (r11c := _) F kyberDecaps m rb0 sretPtr paramsPtr ctBoxPtr secBuf dqP dqCt
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
          (List.replicate 32 0xff#8 ++ dh1) ourOpkKp selfSess
          (pa1 - mallocPhysCost 32) (sa1 - mallocSlotsCost 32)
          physAvail slotsAvail pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed (pqxdhAcceptSubStack m)
          hpl hextCrypto hextSupp hrat hcore halloc_ctx hro hrt hm hca_sn hva_sn hfree_sn
          hsp0 hsp_bound hsretAl hsret104 hsecNe hsecBnd
          (by rw [List.length_append, List.length_replicate, hdh1Len])
          (by omega) (by omega) (by omega) (by omega)
          hcanonOk hdh1False
          (by sep_rw [hmerge_sec]; sep_rw [hpack_rp1]; sep_cancel)
          (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
          (by exact hs_d1) herr ?_
        intro r398 secBuf' pa' sa' dh4Part ctRest hsNe hsBnd hpa' hsa' hpaLe hsaLe hdh4Eq
          hct hctLen hpreOk hsp h0 h1 h8 h19 h25 h26 h27 h29 hs398
        exact hdecaps secBuf' pa' sa' dh4Part ctRest hsp_bound hsNe hsBnd
          (by omega) (by omega) hpa' hsa'
          (by cases ourOpkKp <;> exact hdh4Eq) hct hctLen hpreOk
          hsp h0 h1 h8 h19 h25 h26 h27 h29 hs398
  · -- `is_canonical(theirEk) == false`: `tbz w0, #0, +0xc4` IS taken!
    have hcanonFalse : publicKeyIsCanonicalPure theirEk = false :=
      Bool.eq_false_iff.mpr hcanonOk
    rw [hcanonFalse] at hx0_canon; simp only [Bool.false_eq_true, ↓reduceIte] at hx0_canon
    have hb0 := congrArg (fun v => v.getLsbD 0) hx0_canon; simp at hb0
    sym_branch hbr_tbz
    swap
    · simp [hb0] at hbr_tbz
    have hnotOk : pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = false := by
      unfold pqxdhBobPreDecapsOk; rw [hcanonFalse]; simp
    have heval : pqxdhAcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp =
        .error (.invalidMessage .preKey .decryptionFailed) := by
      unfold pqxdhAcceptEval; dsimp only; simp [hcanonFalse]
    refine Reaches.mono_post (acceptRetPost_of_err heval (herr hnotOk)) ?_
    apply pqxdh_accept_not_canonical_ok m rb0 sretPtr
      physAvail slotsAvail pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed (pqxdhAcceptSubStack m)
      hpl hrat hcodecs hrt hm halloc_sn hsp0 hsp_bound hsretAl hsret104
      malloc28_le_pqxdhAcceptNeed.1 malloc28_le_pqxdhAcceptNeed.2 hpa0 hsa0
      (R := RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs)
    · sep_rw [hpack_rp]; sep_cancel
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact hs_canon

/-! ## 2. Non-Terminating `SampleNttStuckPost` Lemmas (`¬ Kyber1024DecapsTerminates kpkSec`) -/

theorem pqxdh_accept_atom_stuck {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {heap : Nat → Nat → SepProp} {Rep : EdPointRep}
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl) (rb0 : MachineRegs)
    (sretPtr paramsPtr ctBoxPtr : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (physAvail slotsAvail cap : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx heap F Rep kyberDecaps)
    (hextSupp : ProtocolExtSupplement onExit pl ctx kyberDecaps)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hcanon : ∀ pkPtr dq pk,
      AbiCallOk onExit (pl.atomAddr publicKeyIsCanonicalAtom.id) ctx
        (publicKeyIsCanonicalSpec pkPtr dq pk))
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hcap : 4944 + pqxdhAcceptSubStack m ≤ cap)
    (hx8 : rb0.x8 = sretPtr) (hx0 : rb0.x0 = paramsPtr)
    (hsretAl : sretPtr.toNat % 8 = 0) (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (hpreOk : pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true)
    (hdiv : ¬ Kyber1024DecapsTerminates kpkSec)
    (hpa0 : pqxdhAcceptPhysNeed ≤ physAvail) (hsa0 : pqxdhAcceptSlotsNeed ≤ slotsAvail) :
    Reaches onExit (pl.atomAddr pqxdhAcceptAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗
        ptsToUninit sretPtr 104 ∗
        RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
        m.Heap physAvail slotsAvail)
      (SampleNttStuckPost pl) := by
  have hcode : ctx ⊢ CodeAtomLoaded pqxdhAcceptAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have v398 := hpl.no_veneers pqxdhAcceptAtom.id 0x398
  have hweaken_stk : StackBelow rb0.sp cap ⊢ StackBelow rb0.sp (4944 + pqxdhAcceptSubStack m) :=
    Carbon.stackBelow_shrink hcap
  refine Reaches.mono_pre ?_
    (pqxdh_accept_pre_decaps F kyberDecaps m rb0 sretPtr paramsPtr ctBoxPtr dqP dqCt
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
      physAvail slotsAvail hpl hextCrypto hextSupp hrat hcore halloc_ctx hcodecs hro hrt hm
      hcanon hsp0 hx8 hx0 hsretAl hsret104 hpa0 hsa0
      (fun hfalse => by rw [hpreOk] at hfalse; cases hfalse)
      (fun {r398} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx0_398 _ _ _ _ _ _ _ _ => ?_))
  · sep_rw [hweaken_stk]; sep_perm
  · dsimp only [RecipientParamsOwn, KemKeyPairOwn]
    sym_open_inv as ⟨_pad6, _, _, _, _, hkpkSec3168⟩
    have hr398_eq : r398 = { r398 with x0 := (rb0.sp - 4944#64) + 0x20#64 } := by
      cases r398; subst hx0_398; rfl
    rw [hr398_eq]; clear hr398_eq
    change Reaches onExit (pl.atomAddr pqxdhAcceptAtom.id + BitVec.ofNat 64 0x398) _ _
    refine step_atom_call26_enter (atom := pqxdhAcceptAtom) (off := 0x398)
      (r := { offset := 0x398, kind := .call26,
              target := .sym kyber1024DecapsulateSym false, addend := 0 })
      hcode (by atom_decide) rfl rfl rfl v398 (by atom_decide) (by decide) ?_
    have htb : pl.targetBase (.sym kyber1024DecapsulateSym false) =
        pl.symAddr kyber1024DecapsulateSym := rfl
    rw [htb]
    refine Reaches.mono_pre ?_
      (Reaches.refl_post onExit (pl.symAddr kyber1024DecapsulateSym) (SampleNttStuckPost pl))
    unfold SampleNttStuckPost
    refine Entails.trans ?_
      (sepExists_intro _
        { r398 with x0 := (rb0.sp - 4944#64) + 0x20#64,
                    x30 := (pl.atomAddr pqxdhAcceptAtom.id + 0x398#64) + 4#64 })
    refine Entails.trans ?_ (sepExists_intro _ Dfrac.full)
    refine Entails.trans ?_ (sepExists_intro _ kpkSec)
    refine Entails.trans ?_ (sepExists_intro _ Carbon.emp)
    refine pure_sepConj_intro_left (Or.inr (Or.inl ⟨rfl, hkpkSec3168, hdiv⟩)) ?_
    dsimp only
    sep_cancel

theorem pqxdh_accept_sym_stuck {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {heap : Nat → Nat → SepProp} {Rep : EdPointRep}
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl) (rb0 : MachineRegs)
    (sretPtr paramsPtr ctBoxPtr : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (physAvail slotsAvail cap : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx heap F Rep kyberDecaps)
    (hextSupp : ProtocolExtSupplement onExit pl ctx kyberDecaps)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hcanon : ∀ pkPtr dq pk,
      AbiCallOk onExit (pl.atomAddr publicKeyIsCanonicalAtom.id) ctx
        (publicKeyIsCanonicalSpec pkPtr dq pk))
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hcap : 4944 + pqxdhAcceptSubStack m ≤ cap)
    (hx8 : rb0.x8 = sretPtr) (hx0 : rb0.x0 = paramsPtr)
    (hsretAl : sretPtr.toNat % 8 = 0) (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (hpreOk : pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true)
    (hdiv : ¬ Kyber1024DecapsTerminates kpkSec)
    (hpa0 : pqxdhAcceptPhysNeed ≤ physAvail) (hsa0 : pqxdhAcceptSlotsNeed ≤ slotsAvail) :
    Reaches onExit (pl.symAddr pqxdhAcceptSym)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗
        ptsToUninit sretPtr 104 ∗
        RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
        m.Heap physAvail slotsAvail)
      (SampleNttStuckPost pl) := by
  rw [show pl.symAddr pqxdhAcceptSym = pl.atomAddr pqxdhAcceptAtom.id from hpl.sym_51]
  exact pqxdh_accept_atom_stuck F kyberDecaps m rb0 sretPtr paramsPtr ctBoxPtr dqP dqCt
    ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
    physAvail slotsAvail cap hpl hextCrypto hextSupp hrat hcore halloc_ctx hcodecs hro hrt hm
    hcanon hsp0 hcap hx8 hx0 hsretAl hsret104 hpreOk hdiv hpa0 hsa0

end LibsignalBinary.Proofs.Protocol.Pqxdh3e
