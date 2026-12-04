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
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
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
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.Top

/-!
# `<Pqxdh as Handshake>::accept` DH2 & DH3 Stages (`LibsignalBinary.Proofs.Protocol.Pqxdh3d`)

Proves the `dh3` (`+0x180..+0x29c`) and `dh2` (`+0x11c..+0x180`) X25519 key-agreement stages of
`<Pqxdh as Handshake>::accept` (`P122`), chaining into `Pqxdh3c.pqxdh_accept_dh4_stage` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.Pqxdh3d

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk Dfrac MachineRegs StackBelow SepProp SepPersistent
  Entails Reaches regsOwn ptsTo ptsToU8 ptsToU64 ptsToUninit
  ptsTo_append
  sepExists_intro
  emp_sepConj
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Common (fpInv recoverXEven edSmul)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpy_uninit_sym_ok memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.RFC7748 (x25519Ref)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey PrivateKey KeyPair IdentityKey
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.Top (runtime_satisfies)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolCoreCtx ProtocolMergedRoCtx
  ProtocolRatchetPqxdhCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustBoxSliceOwn PublicKeyAt PrivateKeyAt KeyPairAt IdentityKeyAt IdentityKeyPairAt KemKeyPairOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (EdPointRep ProtocolExtCrypto)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  publicKeyIsCanonicalPure ProtocolExtSupplement
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  CurveAgreementResultOwn privateKeyCalculateAgreementSpec_frameX16
  privateKeyCalculateAgreementSpec_frameX30 private_key_calculate_agreement_sym_ok
)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  OptKeyPairAt RecipientParamsOwn pqxdhBobPreDecapsOk pqxdhAcceptEval
)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (
  pqxdhAcceptAtom simdCsEq_trans_csp dealloc_no_refund_ok
)
open LibsignalBinary.Proofs.Protocol.Pqxdh3a (
  AcceptSavedRegs reaches_merge_uninit' pqxdh_accept_dh123_err_ok
)
open LibsignalBinary.Proofs.Protocol.Pqxdh3b (AcceptRetPost acceptRetPost_of_err)
open LibsignalBinary.Proofs.Protocol.Pqxdh3c (
  reaches_reclaim_sec_and_stk56 split_err_pad15 pqxdh_accept_dh4_stage
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  SimdCsEq pure_eq_emp ptsToU64_pair_eq reaches_forget_ptsTo
)

attribute [local irreducible] fpInv recoverXEven edSmul
attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  privateKeyCalculateAgreementSpec_frameX16 privateKeyCalculateAgreementSpec_frameX30

/-! ## 1. `dh3` (`+0x180 .. +0x29c`) & `dh2` (`+0x11c .. +0x180`) Stages -/

set_option maxHeartbeats 400000 in
theorem pqxdh_accept_dh3_stage {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp} {r180 : MachineRegs}
    {heap : Nat → Nat → SepProp} {Rep : EdPointRep}
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl) (rb0 : MachineRegs)
    (sretPtr paramsPtr ctBoxPtr secBuf : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs sec96 : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (pa sa physAvail slotsAvail physNeed slotsNeed subStack : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx heap F Rep kyberDecaps)
    (hextSupp : ProtocolExtSupplement onExit pl ctx kyberDecaps)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hca_sn : 4256 + m.mallocStackNeed ≤ subStack)
    (hva_sn : 160 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed) ≤ subStack)
    (hfree : m.freeStackNeed ≤ subStack)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4944 ≤ rb0.sp.toNat)
    (hsretAl : sretPtr.toNat % 8 = 0) (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (hsecNe : secBuf ≠ 0#64) (hsecBnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hsec96 : sec96.length = 96)
    (hp96 : 3 * mallocPhysCost 32 ≤ pa) (hs96 : 3 * mallocSlotsCost 32 ≤ sa)
    (hpa : physAvail - physNeed ≤ pa - 3 * mallocPhysCost 32)
    (hsa : slotsAvail - slotsNeed ≤ sa - 3 * mallocSlotsCost 32)
    (hcanonOk : publicKeyIsCanonicalPure theirEk = true)
    (hdh1Ok : ((x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList ==
        List.replicate 32 0#8) = false)
    (hdh2Ok : ((x25519Ref ourIdSk.bytes theirEk.bytes).toList ==
        List.replicate 32 0#8) = false)
    (hpre : P ⊢ ctx ∗ regsOwn r180 ∗ StackBelow (rb0.sp - 4944#64) subStack ∗
      ptsToUninit (rb0.sp - 4944#64) 8 ∗
      ptsTo ((rb0.sp - 4944#64) + 8#64) .full (leBytes64 192#64) ∗
      ptsTo ((rb0.sp - 4944#64) + 16#64) .full (leBytes64 secBuf) ∗
      ptsTo ((rb0.sp - 4944#64) + 24#64) .full (leBytes64 96#64) ∗
      ptsToUninit ((rb0.sp - 4944#64) + 32#64) 4832 ∗
      AcceptSavedRegs (rb0.sp - 4944#64) rb0 ∗
      ptsToUninit sretPtr 104 ∗
      ptsTo secBuf .full sec96 ∗
      ptsToUninit (secBuf + 96#64) 96 ∗
      m.Block secBuf 192 ∗
      RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
      RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
      m.Heap pa sa)
    (hr_sp : r180.sp = rb0.sp - 4944#64) (hr19 : r180.x19 = sretPtr)
    (hr20 : r180.x20 = paramsPtr) (hr21 : r180.x21 = secBuf) (hr22 : r180.x22 = 96#64)
    (hr29 : r180.x29 = (rb0.sp - 4944#64) + 4864#64)
    (hr25 : r180.x25 = rb0.x25) (hr26 : r180.x26 = rb0.x26) (hr27 : r180.x27 = rb0.x27)
    (hsimd : SimdCsEq rb0 r180)
    (herr : pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = false →
      ∀ pc', AcceptRetPost F kyberDecaps m rb0 sretPtr paramsPtr ctBoxPtr dqP dqCt
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
        physAvail slotsAvail physNeed slotsNeed subStack pc' ⊢ post pc')
    (hdecaps : ∀ {r398 : MachineRegs} (secBuf' : BitVec 64) (pa' sa' : Nat)
        (dh4Part ctRest : List (BitVec 8)),
      secBuf' ≠ 0#64 → secBuf'.toNat + 192 ≤ 2 ^ 64 →
      physAvail - physNeed ≤ pa' - mallocPhysCost 32 →
      slotsAvail - slotsNeed ≤ sa' - mallocSlotsCost 32 →
      pa - 2 * mallocPhysCost 32 ≤ pa' → sa - 2 * mallocSlotsCost 32 ≤ sa' →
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
      Reaches onExit (pl.atomAddr pqxdhAcceptAtom.id + 0x398#64)
        (ctx ∗ regsOwn r398 ∗ StackBelow (rb0.sp - 4944#64) subStack ∗
          ptsToUninit (rb0.sp - 4944#64) 8 ∗
          ptsTo ((rb0.sp - 4944#64) + 8#64) .full (leBytes64 192#64) ∗
          ptsTo ((rb0.sp - 4944#64) + 16#64) .full (leBytes64 secBuf') ∗
          ptsTo ((rb0.sp - 4944#64) + 24#64) .full
            (leBytes64 (BitVec.ofNat 64
              ((sec96 ++ (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList) ++ dh4Part).length)) ∗
          ptsTo ((rb0.sp - 4944#64) + 0x20#64) .full kpkSec ∗
          ptsTo ((rb0.sp - 4944#64) + 0xc80#64) .full ctRest ∗
          ptsToUninit ((rb0.sp - 4944#64) + 0x12a0#64) 96 ∗
          AcceptSavedRegs (rb0.sp - 4944#64) rb0 ∗
          ptsToUninit sretPtr 104 ∗
          ptsTo secBuf' .full
            ((sec96 ++ (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList) ++ dh4Part) ∗
          ptsToUninit (secBuf' + BitVec.ofNat 64
            ((sec96 ++ (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList) ++ dh4Part).length)
            (192 - ((sec96 ++ (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList) ++ dh4Part).length) ∗
          m.Block secBuf' 192 ∗
          RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
            ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
          RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
          m.Heap pa' sa')
        post) :
    Reaches onExit (pl.atomAddr pqxdhAcceptAtom.id + 0x180#64) P post := by
  refine Reaches.mono_pre hpre ?_
  have hcode : ctx ⊢ CodeAtomLoaded pqxdhAcceptAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have hsp_lt := rb0.sp.isLt
  have hr_eq : r180 =
      { r180 with sp := rb0.sp - 4944#64, x19 := sretPtr, x20 := paramsPtr,
                  x21 := secBuf, x22 := 96#64,
                  x25 := rb0.x25, x26 := rb0.x26, x27 := rb0.x27,
                  x29 := (rb0.sp - 4944#64) + 4864#64 } := by
    cases r180; subst hr_sp hr19 hr20 hr21 hr22 hr25 hr26 hr27 hr29; rfl
  rw [hr_eq]; clear hr_eq
  dsimp only [RecipientParamsOwn, KeyPairAt]
  sym_open_inv as ⟨pad6, hpBnd, hpad6, hspkBnd⟩
  have hsplit32 :
      ptsToUninit ((rb0.sp - 4944#64) + 32#64) 4832 =
        (ptsToUninit ((rb0.sp - 4944#64) + 0x20#64) 24 ∗
          ptsToUninit ((rb0.sp - 4944#64) + 56#64) 4808) := by
    rw [Carbon.ptsToUninit_add (addr := (rb0.sp - 4944#64) + 32#64) (m := 24) (n := 4808) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hsplit32, show (paramsPtr + 0x40#64) + 32#64 = paramsPtr + 0x60#64 by bv_omega]
  have v18c := hpl.no_veneers pqxdhAcceptAtom.id 0x18c
  have v280 := hpl.no_veneers pqxdhAcceptAtom.id 0x280
  have v298 := hpl.no_veneers pqxdhAcceptAtom.id 0x298
  have hpack_rp :
      (IdentityKeyPairAt paramsPtr dqP ourIk ourIdSk ∗
        PublicKeyAt (paramsPtr + 0x40#64) dqP ourSpkKp.publicKey ∗
        PrivateKeyAt (paramsPtr + 0x60#64) dqP ourSpkKp.privateKey ∗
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
    rw [pure_eq_emp ⟨hpBnd, hpad6⟩, emp_sepConj,
        pure_eq_emp hspkBnd, emp_sepConj,
        show (paramsPtr + 0x40#64) + 32#64 = paramsPtr + 0x60#64 by bv_omega]
    sep_frame
  sym_steps to 0x18c
  have hpure_ca3 :
      ((rb0.sp - 4944#64) + 0x20#64).toNat + 24 ≤ 2 ^ 64 ∧
      mallocPhysCost 32 ≤ pa ∧ mallocSlotsCost 32 ≤ sa :=
    ⟨by bv_omega, by omega, by omega⟩
  have hca3 := private_key_calculate_agreement_sym_ok m ((rb0.sp - 4944#64) + 0x20#64)
    (paramsPtr + 0x60#64) (paramsPtr + 0xa0#64) dqP dqP ourSpkKp.privateKey theirEk pa sa
    hpl (runtime_satisfies hpl.runtime) hextCrypto hcore hro hrt hm
    hextSupp.subtle_black_box_dalek_ok
  sym_call hca3
  have hs1 := simdCsEq_trans_csp hsimd ‹_›
  dsimp only [CurveAgreementResultOwn]
  set dh3 := (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList
  by_cases hdh3Zero : (dh3 == List.replicate 32 0#8) = true
  · -- `dh3 == 0`: falls through `b.ne +0x260` directly into `+0x1a0`!
    simp only [hdh3Zero, ↓reduceIte]
    sym_open_inv as ⟨pad15, hsret24, hpad15⟩
    sep_rw [split_err_pad15 (rb0.sp - 4944#64) pad15 hsret24 hpad15]
    sym_steps to 0x19c
    sym_branch hbr_ne1
    rw [ptsTo_append (addr := (rb0.sp - 4944#64) + 0x20#64)
          (bs1 := leBytes64 1#64)
          (bs2 := leBytes64 (word64OfBytesLE (3#8 :: pad15.take 7) 0))
          (by simp),
        show (leBytes64 1#64).length = 8 by simp,
        show ((rb0.sp - 4944#64) + 0x20#64) + 8#64 = (rb0.sp - 4944#64) + 40#64 by bv_omega,
        show (rb0.sp - 4944#64) + 0x20#64 = (rb0.sp - 4944#64) + 32#64 from rfl,
        show (rb0.sp - 4944#64) + 0x30#64 = (rb0.sp - 4944#64) + 48#64 from rfl]
    have hnotOk : pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = false := by
      unfold pqxdhBobPreDecapsOk; dsimp only [bne]
      rw [show ((x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList == List.replicate 32 0#8) = true from hdh3Zero]
      simp
    have heval : pqxdhAcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp =
        .error .invalidKeyAgreement := by
      unfold pqxdhAcceptEval; dsimp only
      simp only [hcanonOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        hdh1Ok, hdh2Ok, dh3, hdh3Zero]
    refine Reaches.mono_pre (by sep_rw [hpack_rp]; exact Entails.rfl) ?_
    refine reaches_reclaim_sec_and_stk56 (rb0.sp - 4944#64) secBuf sec96 96 96 96#64
      (leBytes64 1#64) (leBytes64 (word64OfBytesLE (3#8 :: pad15.take 7) 0)) (pad15.drop 7)
      hsec96 rfl (by simp) (by simp) (by simp [hpad15])
      (by sep_frame; exact Entails.rfl) ?_
    refine Reaches.mono_post (acceptRetPost_of_err heval (herr hnotOk)) ?_
    apply pqxdh_accept_dh123_err_ok m rb0 sretPtr secBuf (pad15.take 7)
      pa sa physAvail slotsAvail physNeed slotsNeed subStack
      hpl hrat hrt hm hfree hsp0 hsp_bound hsretAl hsret104 hsecNe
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
    · exact hs1
  · -- `dh3 != 0`: jumps to `+0x260`, copies `32`B into `secBuf + 96`, deallocs `dh3Buf`, reaches `+0x29c`
    have hdh3False : (dh3 == List.replicate 32 0#8) = false := Bool.eq_false_iff.mpr hdh3Zero
    have hdh3Len : dh3.length = 32 := (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList_length
    simp only [hdh3False, Bool.false_eq_true, ↓reduceIte]
    conv in RustBoxSliceOwn m.Block (((rb0.sp - 4944#64) + 0x20#64) + 8#64) _ _ =>
      unfold RustBoxSliceOwn
    sym_open_inv as ⟨dh3Buf, _hsret24, _hdh3Hdr, _hdh3Lt63, _hdh3Ne, hdh3Bnd⟩
    simp only [hdh3Len, show ¬(32 = 0) by decide, ↓reduceIte]
    sep_rw [ptsToU64_pair_eq ((rb0.sp - 4944#64) + 0x20#64) 0#64 dh3Buf]
    rw [show ((rb0.sp - 4944#64) + 0x20#64 + 8#64) + 8#64 = (rb0.sp - 4944#64) + 0x30#64 by bv_omega,
        Carbon.ptsToUninit_add (addr := secBuf + 96#64) (m := 32) (n := 64) (by decide),
        show (secBuf + 96#64) + 32#64 = secBuf + 128#64 by bv_omega]
    dsimp only [ptsToU64]
    sym_steps to 0x19c
    sym_branch hbr_ne1
    sym_steps to 0x26c
    sym_branch hbr_hi
    sym_branch hbr_z23
    sym_steps to 0x280
    have hmc3 : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full dh3) :=
      AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
        (memcpy_uninit_sym_ok .full dh3 hpl.runtime.sym_memcpy)
    have hpure_mc3 :
        (secBuf + 96#64).toNat + (BitVec.ofNat 64 dh3.length).toNat ≤ 2 ^ 64 ∧
        dh3Buf.toNat + (BitVec.ofNat 64 dh3.length).toNat ≤ 2 ^ 64 := by
      rw [hdh3Len] at hdh3Bnd ⊢
      rw [show (BitVec.ofNat 64 32).toNat = 32 from rfl]
      exact ⟨by bv_omega, hdh3Bnd⟩
    rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 dh3.length by rw [hdh3Len]]
    sym_call hmc3
    have hs2 := simdCsEq_trans_csp hs1 ‹_›
    rw [hdh3Len]
    sym_steps to 0x298
    refine reaches_forget_ptsTo dh3Buf 32 (by sep_frame; exact Entails.rfl) hdh3Len ?_
    have hdealloc := dealloc_no_refund_ok m dh3Buf 32
      (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) hpl hrt hm
    sym_call hdealloc
    have hs3 := simdCsEq_trans_csp hs2 ‹_›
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
        (ptsTo secBuf .full sec96 ∗ ptsTo (secBuf + 96#64) .full dh3) ⊢
        ptsTo secBuf .full (sec96 ++ dh3) := by
      rw [ptsTo_append (addr := secBuf) (bs1 := sec96) (bs2 := dh3)
            (by rw [hsec96, hdh3Len]; decide),
          hsec96]
      exact Entails.rfl
    refine pqxdh_accept_dh4_stage (r29c := _) F kyberDecaps m rb0 sretPtr paramsPtr ctBoxPtr secBuf dqP dqCt
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs (sec96 ++ dh3) ourOpkKp selfSess
      (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) physAvail slotsAvail physNeed slotsNeed subStack
      hpl hextCrypto hextSupp hrat hcore halloc_ctx hro hrt hm hca_sn hva_sn hfree
      hsp0 hsp_bound hsretAl hsret104 hsecNe hsecBnd
      (by rw [List.length_append, hsec96, hdh3Len]) (by omega) (by omega) (by omega) (by omega)
      hcanonOk hdh1Ok hdh2Ok hdh3False
      (by sep_rw [hmerge_sec]; sep_rw [hpack_rp]; sep_cancel)
      (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by exact hs3) herr ?_
    intro r398 secBuf' pa' sa' dh4Part ctRest hsNe hsBnd hpa' hsa' hpaLe hsaLe hdh4Eq
      hct hctLen hpreOk hsp h0 h1 h8 h19 h25 h26 h27 h29 hs398
    exact hdecaps secBuf' pa' sa' dh4Part ctRest hsNe hsBnd hpa' hsa'
      (by omega) (by omega) (by cases ourOpkKp <;> exact hdh4Eq)
      hct hctLen hpreOk hsp h0 h1 h8 h19 h25 h26 h27 h29 hs398

set_option maxHeartbeats 400000 in
theorem pqxdh_accept_dh2_stage {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp} {r11c : MachineRegs}
    {heap : Nat → Nat → SepProp} {Rep : EdPointRep}
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl) (rb0 : MachineRegs)
    (sretPtr paramsPtr ctBoxPtr secBuf : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs sec64 : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (pa sa physAvail slotsAvail physNeed slotsNeed subStack : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx heap F Rep kyberDecaps)
    (hextSupp : ProtocolExtSupplement onExit pl ctx kyberDecaps)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hca_sn : 4256 + m.mallocStackNeed ≤ subStack)
    (hva_sn : 160 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed) ≤ subStack)
    (hfree : m.freeStackNeed ≤ subStack)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4944 ≤ rb0.sp.toNat)
    (hsretAl : sretPtr.toNat % 8 = 0) (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (hsecNe : secBuf ≠ 0#64) (hsecBnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hsec64 : sec64.length = 64)
    (hp128 : 4 * mallocPhysCost 32 ≤ pa) (hs128 : 4 * mallocSlotsCost 32 ≤ sa)
    (hpa : physAvail - physNeed ≤ pa - 4 * mallocPhysCost 32)
    (hsa : slotsAvail - slotsNeed ≤ sa - 4 * mallocSlotsCost 32)
    (hcanonOk : publicKeyIsCanonicalPure theirEk = true)
    (hdh1Ok : ((x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList ==
        List.replicate 32 0#8) = false)
    (hpre : P ⊢ ctx ∗ regsOwn r11c ∗ StackBelow (rb0.sp - 4944#64) subStack ∗
      ptsToUninit (rb0.sp - 4944#64) 8 ∗
      ptsTo ((rb0.sp - 4944#64) + 8#64) .full (leBytes64 192#64) ∗
      ptsTo ((rb0.sp - 4944#64) + 16#64) .full (leBytes64 secBuf) ∗
      ptsTo ((rb0.sp - 4944#64) + 24#64) .full (leBytes64 64#64) ∗
      ptsToUninit ((rb0.sp - 4944#64) + 32#64) 4832 ∗
      AcceptSavedRegs (rb0.sp - 4944#64) rb0 ∗
      ptsToUninit sretPtr 104 ∗
      ptsTo secBuf .full sec64 ∗
      ptsToUninit (secBuf + 64#64) 128 ∗
      m.Block secBuf 192 ∗
      RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
      RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
      m.Heap pa sa)
    (hr_sp : r11c.sp = rb0.sp - 4944#64) (hr19 : r11c.x19 = sretPtr)
    (hr20 : r11c.x20 = paramsPtr) (hr21 : r11c.x21 = secBuf) (hr22 : r11c.x22 = 64#64)
    (hr29 : r11c.x29 = (rb0.sp - 4944#64) + 4864#64)
    (hr25 : r11c.x25 = rb0.x25) (hr26 : r11c.x26 = rb0.x26) (hr27 : r11c.x27 = rb0.x27)
    (hsimd : SimdCsEq rb0 r11c)
    (herr : pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = false →
      ∀ pc', AcceptRetPost F kyberDecaps m rb0 sretPtr paramsPtr ctBoxPtr dqP dqCt
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
        physAvail slotsAvail physNeed slotsNeed subStack pc' ⊢ post pc')
    (hdecaps : ∀ {r398 : MachineRegs} (secBuf' : BitVec 64) (pa' sa' : Nat)
        (dh4Part ctRest : List (BitVec 8)),
      secBuf' ≠ 0#64 → secBuf'.toNat + 192 ≤ 2 ^ 64 →
      physAvail - physNeed ≤ pa' - mallocPhysCost 32 →
      slotsAvail - slotsNeed ≤ sa' - mallocSlotsCost 32 →
      pa - 3 * mallocPhysCost 32 ≤ pa' → sa - 3 * mallocSlotsCost 32 ≤ sa' →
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
      let sec128 := (sec64 ++ (x25519Ref ourIdSk.bytes theirEk.bytes).toList) ++
        (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList
      Reaches onExit (pl.atomAddr pqxdhAcceptAtom.id + 0x398#64)
        (ctx ∗ regsOwn r398 ∗ StackBelow (rb0.sp - 4944#64) subStack ∗
          ptsToUninit (rb0.sp - 4944#64) 8 ∗
          ptsTo ((rb0.sp - 4944#64) + 8#64) .full (leBytes64 192#64) ∗
          ptsTo ((rb0.sp - 4944#64) + 16#64) .full (leBytes64 secBuf') ∗
          ptsTo ((rb0.sp - 4944#64) + 24#64) .full
            (leBytes64 (BitVec.ofNat 64 (sec128 ++ dh4Part).length)) ∗
          ptsTo ((rb0.sp - 4944#64) + 0x20#64) .full kpkSec ∗
          ptsTo ((rb0.sp - 4944#64) + 0xc80#64) .full ctRest ∗
          ptsToUninit ((rb0.sp - 4944#64) + 0x12a0#64) 96 ∗
          AcceptSavedRegs (rb0.sp - 4944#64) rb0 ∗
          ptsToUninit sretPtr 104 ∗
          ptsTo secBuf' .full (sec128 ++ dh4Part) ∗
          ptsToUninit (secBuf' + BitVec.ofNat 64 (sec128 ++ dh4Part).length)
            (192 - (sec128 ++ dh4Part).length) ∗
          m.Block secBuf' 192 ∗
          RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
            ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
          RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
          m.Heap pa' sa')
        post) :
    Reaches onExit (pl.atomAddr pqxdhAcceptAtom.id + 0x11c#64) P post := by
  refine Reaches.mono_pre hpre ?_
  have hcode : ctx ⊢ CodeAtomLoaded pqxdhAcceptAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have hsp_lt := rb0.sp.isLt
  have hr_eq : r11c =
      { r11c with sp := rb0.sp - 4944#64, x19 := sretPtr, x20 := paramsPtr,
                  x21 := secBuf, x22 := 64#64,
                  x25 := rb0.x25, x26 := rb0.x26, x27 := rb0.x27,
                  x29 := (rb0.sp - 4944#64) + 4864#64 } := by
    cases r11c; subst hr_sp hr19 hr20 hr21 hr22 hr25 hr26 hr27 hr29; rfl
  rw [hr_eq]; clear hr_eq
  dsimp only [RecipientParamsOwn, IdentityKeyPairAt]
  sym_open_inv as ⟨pad6, hpBnd, hpad6, hikpBnd⟩
  have hsplit32 :
      ptsToUninit ((rb0.sp - 4944#64) + 32#64) 4832 =
        (ptsToUninit ((rb0.sp - 4944#64) + 0x20#64) 24 ∗
          ptsToUninit ((rb0.sp - 4944#64) + 56#64) 4808) := by
    rw [Carbon.ptsToUninit_add (addr := (rb0.sp - 4944#64) + 32#64) (m := 24) (n := 4808) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hsplit32, show paramsPtr + 32#64 = paramsPtr + 0x20#64 from rfl]
  have v128 := hpl.no_veneers pqxdhAcceptAtom.id 0x128
  have v15c := hpl.no_veneers pqxdhAcceptAtom.id 0x15c
  have v174 := hpl.no_veneers pqxdhAcceptAtom.id 0x174
  have hpack_rp :
      (IdentityKeyAt paramsPtr dqP ourIk ∗
        PrivateKeyAt (paramsPtr + 0x20#64) dqP ourIdSk ∗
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
    dsimp only [RecipientParamsOwn, IdentityKeyPairAt]
    refine Entails.trans ?_ (sepExists_intro _ pad6)
    rw [pure_eq_emp ⟨hpBnd, hpad6⟩, emp_sepConj,
        pure_eq_emp hikpBnd, emp_sepConj,
        show paramsPtr + 32#64 = paramsPtr + 0x20#64 from rfl]
    sep_frame
  sym_steps to 0x128
  have hpure_ca2 :
      ((rb0.sp - 4944#64) + 0x20#64).toNat + 24 ≤ 2 ^ 64 ∧
      mallocPhysCost 32 ≤ pa ∧ mallocSlotsCost 32 ≤ sa :=
    ⟨by bv_omega, by omega, by omega⟩
  have hca2 := private_key_calculate_agreement_sym_ok m ((rb0.sp - 4944#64) + 0x20#64)
    (paramsPtr + 0x20#64) (paramsPtr + 0xa0#64) dqP dqP ourIdSk theirEk pa sa
    hpl (runtime_satisfies hpl.runtime) hextCrypto hcore hro hrt hm
    hextSupp.subtle_black_box_dalek_ok
  sym_call hca2
  have hs1 := simdCsEq_trans_csp hsimd ‹_›
  dsimp only [CurveAgreementResultOwn]
  set dh2 := (x25519Ref ourIdSk.bytes theirEk.bytes).toList
  by_cases hdh2Zero : (dh2 == List.replicate 32 0#8) = true
  · -- `dh2 == 0`: `b.eq +0x1a0` IS taken!
    simp only [hdh2Zero, ↓reduceIte]
    sym_open_inv as ⟨pad15, hsret24, hpad15⟩
    sep_rw [split_err_pad15 (rb0.sp - 4944#64) pad15 hsret24 hpad15]
    sym_steps to 0x138
    sym_branch hbr_eq1
    rw [ptsTo_append (addr := (rb0.sp - 4944#64) + 0x20#64)
          (bs1 := leBytes64 1#64)
          (bs2 := leBytes64 (word64OfBytesLE (3#8 :: pad15.take 7) 0))
          (by simp),
        show (leBytes64 1#64).length = 8 by simp,
        show ((rb0.sp - 4944#64) + 0x20#64) + 8#64 = (rb0.sp - 4944#64) + 40#64 by bv_omega,
        show (rb0.sp - 4944#64) + 0x20#64 = (rb0.sp - 4944#64) + 32#64 from rfl,
        show (rb0.sp - 4944#64) + 0x30#64 = (rb0.sp - 4944#64) + 48#64 from rfl]
    have hnotOk : pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = false := by
      unfold pqxdhBobPreDecapsOk; dsimp only [bne]
      rw [show ((x25519Ref ourIdSk.bytes theirEk.bytes).toList == List.replicate 32 0#8) = true from hdh2Zero]
      simp
    have heval : pqxdhAcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp =
        .error .invalidKeyAgreement := by
      unfold pqxdhAcceptEval; dsimp only
      simp only [hcanonOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        hdh1Ok, dh2, hdh2Zero]
    refine Reaches.mono_pre (by sep_rw [hpack_rp]; exact Entails.rfl) ?_
    refine reaches_reclaim_sec_and_stk56 (rb0.sp - 4944#64) secBuf sec64 64 128 64#64
      (leBytes64 1#64) (leBytes64 (word64OfBytesLE (3#8 :: pad15.take 7) 0)) (pad15.drop 7)
      hsec64 rfl (by simp) (by simp) (by simp [hpad15])
      (by sep_frame; exact Entails.rfl) ?_
    refine Reaches.mono_post (acceptRetPost_of_err heval (herr hnotOk)) ?_
    apply pqxdh_accept_dh123_err_ok m rb0 sretPtr secBuf (pad15.take 7)
      pa sa physAvail slotsAvail physNeed slotsNeed subStack
      hpl hrat hrt hm hfree hsp0 hsp_bound hsretAl hsret104 hsecNe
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
    · exact hs1
  · -- `dh2 != 0`: copies `32`B into `secBuf + 64`, deallocs `dh2Buf`, jumps to `+0x180` (`dh3`)!
    have hdh2False : (dh2 == List.replicate 32 0#8) = false := Bool.eq_false_iff.mpr hdh2Zero
    have hdh2Len : dh2.length = 32 := (x25519Ref ourIdSk.bytes theirEk.bytes).toList_length
    simp only [hdh2False, Bool.false_eq_true, ↓reduceIte]
    conv in RustBoxSliceOwn m.Block (((rb0.sp - 4944#64) + 0x20#64) + 8#64) _ _ =>
      unfold RustBoxSliceOwn
    sym_open_inv as ⟨dh2Buf, _hsret24, _hdh2Hdr, _hdh2Lt63, _hdh2Ne, hdh2Bnd⟩
    simp only [hdh2Len, show ¬(32 = 0) by decide, ↓reduceIte]
    sep_rw [ptsToU64_pair_eq ((rb0.sp - 4944#64) + 0x20#64) 0#64 dh2Buf]
    rw [show ((rb0.sp - 4944#64) + 0x20#64 + 8#64) + 8#64 = (rb0.sp - 4944#64) + 0x30#64 by bv_omega,
        Carbon.ptsToUninit_add (addr := secBuf + 64#64) (m := 32) (n := 96) (by decide),
        show (secBuf + 64#64) + 32#64 = secBuf + 96#64 by bv_omega]
    dsimp only [ptsToU64]
    sym_steps to 0x138
    sym_branch hbr_eq1
    sym_steps to 0x148
    sym_branch hbr_hi
    sym_branch hbr_z23
    sym_steps to 0x15c
    have hmc2 : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full dh2) :=
      AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
        (memcpy_uninit_sym_ok .full dh2 hpl.runtime.sym_memcpy)
    have hpure_mc2 :
        (secBuf + 64#64).toNat + (BitVec.ofNat 64 dh2.length).toNat ≤ 2 ^ 64 ∧
        dh2Buf.toNat + (BitVec.ofNat 64 dh2.length).toNat ≤ 2 ^ 64 := by
      rw [hdh2Len] at hdh2Bnd ⊢
      rw [show (BitVec.ofNat 64 32).toNat = 32 from rfl]
      exact ⟨by bv_omega, hdh2Bnd⟩
    rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 dh2.length by rw [hdh2Len]]
    sym_call hmc2
    have hs2 := simdCsEq_trans_csp hs1 ‹_›
    rw [hdh2Len]
    sym_steps to 0x174
    refine reaches_forget_ptsTo dh2Buf 32 (by sep_frame; exact Entails.rfl) hdh2Len ?_
    have hdealloc := dealloc_no_refund_ok m dh2Buf 32
      (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) hpl hrt hm
    sym_call hdealloc
    have hs3 := simdCsEq_trans_csp hs2 ‹_›
    sym_steps to 0x180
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
        (ptsTo secBuf .full sec64 ∗ ptsTo (secBuf + 64#64) .full dh2) ⊢
        ptsTo secBuf .full (sec64 ++ dh2) := by
      rw [ptsTo_append (addr := secBuf) (bs1 := sec64) (bs2 := dh2)
            (by rw [hsec64, hdh2Len]; decide),
          hsec64]
      exact Entails.rfl
    refine pqxdh_accept_dh3_stage (r180 := _) F kyberDecaps m rb0 sretPtr paramsPtr ctBoxPtr secBuf dqP dqCt
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs (sec64 ++ dh2) ourOpkKp selfSess
      (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) physAvail slotsAvail physNeed slotsNeed subStack
      hpl hextCrypto hextSupp hrat hcore halloc_ctx hro hrt hm hca_sn hva_sn hfree
      hsp0 hsp_bound hsretAl hsret104 hsecNe hsecBnd
      (by rw [List.length_append, hsec64, hdh2Len]) (by omega) (by omega) (by omega) (by omega)
      hcanonOk hdh1Ok hdh2False
      (by sep_rw [hmerge_sec]; sep_rw [hpack_rp]; sep_cancel)
      (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      (by exact hs3) herr ?_
    intro r398 secBuf' pa' sa' dh4Part ctRest hsNe hsBnd hpa' hsa' hpaLe hsaLe hdh4Eq
      hct hctLen hpreOk hsp h0 h1 h8 h19 h25 h26 h27 h29 hs398
    exact hdecaps secBuf' pa' sa' dh4Part ctRest hsNe hsBnd hpa' hsa'
      (by omega) (by omega) (by cases ourOpkKp <;> exact hdh4Eq)
      hct hctLen hpreOk hsp h0 h1 h8 h19 h25 h26 h27 h29 hs398

end LibsignalBinary.Proofs.Protocol.Pqxdh3d
