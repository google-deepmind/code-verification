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
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AllocGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DropGlue -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh3a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh3b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.Top

/-!
# `<Pqxdh as Handshake>::accept` Optional OPK `dh4` Stage (`LibsignalBinary.Proofs.Protocol.Pqxdh3c`)

Proves shared stack/buffer reclaim helpers and the optional `ourOpkKp` `dh4` stage
(`+0x29c..+0x31c`, chaining into `Pqxdh3b.pqxdh_accept_ct_stage`) of
`<Pqxdh as Handshake>::accept` (`P122`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.Pqxdh3c

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk Dfrac MachineRegs StackBelow SepProp SepPersistent
  Entails Reaches regsOwn ptsTo ptsToU8 ptsToU64 ptsToUninit
  ptsTo_append
  sepExists_intro
  sepConj_assoc emp_sepConj
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Common (fpInv recoverXEven edSmul)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.RFC7748 (x25519Ref)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey PrivateKey KeyPair IdentityKey SignalProtocolError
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
open LibsignalBinary.Proofs.Protocol.AllocGrow (
  RustVecU8CapOwn VecAppendBudgetOk vecAppendCapAfter vecAppendPhysAfter vecAppendSlotsAfter
  vecAppendElementsSpec_frameX16 vecAppendElementsSpec_frameX30 vec_append_elements_atom_ok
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
  AcceptSavedRegs reaches_merge_uninit'
)
open LibsignalBinary.Proofs.Protocol.Pqxdh3b (
  AcceptRetPost acceptRetPost_of_err pqxdh_accept_dh4_err_ok pqxdh_accept_ct_stage
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  SimdCsEq pure_eq_emp ptsToU64_pair_eq reaches_forget_ptsTo
)

attribute [local irreducible] fpInv recoverXEven edSmul
attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  privateKeyCalculateAgreementSpec_frameX16 privateKeyCalculateAgreementSpec_frameX30
  vecAppendElementsSpec_frameX16 vecAppendElementsSpec_frameX30

/-! ## 1. Shared Stack/Buffer Reclaim & `CurveAgreementResultOwn` Helpers -/

theorem reaches_reclaim_sec_and_stk56 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {post : BitVec 64 → SepProp}
    (sp0 secBuf : BitVec 64) (secPre : List (BitVec 8)) (n rem : Nat)
    (w24 : BitVec 64) (bs32 bs40 bs48 : List (BitVec 8))
    (hsec : secPre.length = n) (hrem : n + rem = 192)
    (h32 : bs32.length = 8) (h40 : bs40.length = 8) (h48 : bs48.length = 8)
    (hperm : P ⊢ (ptsTo (sp0 + 24#64) .full (leBytes64 w24) ∗
      ptsTo (sp0 + 32#64) .full bs32 ∗
      ptsTo (sp0 + 40#64) .full bs40 ∗
      ptsTo (sp0 + 48#64) .full bs48 ∗
      ptsToUninit (sp0 + 56#64) 4808 ∗
      ptsTo secBuf .full secPre ∗
      ptsToUninit (secBuf + BitVec.ofNat 64 n) rem) ∗ Frame)
    (hk : Reaches onExit pc (ptsToUninit (sp0 + 24#64) 4840 ∗ ptsToUninit secBuf 192 ∗ Frame) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  refine reaches_forget_ptsTo (sp0 + 24#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (sp0 + 32#64) 8 (by sep_frame; exact Entails.rfl) h32 ?_
  refine reaches_forget_ptsTo (sp0 + 40#64) 8 (by sep_frame; exact Entails.rfl) h40 ?_
  refine reaches_forget_ptsTo (sp0 + 48#64) 8 (by sep_frame; exact Entails.rfl) h48 ?_
  refine reaches_merge_uninit' (sp0 + 24#64) 8 8 16 rfl
    (by rw [show (sp0 + 24#64) + BitVec.ofNat 64 8 = sp0 + 32#64 by bv_omega]
        sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit' (sp0 + 24#64) 16 8 24 rfl
    (by rw [show (sp0 + 24#64) + BitVec.ofNat 64 16 = sp0 + 40#64 by bv_omega]
        sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit' (sp0 + 24#64) 24 8 32 rfl
    (by rw [show (sp0 + 24#64) + BitVec.ofNat 64 24 = sp0 + 48#64 by bv_omega]
        sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit' (sp0 + 24#64) 32 4808 4840 rfl
    (by rw [show (sp0 + 24#64) + BitVec.ofNat 64 32 = sp0 + 56#64 by bv_omega]
        sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo secBuf n (by sep_frame; exact Entails.rfl) hsec ?_
  refine reaches_merge_uninit' secBuf n rem 192 hrem
    (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by sep_perm) hk

theorem split_err_pad15 (sp0 : BitVec 64) (pad15 : List (BitVec 8))
    (_hsret24 : (sp0 + 0x20#64).toNat + 24 ≤ 2 ^ 64) (hpad15 : pad15.length = 15) :
    (ptsToU64 (sp0 + 0x20#64) .full 1#64 ∗
      ptsTo ((sp0 + 0x20#64) + 8#64) .full (3#8 :: pad15)) =
    (ptsTo (sp0 + 0x20#64) .full
        (leBytes64 1#64 ++ leBytes64 (word64OfBytesLE (3#8 :: pad15.take 7) 0)) ∗
      ptsTo (sp0 + 0x30#64) .full (pad15.drop 7)) := by
  have h15 : (3#8 :: pad15) = (3#8 :: pad15.take 7) ++ pad15.drop 7 := by
    rw [List.cons_append, List.take_append_drop]
  have ht7 : (3#8 :: pad15.take 7).length = 8 := by simp [hpad15]
  have hd7 : (pad15.drop 7).length = 8 := by simp [hpad15]
  have hle8 : 3#8 :: pad15.take 7 = leBytes64 (word64OfBytesLE (3#8 :: pad15.take 7) 0) := by
    rw [Carbon.Pure.leBytes64_word64OfBytesLE (xs := 3#8 :: pad15.take 7) (off := 0) (by omega),
        List.drop_zero, List.take_of_length_le (Nat.le_of_eq ht7)]
  dsimp only [ptsToU64]
  conv_lhs =>
    rw [h15, ptsTo_append (addr := (sp0 + 0x20#64) + 8#64)
          (bs1 := 3#8 :: pad15.take 7) (bs2 := pad15.drop 7)
          (by rw [ht7, hd7]; decide),
        ht7,
        show ((sp0 + 0x20#64) + 8#64) + 8#64 = sp0 + 0x30#64 by bv_omega,
        hle8]
  conv_rhs =>
    rw [ptsTo_append (addr := sp0 + 0x20#64) (bs1 := leBytes64 1#64)
          (bs2 := leBytes64 (word64OfBytesLE (3#8 :: pad15.take 7) 0))
          (by simp),
        show (leBytes64 1#64).length = 8 by simp]
  simp only [sepConj_assoc]

/-! ## 2. Optional `ourOpkKp` `dh4` Stage (`+0x29c .. +0x398`) -/

set_option maxHeartbeats 400000 in
theorem pqxdh_accept_dh4_stage {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp} {r29c : MachineRegs}
    {heap : Nat → Nat → SepProp} {Rep : EdPointRep}
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl) (rb0 : MachineRegs)
    (sretPtr paramsPtr ctBoxPtr secBuf : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs sec128 : List (BitVec 8))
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
    (hsec128 : sec128.length = 128)
    (hp64 : 2 * mallocPhysCost 32 ≤ pa) (hs64 : 2 * mallocSlotsCost 32 ≤ sa)
    (hpa : physAvail - physNeed ≤ pa - 2 * mallocPhysCost 32)
    (hsa : slotsAvail - slotsNeed ≤ sa - 2 * mallocSlotsCost 32)
    (hcanonOk : publicKeyIsCanonicalPure theirEk = true)
    (hdh1Ok : ((x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList ==
        List.replicate 32 0#8) = false)
    (hdh2Ok : ((x25519Ref ourIdSk.bytes theirEk.bytes).toList ==
        List.replicate 32 0#8) = false)
    (hdh3Ok : ((x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList ==
        List.replicate 32 0#8) = false)
    (hpre : P ⊢ ctx ∗ regsOwn r29c ∗ StackBelow (rb0.sp - 4944#64) subStack ∗
      ptsToUninit (rb0.sp - 4944#64) 8 ∗
      ptsTo ((rb0.sp - 4944#64) + 8#64) .full (leBytes64 192#64) ∗
      ptsTo ((rb0.sp - 4944#64) + 16#64) .full (leBytes64 secBuf) ∗
      ptsTo ((rb0.sp - 4944#64) + 24#64) .full (leBytes64 128#64) ∗
      ptsToUninit ((rb0.sp - 4944#64) + 32#64) 4832 ∗
      AcceptSavedRegs (rb0.sp - 4944#64) rb0 ∗
      ptsToUninit sretPtr 104 ∗
      ptsTo secBuf .full sec128 ∗
      ptsToUninit (secBuf + 128#64) 64 ∗
      m.Block secBuf 192 ∗
      RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
      RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
      m.Heap pa sa)
    (hr_sp : r29c.sp = rb0.sp - 4944#64) (hr19 : r29c.x19 = sretPtr)
    (hr20 : r29c.x20 = paramsPtr) (hr29 : r29c.x29 = (rb0.sp - 4944#64) + 4864#64)
    (hr25 : r29c.x25 = rb0.x25) (hr26 : r29c.x26 = rb0.x26) (hr27 : r29c.x27 = rb0.x27)
    (hsimd : SimdCsEq rb0 r29c)
    (herr : pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = false →
      ∀ pc', AcceptRetPost F kyberDecaps m rb0 sretPtr paramsPtr ctBoxPtr dqP dqCt
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
        physAvail slotsAvail physNeed slotsNeed subStack pc' ⊢ post pc')
    (hdecaps : ∀ {r398 : MachineRegs} (secBuf' : BitVec 64) (pa' sa' : Nat)
        (dh4Part ctRest : List (BitVec 8)),
      secBuf' ≠ 0#64 → secBuf'.toNat + 192 ≤ 2 ^ 64 →
      physAvail - physNeed ≤ pa' - mallocPhysCost 32 →
      slotsAvail - slotsNeed ≤ sa' - mallocSlotsCost 32 →
      pa - mallocPhysCost 32 ≤ pa' → sa - mallocSlotsCost 32 ≤ sa' →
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
    Reaches onExit (pl.atomAddr pqxdhAcceptAtom.id + 0x29c#64) P post := by
  refine Reaches.mono_pre hpre ?_
  have hcode : ctx ⊢ CodeAtomLoaded pqxdhAcceptAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have hsp_lt := rb0.sp.isLt
  have hr_eq : r29c =
      { r29c with sp := rb0.sp - 4944#64, x19 := sretPtr, x20 := paramsPtr,
                  x25 := rb0.x25, x26 := rb0.x26, x27 := rb0.x27,
                  x29 := (rb0.sp - 4944#64) + 4864#64 } := by
    cases r29c; subst hr_sp hr19 hr20 hr25 hr26 hr27 hr29; rfl
  rw [hr_eq]; clear hr_eq
  dsimp only [RecipientParamsOwn]
  sym_open_inv as ⟨pad6, hpBnd, hpad6⟩
  rcases ourOpkKp with _ | opkKp
  · -- `ourOpkKp = none`: `[paramsPtr + 0xe8] = 0#8` -> jumps straight to `+0x31c`
    dsimp only [OptKeyPairAt, ptsToU8]
    sym_open_inv as ⟨tail64, hopkBnd, htail64⟩
    sym_steps to 0x2a4
    sym_branch hbr_opk
    sym_steps to 0x31c
    have hpack_rp :
        (IdentityKeyPairAt paramsPtr dqP ourIk ourIdSk ∗
          KeyPairAt (paramsPtr + 0x40#64) dqP ourSpkKp ∗
          IdentityKeyAt (paramsPtr + 0x80#64) dqP theirIk ∗
          PublicKeyAt (paramsPtr + 0xa0#64) dqP theirEk ∗
          KemKeyPairOwn m.Block (paramsPtr + 0xc0#64) dqP kpkPub kpkSec ∗
          ptsToU64 (paramsPtr + 0xe0#64) dqP ctBoxPtr ∗
          ptsTo (paramsPtr + 0xe8#64) dqP [0#8] ∗
          ptsTo ((paramsPtr + 0xe8#64) + 1#64) dqP tail64 ∗
          ptsToU8 (paramsPtr + 0x129#64) dqP (if selfSess then 1#8 else 0#8) ∗
          ptsTo (paramsPtr + 0x12a#64) dqP pad6) ⊢
        RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec none selfSess := by
      dsimp only [RecipientParamsOwn, OptKeyPairAt, ptsToU8]
      refine Entails.trans ?_ (sepExists_intro _ pad6)
      rw [pure_eq_emp ⟨hpBnd, hpad6⟩, emp_sepConj]
      have hopk :
          (ptsTo (paramsPtr + 0xe8#64) dqP [0#8] ∗
            ptsTo ((paramsPtr + 0xe8#64) + 1#64) dqP tail64) ⊢
          ∃ₛ t64 : List (BitVec 8),
            ⌜(paramsPtr + 0xe8#64).toNat + 65 ≤ 2 ^ 64 ∧ t64.length = 64⌝ ∗
            ptsTo (paramsPtr + 0xe8#64) dqP [0#8] ∗
            ptsTo ((paramsPtr + 0xe8#64) + 1#64) dqP t64 := by
        refine Entails.trans ?_ (sepExists_intro _ tail64)
        rw [pure_eq_emp ⟨hopkBnd, htail64⟩, emp_sepConj]; sep_frame
      sep_rw [hopk]; sep_frame
    apply pqxdh_accept_ct_stage F kyberDecaps m rb0 sretPtr paramsPtr ctBoxPtr secBuf dqP dqCt
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs [] sec128 none selfSess
      pa sa physAvail slotsAvail physNeed slotsNeed subStack
      hpl hrat hrt hm hfree hsp0 hsp_bound hsretAl hsret104 hsecNe hsecBnd
      (by omega) (by omega) (by omega) hcanonOk hdh1Ok hdh2Ok hdh3Ok rfl rfl
    · rw [hsec128]; sep_rw [hpack_rp]; sep_cancel
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact hsimd
    · exact herr
    · intro r398 ctRest hct hctLen hpreOk hsp h0 h1 h8 h19 h25 h26 h27 h29 hs398
      simpa only [List.append_nil] using
        hdecaps secBuf pa sa [] ctRest hsecNe hsecBnd (by omega) (by omega)
          (by omega) (by omega) rfl hct hctLen hpreOk hsp h0 h1 h8 h19 h25 h26 h27 h29 hs398
  · -- `ourOpkKp = some opkKp`: `[paramsPtr + 0xe8] = 1#8` -> runs `dh4` + `append_elements`
    dsimp only [OptKeyPairAt, ptsToU8]
    sym_open_inv as ⟨hopkBnd⟩
    conv in KeyPairAt ((paramsPtr + 0xe8#64) + 1#64) _ _ => unfold KeyPairAt
    sym_open_inv as ⟨hopkKpBnd⟩
    have hsplit32 :
        ptsToUninit ((rb0.sp - 4944#64) + 32#64) 4832 =
          (ptsToUninit ((rb0.sp - 4944#64) + 0x20#64) 24 ∗
            ptsToUninit ((rb0.sp - 4944#64) + 56#64) 4808) := by
      rw [Carbon.ptsToUninit_add (addr := (rb0.sp - 4944#64) + 32#64) (m := 24) (n := 4808) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [hsplit32, show ((paramsPtr + 0xe8#64) + 1#64) + 32#64 = paramsPtr + 0x109#64 by bv_omega]
    have v2c8 := hpl.no_veneers pqxdhAcceptAtom.id 0x2c8
    have v304 := hpl.no_veneers pqxdhAcceptAtom.id 0x304
    have v318 := hpl.no_veneers pqxdhAcceptAtom.id 0x318
    have hpack_rp :
        (IdentityKeyPairAt paramsPtr dqP ourIk ourIdSk ∗
          KeyPairAt (paramsPtr + 0x40#64) dqP ourSpkKp ∗
          IdentityKeyAt (paramsPtr + 0x80#64) dqP theirIk ∗
          PublicKeyAt (paramsPtr + 0xa0#64) dqP theirEk ∗
          KemKeyPairOwn m.Block (paramsPtr + 0xc0#64) dqP kpkPub kpkSec ∗
          ptsToU64 (paramsPtr + 0xe0#64) dqP ctBoxPtr ∗
          ptsTo (paramsPtr + 0xe8#64) dqP [1#8] ∗
          PublicKeyAt ((paramsPtr + 0xe8#64) + 1#64) dqP opkKp.publicKey ∗
          PrivateKeyAt (paramsPtr + 0x109#64) dqP opkKp.privateKey ∗
          ptsTo (paramsPtr + 0x129#64) dqP [if selfSess then 1#8 else 0#8] ∗
          ptsTo (paramsPtr + 0x12a#64) dqP pad6) ⊢
        RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec (some opkKp) selfSess := by
      dsimp only [RecipientParamsOwn, OptKeyPairAt, ptsToU8]
      conv in KeyPairAt ((paramsPtr + 0xe8#64) + 1#64) _ _ => unfold KeyPairAt
      refine Entails.trans ?_ (sepExists_intro _ pad6)
      rw [pure_eq_emp ⟨hpBnd, hpad6⟩, emp_sepConj,
          pure_eq_emp hopkBnd, emp_sepConj,
          pure_eq_emp hopkKpBnd, emp_sepConj,
          show ((paramsPtr + 0xe8#64) + 1#64) + 32#64 = paramsPtr + 0x109#64 by bv_omega]
      sep_frame
    sym_steps to 0x2a4
    sym_branch hbr_opk
    sym_steps to 0x2c8
    have hpure_ca4 :
        ((rb0.sp - 4944#64) + 0x20#64).toNat + 24 ≤ 2 ^ 64 ∧
        mallocPhysCost 32 ≤ pa ∧ mallocSlotsCost 32 ≤ sa :=
      ⟨by bv_omega, by omega, by omega⟩
    have hca4 := private_key_calculate_agreement_sym_ok m ((rb0.sp - 4944#64) + 0x20#64)
      (paramsPtr + 0x109#64) (paramsPtr + 0xa0#64) dqP dqP opkKp.privateKey theirEk pa sa
      hpl (runtime_satisfies hpl.runtime) hextCrypto hcore hro hrt hm
      hextSupp.subtle_black_box_dalek_ok
    sym_call hca4
    have hs1 := simdCsEq_trans_csp hsimd ‹_›
    dsimp only [CurveAgreementResultOwn]
    set dh4 := (x25519Ref opkKp.privateKey.bytes theirEk.bytes).toList
    by_cases hdh4Zero : (dh4 == List.replicate 32 0#8) = true
    · -- `dh4 == 0`: error path `+0x2d8`
      simp only [hdh4Zero, ↓reduceIte]
      sym_open_inv as ⟨pad15, _hsret24, hpad15⟩
      have ht7 : (3#8 :: pad15.take 7).length = 8 := by simp [hpad15]
      have hd7 : (pad15.drop 7).length = 8 := by simp [hpad15]
      have hpad16 : (3#8 :: pad15) =
          leBytes64 (word64OfBytesLE (3#8 :: pad15.take 7) 0) ++
          leBytes64 (word64OfBytesLE (pad15.drop 7) 0) := by
        rw [Carbon.Pure.leBytes64_word64OfBytesLE (xs := 3#8 :: pad15.take 7) (off := 0) (by omega),
            Carbon.Pure.leBytes64_word64OfBytesLE (xs := pad15.drop 7) (off := 0) (by omega),
            List.drop_zero, List.drop_zero,
            List.take_of_length_le (Nat.le_of_eq ht7),
            List.take_of_length_le (Nat.le_of_eq hd7),
            List.cons_append, List.take_append_drop]
      dsimp only [ptsToU64]
      rw [hpad16, show ((rb0.sp - 4944#64) + 0x20#64) + 8#64 = (rb0.sp - 4944#64) + 0x28#64 by bv_omega]
      sym_steps to 0x2d4
      sym_branch hbr_tbz
      rw [ptsTo_append (addr := (rb0.sp - 4944#64) + 0x28#64)
            (bs1 := leBytes64 (word64OfBytesLE (3#8 :: pad15.take 7) 0))
            (bs2 := leBytes64 (word64OfBytesLE (pad15.drop 7) 0))
            (by simp),
          show (leBytes64 (word64OfBytesLE (3#8 :: pad15.take 7) 0)).length = 8 by simp,
          show ((rb0.sp - 4944#64) + 0x28#64) + 8#64 = (rb0.sp - 4944#64) + 48#64 by bv_omega,
          show (rb0.sp - 4944#64) + 0x20#64 = (rb0.sp - 4944#64) + 32#64 from rfl,
          show (rb0.sp - 4944#64) + 0x28#64 = (rb0.sp - 4944#64) + 40#64 from rfl]
      have hnotOk : pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs (some opkKp) = false := by
        unfold pqxdhBobPreDecapsOk; dsimp only [bne]; rw [show ((x25519Ref opkKp.privateKey.bytes theirEk.bytes).toList == List.replicate 32 0#8) = true from hdh4Zero]; simp
      have heval : pqxdhAcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs (some opkKp) =
          .error .invalidKeyAgreement := by
        unfold pqxdhAcceptEval; dsimp only
        simp only [hcanonOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          hdh1Ok, hdh2Ok, hdh3Ok, dh4, hdh4Zero]
      refine Reaches.mono_pre (by sep_rw [hpack_rp]; exact Entails.rfl) ?_
      refine reaches_reclaim_sec_and_stk56 (rb0.sp - 4944#64) secBuf sec128 128 64 128#64
        (leBytes64 1#64) (leBytes64 (word64OfBytesLE (3#8 :: pad15.take 7) 0))
        (leBytes64 (word64OfBytesLE (pad15.drop 7) 0))
        hsec128 rfl (by simp) (by simp) (by simp)
        (by sep_frame; exact Entails.rfl) ?_
      refine Reaches.mono_post (acceptRetPost_of_err heval (herr hnotOk)) ?_
      apply pqxdh_accept_dh4_err_ok m rb0 sretPtr secBuf (pad15.take 7)
        pa sa physAvail slotsAvail physNeed slotsNeed subStack
        hpl hrat hrt hm hfree hsp0 hsp_bound hsretAl hsret104 hsecNe
        (by simp [hpad15]) (by omega) (by omega)
        (R := RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec (some opkKp) selfSess ∗
          RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs)
      · sep_cancel
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact hs1
    · -- `dh4 != 0`: append `dh4` (`32`B) to `secBuf` via `vec_append_elements_atom_ok`, dealloc `dh4Buf`
      have hdh4False : (dh4 == List.replicate 32 0#8) = false := Bool.eq_false_iff.mpr hdh4Zero
      have hdh4Bne : (dh4 != List.replicate 32 0#8) = true := by
        dsimp only [bne]; rw [hdh4False]; rfl
      have hdh4Len : dh4.length = 32 := (x25519Ref opkKp.privateKey.bytes theirEk.bytes).toList_length
      simp only [hdh4False, Bool.false_eq_true, ↓reduceIte]
      conv in RustBoxSliceOwn m.Block (((rb0.sp - 4944#64) + 0x20#64) + 8#64) _ _ =>
        unfold RustBoxSliceOwn
      sym_open_inv as ⟨dh4Buf, _hsret24, _hdh4Hdr, _hdh4Lt63, _hdh4Ne, hdh4Bnd⟩
      simp only [hdh4Len, show ¬(32 = 0) by decide, ↓reduceIte]
      rw [show ((rb0.sp - 4944#64) + 0x20#64) + 8#64 = (rb0.sp - 4944#64) + 0x28#64 by bv_omega]
      sep_rw [ptsToU64_pair_eq ((rb0.sp - 4944#64) + 0x28#64) dh4Buf (BitVec.ofNat 64 32)]
      dsimp only [ptsToU64]
      sym_steps to 0x2d4
      sym_branch hbr_tbz
      sym_steps to 0x304
      have hpack_vec :
          (ptsTo ((rb0.sp - 4944#64) + 8#64) .full (leBytes64 192#64) ∗
            ptsTo ((rb0.sp - 4944#64) + 16#64) .full (leBytes64 secBuf) ∗
            ptsTo ((rb0.sp - 4944#64) + 24#64) .full (leBytes64 128#64) ∗
            ptsTo secBuf .full sec128 ∗
            ptsToUninit (secBuf + 128#64) 64 ∗
            m.Block secBuf 192) ⊢
          RustVecU8CapOwn m.Block ((rb0.sp - 4944#64) + 8#64) .full 192 sec128 := by
        dsimp only [RustVecU8CapOwn, ptsToU64]
        refine Entails.trans ?_ (sepExists_intro _ secBuf)
        simp only [hsec128, show ¬(192 = 0) by decide, ↓reduceIte,
          BitVec.add_assoc, BitVec.reduceAdd]
        rw [pure_eq_emp ⟨by bv_omega, by decide, by decide, hsecNe, hsecBnd⟩, emp_sepConj]
        sep_frame
      sep_rw [hpack_vec]
      have hva := vec_append_elements_atom_ok m ((rb0.sp - 4944#64) + 8#64) dh4Buf .full 192
        sec128 dh4 (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) hpl halloc_ctx hrt hm
      have hpure_va :
          dh4.length < 2 ^ 63 ∧ dh4Buf.toNat + dh4.length ≤ 2 ^ 64 ∧
          VecAppendBudgetOk 192 sec128.length dh4.length
            (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) := by
        rw [hdh4Len] at hdh4Bnd ⊢
        rw [hsec128]
        exact ⟨by decide, hdh4Bnd, trivial⟩
      rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 dh4.length by rw [hdh4Len]]
      sym_call hva
      have hs2 := simdCsEq_trans_csp hs1 ‹_›
      rw [hdh4Len, hsec128]
      dsimp only [vecAppendCapAfter, vecAppendPhysAfter, vecAppendSlotsAfter]
      simp only [show 128 + 32 ≤ 192 by decide, ↓reduceIte]
      sym_branch hbr_z21
      sym_steps to 0x318
      refine reaches_forget_ptsTo dh4Buf 32 (by sep_frame; exact Entails.rfl) hdh4Len ?_
      have hdealloc := dealloc_no_refund_ok m dh4Buf 32
        (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) hpl hrt hm
      sym_call hdealloc
      have hs3 := simdCsEq_trans_csp hs2 ‹_›
      refine Reaches.mono_pre (by sep_rw [hpack_rp]; exact Entails.rfl) ?_
      conv in RustVecU8CapOwn m.Block ((rb0.sp - 4944#64) + 8#64) _ _ _ =>
        dsimp only [RustVecU8CapOwn, ptsToU64]
      sym_open_inv as ⟨secBuf', _, _, _, hsecNe', hsecBnd'⟩
      simp only [show ¬(192 = 0) by decide, ↓reduceIte,
        List.length_append, hsec128, hdh4Len,
        BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 0x20#64) 8
        (by sep_frame; exact Entails.rfl) (by simp) ?_
      refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 0x28#64) 16
        (by sep_frame; exact Entails.rfl) (by simp) ?_
      refine reaches_merge_uninit' ((rb0.sp - 4944#64) + 0x20#64) 8 16 24 rfl
        (by rw [show ((rb0.sp - 4944#64) + 0x20#64) + BitVec.ofNat 64 8 =
                  (rb0.sp - 4944#64) + 0x28#64 by bv_omega]
            sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit' ((rb0.sp - 4944#64) + 0x20#64) 24 4808 4832 rfl
        (by rw [show ((rb0.sp - 4944#64) + 0x20#64) + BitVec.ofNat 64 24 =
                  (rb0.sp - 4944#64) + 56#64 by bv_omega]
            sep_frame; exact Entails.rfl) ?_
      have hdh4Match :
          (let dh4_1 := (x25519Ref opkKp.privateKey.bytes theirEk.bytes).toList
           if dh4_1 == List.replicate 32 0#8 then Except.error SignalProtocolError.invalidKeyAgreement
           else Except.ok dh4_1) = .ok dh4 := by
        dsimp only
        change (if dh4 == List.replicate 32 0#8 then
          Except.error SignalProtocolError.invalidKeyAgreement else Except.ok dh4) = Except.ok dh4
        rw [hdh4False]; rfl
      apply pqxdh_accept_ct_stage F kyberDecaps m rb0 sretPtr paramsPtr ctBoxPtr secBuf' dqP dqCt
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs dh4 (sec128 ++ dh4)
        (some opkKp) selfSess
        (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) physAvail slotsAvail physNeed slotsNeed subStack
        hpl hrat hrt hm hfree hsp0 hsp_bound hsretAl hsret104 hsecNe' hsecBnd'
        (by rw [List.length_append, hsec128, hdh4Len]) (by omega) (by omega)
        hcanonOk hdh1Ok hdh2Ok hdh3Ok hdh4Match hdh4Bne
      · rw [List.length_append, hsec128, hdh4Len]; sep_cancel
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact hs3
      · exact herr
      · intro r398 ctRest hct hctLen hpreOk hsp h0 h1 h8 h19 h25 h26 h27 h29 hs398
        exact hdecaps secBuf' (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) dh4 ctRest
          hsecNe' hsecBnd' (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _) rfl
          hct hctLen hpreOk hsp h0 h1 h8 h19 h25 h26 h27 h29 hs398

end LibsignalBinary.Proofs.Protocol.Pqxdh3c
