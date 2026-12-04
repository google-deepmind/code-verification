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
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh3a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh3b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh3e -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.CryptoHkdf1
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.Pqxdh3f

/-!
# `P122` `<Pqxdh as Handshake>::accept` Complete Verification (`LibsignalBinary.Proofs.Protocol.Pqxdh3`)

Proves the post-decapsulation ML-KEM/HKDF-extract stage (`+0x398..+0x420`, chaining into
`Pqxdh3f.pqxdh_accept_post_extract_ok`), the complete terminating `AbiCallOk` theorems
(`pqxdh_accept_atom_ok`, `pqxdh_accept_sym_ok`) matching `Pqxdh2.pqxdhAcceptSpec`, and re-exports
the `SampleNttStuckPost` non-termination theorems (`pqxdh_accept_atom_stuck`,
`pqxdh_accept_sym_stuck`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.Pqxdh3

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk Dfrac MachineRegs StackBelow SepProp SepPersistent
  Entails Reaches regsOwn ptsTo ptsToUninit ptsTo_append
  pure_sepConj_elim_left pure_sepConj_intro_left sepConj_assoc emp_sepConj
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Common (fpInv recoverXEven edSmul)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (
  memcpyUninitSpec memcpy_uninit_sym_ok memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memsetUninitSpec memsetUninitSpec_frameX16 memsetUninitSpec_frameX30
)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open CryptoGames.RFC7748 (x25519Ref)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey KeyPair IdentityKey)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolCoreCtx ProtocolCryptoCtx
  ProtocolMergedRoCtx ProtocolCodecsCtx ProtocolRatchetPqxdhCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustBoxSliceOwn KemKeyPairOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (EdPointRep ProtocolExtCrypto)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  publicKeyIsCanonicalAtom publicKeyIsCanonicalSpec
  kyberDecapsTermCallSpec kyberDecapsTermCallSpec_frameX16 kyberDecapsTermCallSpec_frameX30
  ProtocolExtSupplement
)
open LibsignalBinary.Proofs.Protocol.CryptoHkdf1 (
  HkdfSaltMem HkdfSaltRegs hkdfExtractSpec hkdfExtractSpec_frameX16 hkdfExtractSpec_frameX30
  hkdf_extract_atom_ok
)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  pqxdhAcceptSym RecipientParamsOwn pqxdhBobPreDecapsOk
)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (
  pqxdhAcceptAtom pqxdhAcceptSpec simdCsEq_trans_csp dealloc_no_refund_ok
  leBytes128_pair_of_len32
)
open LibsignalBinary.Proofs.Protocol.Pqxdh3a (
  pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed pqxdhAcceptSubStack
  AcceptSavedRegs reaches_merge_uninit'
)
open LibsignalBinary.Proofs.Protocol.Pqxdh3b (AcceptRetPost)
open LibsignalBinary.Proofs.Protocol.Pqxdh3e (
  pqxdh_accept_pre_decaps pqxdh_accept_atom_stuck pqxdh_accept_sym_stuck
)
open LibsignalBinary.Proofs.Protocol.Pqxdh3f (pqxdh_accept_post_extract_ok)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  SimdCsEq pure_eq_emp
  reaches_contradict_false reaches_forget_ptsTo reaches_strip_alloc_pure
)

export LibsignalBinary.Proofs.Protocol.Pqxdh3a (
  pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed pqxdhAcceptSubStack
)
export LibsignalBinary.Proofs.Protocol.Pqxdh3e (
  pqxdh_accept_atom_stuck pqxdh_accept_sym_stuck
)

attribute [local irreducible] fpInv recoverXEven edSmul
attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memsetUninitSpec_frameX16 memsetUninitSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  hkdfExtractSpec_frameX16 hkdfExtractSpec_frameX30
  kyberDecapsTermCallSpec_frameX16 kyberDecapsTermCallSpec_frameX30

/-! ## 1. Post-Decapsulation Execution (`+0x398 .. +0x5fc`) -/

set_option maxHeartbeats 400000 in
theorem pqxdh_accept_post_decaps_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r398 : MachineRegs}
    {Rep : EdPointRep}
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl) (rb0 : MachineRegs)
    (sretPtr paramsPtr ctBoxPtr secBuf : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctRest dh4Part secPre : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (pa sa physAvail slotsAvail physNeed slotsNeed : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hextSupp : ProtocolExtSupplement onExit pl ctx kyberDecaps)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4944 ≤ rb0.sp.toNat)
    (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (hsecNe : secBuf ≠ 0#64) (hsecBnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hp32 : mallocPhysCost 32 ≤ pa) (hs32 : mallocSlotsCost 32 ≤ sa)
    (hpa : physAvail - physNeed ≤ pa - mallocPhysCost 32)
    (hsa : slotsAvail - slotsNeed ≤ sa - mallocSlotsCost 32)
    (hdh4Eq : match ourOpkKp with
      | none => dh4Part = []
      | some opkKp => dh4Part = (x25519Ref opkKp.privateKey.bytes theirEk.bytes).toList)
    (hsecPre_eq : secPre = (((List.replicate 32 0xff#8 ++
      (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList) ++
      (x25519Ref ourIdSk.bytes theirEk.bytes).toList) ++
      (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList) ++ dh4Part)
    (hct1568 : ctRest.length = 1568)
    (hpreOk : pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk (8#8 :: ctRest) ourOpkKp = true)
    (hterm : Kyber1024DecapsTerminates kpkSec)
    (hr_sp : r398.sp = rb0.sp - 4944#64)
    (hr0 : r398.x0 = (rb0.sp - 4944#64) + 0x20#64)
    (hr1 : r398.x1 = (rb0.sp - 4944#64) + 0xc80#64)
    (hr8 : r398.x8 = (rb0.sp - 4944#64) + 0x12a0#64)
    (hr19 : r398.x19 = sretPtr)
    (hr25 : r398.x25 = rb0.x25) (hr26 : r398.x26 = rb0.x26) (hr27 : r398.x27 = rb0.x27)
    (hr29 : r398.x29 = (rb0.sp - 4944#64) + 4864#64)
    (hsimd : SimdCsEq rb0 r398) :
    Reaches onExit (pl.atomAddr pqxdhAcceptAtom.id + 0x398#64)
      (ctx ∗ regsOwn r398 ∗ StackBelow (rb0.sp - 4944#64) (pqxdhAcceptSubStack m) ∗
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
        RustBoxSliceOwn m.Block ctBoxPtr dqCt (8#8 :: ctRest) ∗
        m.Heap pa sa)
      (AcceptRetPost F kyberDecaps m rb0 sretPtr paramsPtr ctBoxPtr dqP dqCt
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec (8#8 :: ctRest) ourOpkKp selfSess
        physAvail slotsAvail physNeed slotsNeed (pqxdhAcceptSubStack m)) := by
  have hcode : ctx ⊢ CodeAtomLoaded pqxdhAcceptAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have hsp_lt := rb0.sp.isLt
  have hsecLen_or : secPre.length = 128 ∨ secPre.length = 160 := by
    subst hsecPre_eq
    cases ourOpkKp with
    | none => subst hdh4Eq; left; simp [List.Vector.toList_length]
    | some _ => subst hdh4Eq; right; simp [List.Vector.toList_length]
  have hmemcpy_any : ∀ dq src, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq src) :=
    fun dq src =>
      AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
        (memcpy_uninit_sym_ok dq src hpl.runtime.sym_memcpy)
  have hr_eq : r398 =
      { r398 with sp := rb0.sp - 4944#64,
                  x0 := (rb0.sp - 4944#64) + 0x20#64,
                  x1 := (rb0.sp - 4944#64) + 0xc80#64,
                  x8 := (rb0.sp - 4944#64) + 0x12a0#64,
                  x19 := sretPtr,
                  x25 := rb0.x25, x26 := rb0.x26, x27 := rb0.x27,
                  x29 := (rb0.sp - 4944#64) + 4864#64 } := by
    cases r398; subst hr_sp hr0 hr1 hr8 hr19 hr25 hr26 hr27 hr29; rfl
  rw [hr_eq]; clear hr_eq
  have hkpk_pure :
      RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ⊢
      ⌜kpkSec.length = 3168⌝ ∗
        RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess := by
    refine Carbon.assert_pure_left ?_
    dsimp only [RecipientParamsOwn, KemKeyPairOwn]
    refine Carbon.sepExists_elim fun _ => pure_sepConj_elim_left fun _ => ?_
    refine Entails.trans
      (by sep_cancel :
        _ ⊢ ⌜(paramsPtr + 0xc0#64).toNat + 32 ≤ 2 ^ 64 ∧
              kpkPub.length = 1568 ∧ kpkSec.length = 3168⌝ ∗ Carbon.emp) ?_
    refine pure_sepConj_elim_left fun ⟨_, _, hk⟩ => ?_
    rw [pure_eq_emp hk]; sep_cancel
  refine Reaches.mono_pre (by sep_rw [hkpk_pure]; exact Entails.rfl) ?_
  sym_open_inv as ⟨hkpk3168⟩
  have v398 := hpl.no_veneers pqxdhAcceptAtom.id 0x398
  have v39c := hpl.no_veneers pqxdhAcceptAtom.id 0x39c
  have v3a8 := hpl.no_veneers pqxdhAcceptAtom.id 0x3a8
  have v3ec := hpl.no_veneers pqxdhAcceptAtom.id 0x3ec
  have v41c := hpl.no_veneers pqxdhAcceptAtom.id 0x41c
  rw [Carbon.ptsToUninit_add (addr := (rb0.sp - 4944#64) + 0x12a0#64) (m := 32) (n := 64) (by decide),
      show ((rb0.sp - 4944#64) + 0x12a0#64) + 32#64 = (rb0.sp - 4944#64) + 0x12c0#64 by bv_omega]
  -- 1. Call `kyber1024::decapsulate` (`+0x398`)
  have hsn_decaps : 65536 ≤ pqxdhAcceptSubStack m := by
    unfold pqxdhAcceptSubStack; omega
  have hdecaps_call := hextSupp.kyber_decaps_term_ok
    ((rb0.sp - 4944#64) + 0x20#64) ((rb0.sp - 4944#64) + 0xc80#64)
    ((rb0.sp - 4944#64) + 0x12a0#64) .full .full kpkSec ctRest
  have hpure_decaps :
      kpkSec.length = 3168 ∧ ctRest.length = 1568 ∧ Kyber1024DecapsTerminates kpkSec ∧
      ((rb0.sp - 4944#64) + 0x20#64).toNat + 3168 ≤ 2 ^ 64 ∧
      ((rb0.sp - 4944#64) + 0xc80#64).toNat + 1568 ≤ 2 ^ 64 ∧
      ((rb0.sp - 4944#64) + 0x12a0#64).toNat + 32 ≤ 2 ^ 64 :=
    ⟨hkpk3168, hct1568, hterm, by bv_omega, by bv_omega, by bv_omega⟩
  sym_call hdecaps_call
  have hs1 := simdCsEq_trans_csp hsimd ‹_›
  set ss := kyberDecaps kpkSec ctRest
  have hss32 : ss.length = 32 := hextCrypto.decaps_len kpkSec ctRest hkpk3168 hct1568
  refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 0x20#64) 3168
    (by sep_frame; exact Entails.rfl) hkpk3168 ?_
  refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 0xc80#64) 1568
    (by sep_frame; exact Entails.rfl) hct1568 ?_
  refine reaches_merge_uninit' ((rb0.sp - 4944#64) + 0x20#64) 3168 1568 4736 rfl
    (by rw [show ((rb0.sp - 4944#64) + 0x20#64) + BitVec.ofNat 64 3168 =
              (rb0.sp - 4944#64) + 0xc80#64 by bv_omega]
        sep_frame; exact Entails.rfl) ?_
  rw [← leBytes128_pair_of_len32 hss32,
      ptsTo_append (addr := (rb0.sp - 4944#64) + 0x12a0#64)
        (bs1 := leBytes128 (word128OfBytesLE ss 0))
        (bs2 := leBytes128 (word128OfBytesLE ss 16))
        (by simp [Carbon.Pure.leBytes128_length]),
      show (leBytes128 (word128OfBytesLE ss 0)).length = 16 by simp [Carbon.Pure.leBytes128_length],
      show ((rb0.sp - 4944#64) + 0x12a0#64) + 16#64 = (rb0.sp - 4944#64) + 0x12b0#64 by bv_omega]
  -- 2. Allocate `32`B `ssBox` (`+0x39c..+0x3ec`), copy `ss` into `secBuf + secPre.length`, free `ssBox`
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  sym_call hshim
  have hs2 := simdCsEq_trans_csp hs1 ‹_›
  sym_steps to 0x3a8
  have hsn_alloc : 16 + m.mallocStackNeed ≤ pqxdhAcceptSubStack m := by
    unfold pqxdhAcceptSubStack; omega
  have halloc32 := rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm
  have hpure_alloc32 :
      1 ≤ (32#64 : BitVec 64).toNat ∧ (32#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
      (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (32#64 : BitVec 64).toNat ∧
      mallocPhysCost (32#64 : BitVec 64).toNat ≤ pa ∧
      mallocSlotsCost (32#64 : BitVec 64).toNat ≤ sa := by
    change 1 ≤ 32 ∧ 32 ≤ MAX_MALLOC_REQ ∧ 1 ≤ 16 ∧ 1 ≤ 32 ∧
      mallocPhysCost 32 ≤ pa ∧ mallocSlotsCost 32 ≤ sa
    exact ⟨by decide, by decide, by decide, by decide, hp32, hs32⟩
  sym_call halloc32
  have hs3 := simdCsEq_trans_csp hs2 ‹_›
  sym_branch hoom32
  · simp only [beq_iff_eq] at hoom32
    simp only [hoom32, ne_eq, not_true_eq_false, false_and]
    exact reaches_contradict_false (by sep_cancel)
  · let ssBox := rb_ret.x0
    rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat = 32 from rfl]
    refine reaches_strip_alloc_pure (o := ssBox) (n := 32) (by sep_frame; exact Entails.rfl)
      fun hssNe _ hssBnd => ?_
    sym_steps to 0x3d0
    sym_branch hbr_ls
    · exfalso
      rcases hsecLen_or with h128 | h160
      · rw [h128] at hbr_ls; revert hbr_ls; decide
      · rw [h160] at hbr_ls; revert hbr_ls; decide
    · rw [show 192 - secPre.length = 32 + (160 - secPre.length) by omega,
          Carbon.ptsToUninit_add (addr := secBuf + BitVec.ofNat 64 secPre.length)
            (m := 32) (n := 160 - secPre.length) (by omega)]
      sym_steps to 0x3ec
      simp only [leBytes128_pair_of_len32 hss32]
      refine reaches_forget_ptsTo ssBox 32 (by sep_frame; exact Entails.rfl) hss32 ?_
      have hsn_free : m.freeStackNeed ≤ pqxdhAcceptSubStack m := by
        unfold pqxdhAcceptSubStack; omega
      have hdealloc32 := dealloc_no_refund_ok m ssBox 32
        (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) hpl hrt hm
      sym_call hdealloc32
      have hs4 := simdCsEq_trans_csp hs3 ‹_›
      have hmerge_sec_ss :
          (ptsTo secBuf .full secPre ∗
            ptsTo (secBuf + BitVec.ofNat 64 secPre.length) .full ss) ⊢
          ptsTo secBuf .full (secPre ++ ss) := by
        rw [ptsTo_append (addr := secBuf) (bs1 := secPre) (bs2 := ss)
              (by rw [hss32]; omega)]
        exact Entails.rfl
      -- 3. Zero `0x12a0..0x1300` (`6 * 16`B) and call `hkdf_extract_atom_ok` (`+0x41c`)
      rw [Carbon.ptsToUninit_add (addr := (rb0.sp - 4944#64) + 0x12c0#64) (m := 16) (n := 48) (by decide),
          Carbon.ptsToUninit_add (addr := ((rb0.sp - 4944#64) + 0x12c0#64) + 16#64) (m := 16) (n := 32) (by decide),
          Carbon.ptsToUninit_add (addr := ((rb0.sp - 4944#64) + 0x12c0#64) + 16#64 + 16#64) (m := 16) (n := 16) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sym_steps to 0x41c
      refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 0x12a0#64) 16
        (by sep_frame; exact Entails.rfl) (by simp [Carbon.Pure.leBytes128_length]) ?_
      refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 0x12b0#64) 16
        (by sep_frame; exact Entails.rfl) (by simp [Carbon.Pure.leBytes128_length]) ?_
      refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 0x12c0#64) 16
        (by sep_frame; exact Entails.rfl) (by simp [Carbon.Pure.leBytes128_length]) ?_
      refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 0x12d0#64) 16
        (by sep_frame; exact Entails.rfl) (by simp [Carbon.Pure.leBytes128_length]) ?_
      refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 0x12e0#64) 16
        (by sep_frame; exact Entails.rfl) (by simp [Carbon.Pure.leBytes128_length]) ?_
      refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 0x12f0#64) 16
        (by sep_frame; exact Entails.rfl) (by simp [Carbon.Pure.leBytes128_length]) ?_
      refine reaches_merge_uninit' ((rb0.sp - 4944#64) + 0x20#64) 4736 16 4752 rfl
        (by rw [show ((rb0.sp - 4944#64) + 0x20#64) + BitVec.ofNat 64 4736 =
                  (rb0.sp - 4944#64) + 0x12a0#64 by bv_omega]
            sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit' ((rb0.sp - 4944#64) + 0x20#64) 4752 16 4768 rfl
        (by rw [show ((rb0.sp - 4944#64) + 0x20#64) + BitVec.ofNat 64 4752 =
                  (rb0.sp - 4944#64) + 0x12b0#64 by bv_omega]
            sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit' ((rb0.sp - 4944#64) + 0x20#64) 4768 16 4784 rfl
        (by rw [show ((rb0.sp - 4944#64) + 0x20#64) + BitVec.ofNat 64 4768 =
                  (rb0.sp - 4944#64) + 0x12c0#64 by bv_omega]
            sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit' ((rb0.sp - 4944#64) + 0x20#64) 4784 16 4800 rfl
        (by rw [show ((rb0.sp - 4944#64) + 0x20#64) + BitVec.ofNat 64 4784 =
                  (rb0.sp - 4944#64) + 0x12d0#64 by bv_omega]
            sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit' ((rb0.sp - 4944#64) + 0x20#64) 4800 16 4816 rfl
        (by rw [show ((rb0.sp - 4944#64) + 0x20#64) + BitVec.ofNat 64 4800 =
                  (rb0.sp - 4944#64) + 0x12e0#64 by bv_omega]
            sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit' ((rb0.sp - 4944#64) + 0x20#64) 4816 16 4832 rfl
        (by rw [show ((rb0.sp - 4944#64) + 0x20#64) + BitVec.ofNat 64 4816 =
                  (rb0.sp - 4944#64) + 0x12f0#64 by bv_omega]
            sep_frame; exact Entails.rfl) ?_
      have hsplit_hkdf_stk :
          ptsToUninit ((rb0.sp - 4944#64) + 0x20#64) 4832 =
            (ptsToUninit ((rb0.sp - 4944#64) + 0x20#64) 176 ∗
              ptsToUninit ((rb0.sp - 4944#64) + 0xd0#64) 2992 ∗
              ptsToUninit ((rb0.sp - 4944#64) + 0xc80#64) 144 ∗
              ptsToUninit ((rb0.sp - 4944#64) + 0xd10#64) 1424 ∗
              ptsToUninit ((rb0.sp - 4944#64) + 0x12a0#64) 96) := by
        rw [Carbon.ptsToUninit_add (addr := (rb0.sp - 4944#64) + 0x20#64) (m := 176) (n := 4656) (by decide),
            Carbon.ptsToUninit_add (addr := (rb0.sp - 4944#64) + 0x20#64 + 176#64) (m := 2992) (n := 1664) (by decide),
            Carbon.ptsToUninit_add (addr := (rb0.sp - 4944#64) + 0x20#64 + 176#64 + 2992#64) (m := 144) (n := 1520) (by decide),
            Carbon.ptsToUninit_add (addr := (rb0.sp - 4944#64) + 0x20#64 + 176#64 + 2992#64 + 144#64) (m := 1424) (n := 96) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [hsplit_hkdf_stk]
      sep_rw [hmerge_sec_ss]
      have hx4_len :
          BitVec.ofNat 64 secPre.length + 32#64 = BitVec.ofNat 64 (secPre ++ ss).length := by
        rw [List.length_append, hss32]
        rcases hsecLen_or with h | h <;> (rw [h]; rfl)
      rw [hx4_len]
      have hsn_ext : 5072 ≤ pqxdhAcceptSubStack m := by
        unfold pqxdhAcceptSubStack; omega
      have hpure_ext :
          ((rb0.sp - 4944#64) + 0x20#64).toNat % 4 = 0 ∧
          ((rb0.sp - 4944#64) + 0x20#64).toNat + 176 ≤ 2 ^ 64 ∧
          secBuf.toNat + (secPre ++ ss).length ≤ 2 ^ 64 ∧
          (secPre ++ ss).length < 2 ^ 59 := by
        have hl : (secPre ++ ss).length ≤ 192 := by rw [List.length_append, hss32]; omega
        exact ⟨by bv_omega, by bv_omega, by omega, by omega⟩
      have hext := hkdf_extract_atom_ok F
        (m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))
        ((rb0.sp - 4944#64) + 0x20#64) 0#64 secBuf .full .full
        none (secPre ++ ss) hcrypto hpl.no_veneers
        (hextCrypto.sha256_compress_ok (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))
        hmemcpy_any hmemset
      dsimp only [hkdfExtractSpec, HkdfSaltMem, HkdfSaltRegs] at hext
      rw [show ((rb0.sp - 4944#64) + 32#64) + 32#64 = (rb0.sp - 4944#64) + 0x40#64 by bv_omega] at hext
      sym_call hext
      have hs5 := simdCsEq_trans_csp hs4 ‹_›
      -- Reclaim `secBuf` (`192`B) and `sp0 + 8..32` (`32`B), then chain to `pqxdh_accept_post_extract_ok`!
      refine reaches_forget_ptsTo secBuf (secPre.length + 32)
        (by sep_frame; exact Entails.rfl) (by rw [List.length_append, hss32]) ?_
      refine reaches_merge_uninit' secBuf (secPre.length + 32) (160 - secPre.length) 192
        (by omega)
        (by
          have haddr_eq : secBuf + BitVec.ofNat 64 (secPre.length + 32) =
              secBuf + BitVec.ofNat 64 (secPre ++ ss).length := by
            rw [List.length_append, hss32]
          rw [haddr_eq]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 8#64) 8
        (by sep_frame; exact Entails.rfl) (by simp) ?_
      refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 16#64) 8
        (by sep_frame; exact Entails.rfl) (by simp) ?_
      refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 24#64) 8
        (by sep_frame; exact Entails.rfl) (by simp) ?_
      refine reaches_merge_uninit' (rb0.sp - 4944#64) 8 8 16 rfl
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit' (rb0.sp - 4944#64) 16 8 24 rfl
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit' (rb0.sp - 4944#64) 24 8 32 rfl
        (by sep_frame; exact Entails.rfl) ?_
      apply pqxdh_accept_post_extract_ok F kyberDecaps m rb0 sretPtr paramsPtr ctBoxPtr secBuf
        dqP dqCt ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctRest dh4Part secPre
        ourOpkKp selfSess pa sa physAvail slotsAvail physNeed slotsNeed
        hpl (hextCrypto.sha256_compress_ok (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))
        hrat hcrypto hrt hm hmemset hsp0 hsp_bound hsret104
        hsecNe hpa hsa (by cases ourOpkKp <;> exact hdh4Eq) hsecPre_eq hct1568 hpreOk
      · sep_cancel
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact hs5

/-! ## 2. Top-Level Terminating `AbiCallOk` Contracts (`pqxdh_accept_atom_ok`, `pqxdh_accept_sym_ok`) -/

theorem pqxdh_accept_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {Rep : EdPointRep}
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl)
    (sretPtr paramsPtr ctBoxPtr : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpNeed : pqxdhAcceptPhysNeed ≤ physNeed)
    (hsNeed : pqxdhAcceptSlotsNeed ≤ slotsNeed)
    (hstack : 4944 + pqxdhAcceptSubStack m ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hextSupp : ProtocolExtSupplement onExit pl ctx kyberDecaps)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hcanon : ∀ pkPtr dq pk,
      AbiCallOk onExit (pl.atomAddr publicKeyIsCanonicalAtom.id) ctx
        (publicKeyIsCanonicalSpec pkPtr dq pk)) :
    AbiCallOk onExit (pl.atomAddr pqxdhAcceptAtom.id) ctx
      (pqxdhAcceptSpec F kyberDecaps m.Heap m.Block sretPtr paramsPtr ctBoxPtr dqP dqCt
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  refine AbiCallOk.conseq
    (spec := pqxdhAcceptSpec F kyberDecaps m.Heap m.Block sretPtr paramsPtr ctBoxPtr dqP dqCt
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
      physAvail slotsAvail pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed (4944 + pqxdhAcceptSubStack m))
    hstack
    (fun _ => by
      dsimp only [pqxdhAcceptSpec]
      refine pure_sepConj_elim_left fun ⟨h8, h0, hal, h104, hterm, hpa, hsa⟩ => ?_
      exact pure_sepConj_intro_left
        ⟨h8, h0, hal, h104, hterm, Nat.le_trans hpNeed hpa, Nat.le_trans hsNeed hsa⟩ Entails.rfl)
    (fun _ _ => by
      dsimp only [pqxdhAcceptSpec]
      refine Carbon.sepExists_mono fun pa => Carbon.sepExists_mono fun sa => ?_
      refine pure_sepConj_elim_left fun ⟨hpa, hsa⟩ => ?_
      exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl)
    ?_
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [pqxdhAcceptSpec]
  refine Reaches.mono_pre
    (by sep_perm :
      _ ⊢ ⌜rb0.x8 = sretPtr ∧ rb0.x0 = paramsPtr ∧
            sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 104 ≤ 2 ^ 64 ∧
            (pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true →
              Kyber1024DecapsTerminates kpkSec) ∧
            pqxdhAcceptPhysNeed ≤ physAvail ∧ pqxdhAcceptSlotsNeed ≤ slotsAvail⌝ ∗
          (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (4944 + pqxdhAcceptSubStack m) ∗
            ptsToUninit sretPtr 104 ∗
            RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
              ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
            RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
            m.Heap physAvail slotsAvail)) ?_
  refine Reaches.pure_left fun ⟨hx8, hx0, hsretAl, hsret104, hterm_imp, hpa0, hsa0⟩ => ?_
  exact pqxdh_accept_pre_decaps F kyberDecaps m rb0 sretPtr paramsPtr ctBoxPtr dqP dqCt
    ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
    physAvail slotsAvail hpl hextCrypto hextSupp hrat hcore halloc_ctx hcodecs hro hrt hm
    hcanon hsp0 hx8 hx0 hsretAl hsret104 hpa0 hsa0
    (fun _ _ => Entails.rfl)
    (fun {r398} secBuf' pa' sa' dh4Part ctRest hsp_bound hsNe hsBnd hp32 hs32 hpa' hsa'
        hdh4Eq hctEq hctLen hpreOk hsp h0 h1 h8 h19 h25 h26 h27 h29 hs398 => by
      have hterm : Kyber1024DecapsTerminates kpkSec := hterm_imp hpreOk
      subst hctEq
      exact pqxdh_accept_post_decaps_ok F kyberDecaps m rb0 sretPtr paramsPtr ctBoxPtr secBuf'
        dqP dqCt ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctRest dh4Part _
        ourOpkKp selfSess pa' sa' physAvail slotsAvail pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed
        hpl hextCrypto hextSupp hrat hcrypto hrt hm hmemset hsp0 hsp_bound hsret104
        hsNe hsBnd hp32 hs32 hpa' hsa' (by cases ourOpkKp <;> exact hdh4Eq) rfl hctLen hpreOk hterm
        hsp h0 h1 h8 h19 h25 h26 h27 h29 hs398)

theorem pqxdh_accept_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {Rep : EdPointRep}
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl)
    (sretPtr paramsPtr ctBoxPtr : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpNeed : pqxdhAcceptPhysNeed ≤ physNeed)
    (hsNeed : pqxdhAcceptSlotsNeed ≤ slotsNeed)
    (hstack : 4944 + pqxdhAcceptSubStack m ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hextSupp : ProtocolExtSupplement onExit pl ctx kyberDecaps)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hcanon : ∀ pkPtr dq pk,
      AbiCallOk onExit (pl.atomAddr publicKeyIsCanonicalAtom.id) ctx
        (publicKeyIsCanonicalSpec pkPtr dq pk)) :
    AbiCallOk onExit (pl.symAddr pqxdhAcceptSym) ctx
      (pqxdhAcceptSpec F kyberDecaps m.Heap m.Block sretPtr paramsPtr ctBoxPtr dqP dqCt
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [show pl.symAddr pqxdhAcceptSym = pl.atomAddr pqxdhAcceptAtom.id from hpl.sym_51]
  exact pqxdh_accept_atom_ok F kyberDecaps m sretPtr paramsPtr ctBoxPtr dqP dqCt
    ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
    physAvail slotsAvail physNeed slotsNeed stackNeed hpNeed hsNeed hstack
    hpl hextCrypto hextSupp hrat hcore hcrypto halloc_ctx hcodecs hro hrt hm hmemset hcanon

end LibsignalBinary.Proofs.Protocol.Pqxdh3
