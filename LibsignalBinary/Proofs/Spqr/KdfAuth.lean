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
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.ChainDefs
public import LibsignalBinary.Proofs.Spqr.StatesDefs
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.InitApiDefs
public import LibsignalBinary.Proofs.Spqr.KdfAuthDefs
public import LibsignalBinary.Proofs.Spqr.KdfAuthBase
public import LibsignalBinary.Proofs.Spqr.KdfAuthUpdate -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KdfConcat -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.RawVecBase
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.KdfPure
import LibsignalBinary.Proofs.Spqr.KdfConcat3
import LibsignalBinary.Proofs.SpqrV1.Kdf.ChainBridge

/-!
# SPQR v1.6.0 KDF & Authenticator Exports 13–15 & Subsystem Facade (`KdfAuth`)

Closed HKDF-SHA256 and `Authenticator` subsystem contracts for [LibsignalBinary](../../../README.md):
Exports 13–15
(`spqrHkdfToVecSym`, `spqrAuthUpdateSym`, `spqrAuthMacHdrSym`), `Authenticator::new` (`authNewAtom`),
and re-exported internal KDF/slice/`from_pb` contracts (`KdfAuthDefs`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.KdfAuth

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  ptsTo_nil ptsToUninit_add ptsTo_uninit_of_full
  sepConj_mono sepConj_mono_right sepConj_elim_left
  sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_intro bupd_mono bupd_frame_r
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (
  MallocngIface freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30
)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ MAX_HEAP_PHYS_INIT mallocPhysCost mallocSlotsCost freePhysRefund
)
open VerifiedLibraries.MuslRust (
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memsetSpec_frameX16 memsetSpec_frameX30
)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  rdlAllocZeroedSpec_frameX16 rdlAllocZeroedSpec_frameX30
)
open CryptoGames.HMAC (toBEBytes hmacWith)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch Authenticator spqrHkdfWith length_hmacWith
)
open CryptoVerification.SpqrV1.Kdf (hkdfToVecUnchecked_eq_spqrHkdfWith)
open LibsignalBinary.Proofs.Spqr.Defs (
  spqrHkdfToVecSym spqrAuthUpdateSym spqrAuthMacHdrSym extLibcruxHmacSym
  SpqrByteVecOwn AuthenticatorOwn
)
open LibsignalBinary.Proofs.Spqr.RawVecBase (ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Spqr.RelocOwn (relocatable_authenticatorOwn reaches_reloc_4th)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (authNewAtom authNewSpec ptsTo_48_split_add)
open LibsignalBinary.Proofs.Spqr.KdfPure (lanon_140_eq_hdrLabel leBytes64_rev64_eq_toBEBytes8)
open LibsignalBinary.Proofs.Spqr.KdfConcat (
  optAllocPhysCost optAllocSlotsCost SpqrExactByteVecOwn ofNat64_ne_zero name_alloc_ptr
)
open LibsignalBinary.Proofs.Spqr.KdfConcat3 (
  sliceConcat3ExactSpec_frameX16 sliceConcat3ExactSpec_frameX30 slice_concat3_exact_atom_ok
)
open LibsignalBinary.Proofs.Spqr.KdfAuthBase (
  hkdfToVecAtom authMacHdrAtom lanon140Atom
  with_roData_ptsTo reaches_pull_pure_4th add_sub_off hkdfToVecSpec hkdf_to_vec_of_slice_ok
  spqrByteVec_restore_borrow with_authenticator_macKey reaches_open_5th
)
open LibsignalBinary.Proofs.Spqr.KdfAuthUpdate (
  authUpdatePhysNeed authUpdateSlotsNeed authUpdateSpec_frameX16 authUpdateSpec_frameX30
  auth_update_of_slice_ok
)
open LibsignalBinary.Proofs.Spqr.KdfAuthDefs (
  SpqrKdfAuthPlacement SpqrKdfAuthCodeCtx SpqrKdfAuthExtDeps
  ctx_cat ctx_htv ctx_upd ctx_mh ctx_new ctx_ro0 ctx_ro138 ctx_ro140
  reaches_ptsTo3_lt60 optAllocPhysCost_le_max optAllocSlotsCost_le_32
  hkdf_to_slice_closed_ok reaches_open_budget_5th
  authNewPhysNeed authNewSlotsNeed pack_zero32_vec unpack_rootKey_vec
  ptsTo_48_from_32_16_at uninit48_of_3x16 uninit24_of_hdr dup2d_32_bytes
)
open LibsignalBinary.Generated.Spqr (cst32_off0Atom)

export LibsignalBinary.Proofs.Spqr.KdfAuthDefs (
  SpqrKdfAuthPlacement SpqrKdfAuthCodeCtx SpqrKdfAuthExtDeps
  authNewPhysNeed authNewSlotsNeed
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  rdlAllocZeroedSpec_frameX16 rdlAllocZeroedSpec_frameX30
  freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memsetSpec_frameX16 memsetSpec_frameX30
  sliceConcat3ExactSpec_frameX16 sliceConcat3ExactSpec_frameX30
  authUpdateSpec_frameX16 authUpdateSpec_frameX30
  ChunkedRecvDeps.authUpdateCallSpec_frameX16 ChunkedRecvDeps.authUpdateCallSpec_frameX30
  ChunkedRecvDeps.libcruxHmacSha256CallSpec_frameX16
  ChunkedRecvDeps.libcruxHmacSha256CallSpec_frameX30

/-! ## 1. **Export 13** (`spqrHkdfToVecSym`) — `spqr::kdf::hkdf_to_vec` -/

/-- Caller-aligned `AbiSpec` for **Export 13** (`spqrHkdfToVecSym`), matching
`Cli.SpqrSendExtSpqrSpecs.hkdfToVecCallSpec`. -/
@[expose] def hkdfToVecCallSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (saltPtr ikmPtr infoPtr sretPtr : BitVec 64) (dqSalt dqIkm dqInfo : Dfrac)
    (salt ikm info : List (BitVec 8)) (okmLen : Nat)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = saltPtr ∧ rb.x1 = BitVec.ofNat 64 salt.length ∧
      rb.x2 = ikmPtr ∧ rb.x3 = BitVec.ofNat 64 ikm.length ∧
      rb.x4 = infoPtr ∧ rb.x5 = BitVec.ofNat 64 info.length ∧
      rb.x6 = BitVec.ofNat 64 okmLen ∧ rb.x8 = sretPtr ∧
      saltPtr.toNat + salt.length ≤ 2 ^ 64 ∧ ikmPtr.toNat + ikm.length ≤ 2 ^ 64 ∧
      infoPtr.toNat + info.length ≤ 2 ^ 64 ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      okmLen ≤ 255 * 32 ∧ okmLen ≤ MAX_MALLOC_REQ ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗ ptsTo saltPtr dqSalt salt ∗
    ptsTo ikmPtr dqIkm ikm ∗ ptsTo infoPtr dqInfo info ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      SpqrByteVecOwn block sretPtr .full (spqrHkdfWith F salt ikm info okmLen) ∗
      ptsTo saltPtr dqSalt salt ∗ ptsTo ikmPtr dqIkm ikm ∗ ptsTo infoPtr dqInfo info ∗
      heap physAfter slotsAfter

@[simp] theorem hkdfToVecCallSpec_frameX16 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (saltPtr ikmPtr infoPtr sretPtr : BitVec 64) (dqSalt dqIkm dqInfo : Dfrac)
    (salt ikm info : List (BitVec 8)) (okmLen pa sa pn sln sn : Nat) :
    (hkdfToVecCallSpec F heap block saltPtr ikmPtr infoPtr sretPtr dqSalt dqIkm dqInfo
      salt ikm info okmLen pa sa pn sln sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem hkdfToVecCallSpec_frameX30 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (saltPtr ikmPtr infoPtr sretPtr : BitVec 64) (dqSalt dqIkm dqInfo : Dfrac)
    (salt ikm info : List (BitVec 8)) (okmLen pa sa pn sln sn : Nat) :
    (hkdfToVecCallSpec F heap block saltPtr ikmPtr infoPtr sretPtr dqSalt dqIkm dqInfo
      salt ikm info okmLen pa sa pn sln sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- **Export 13** (`spqrHkdfToVecSym`) `AbiCallOk` contract. -/
theorem spqr_hkdf_to_vec_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress} {m : MallocngIface onExit pl}
    {allocSN allocZeroedSN deallocSN compressSN : Nat}
    (hpl : SpqrKdfAuthPlacement pl) (hctx : ctx ⊢ SpqrKdfAuthCodeCtx pl)
    (hdeps : SpqrKdfAuthExtDeps F onExit pl ctx m allocSN allocZeroedSN deallocSN compressSN)
    (saltPtr ikmPtr infoPtr sretPtr : BitVec 64) (dqSalt dqIkm dqInfo : Dfrac)
    (salt ikm info : List (BitVec 8)) (okmLen : Nat)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpn : optAllocPhysCost okmLen ≤ physNeed) (hsln : optAllocSlotsCost okmLen ≤ slotsNeed)
    (hsn : 1232 + allocZeroedSN + compressSN ≤ stackNeed) :
    AbiCallOk onExit (pl.symAddr spqrHkdfToVecSym) ctx
      (hkdfToVecCallSpec F m.Heap m.Block saltPtr ikmPtr infoPtr sretPtr dqSalt dqIkm dqInfo
        salt ikm info okmLen physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [hpl.sym_hkdf_to_vec]
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [hkdfToVecCallSpec]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    ptsTo saltPtr dqSalt salt ∗ ptsTo ikmPtr dqIkm ikm ∗ ptsTo infoPtr dqInfo info ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        ⌜rb.x0 = saltPtr ∧ rb.x1 = BitVec.ofNat 64 salt.length ∧
          rb.x2 = ikmPtr ∧ rb.x3 = BitVec.ofNat 64 ikm.length ∧
          rb.x4 = infoPtr ∧ rb.x5 = BitVec.ofNat 64 info.length ∧
          rb.x6 = BitVec.ofNat 64 okmLen ∧ rb.x8 = sretPtr ∧
          saltPtr.toNat + salt.length ≤ 2 ^ 64 ∧ ikmPtr.toNat + ikm.length ≤ 2 ^ 64 ∧
          infoPtr.toNat + info.length ≤ 2 ^ 64 ∧
          sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
          okmLen ≤ 255 * 32 ∧ okmLen ≤ MAX_MALLOC_REQ ∧
          physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
        ptsToUninit sretPtr 24 ∗ m.Heap physAvail slotsAvail)) ?_
  refine reaches_ptsTo3_lt60 fun hsalt60 hikm60 hinfo60 => ?_
  have hok : AbiCallOk onExit (pl.atomAddr hkdfToVecAtom.id) ctx
      (hkdfToVecCallSpec F m.Heap m.Block saltPtr ikmPtr infoPtr sretPtr dqSalt dqIkm dqInfo
        salt ikm info okmLen physAvail slotsAvail physNeed slotsNeed stackNeed) := by
    refine AbiCallOk.conseq
      (spec := hkdfToVecSpec F m.Heap m.Block saltPtr ikmPtr infoPtr sretPtr dqSalt dqIkm dqInfo
        salt ikm info okmLen physAvail slotsAvail physNeed slotsNeed stackNeed)
      (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_)
      (hkdf_to_vec_of_slice_ok F m saltPtr ikmPtr infoPtr sretPtr dqSalt dqIkm dqInfo
        salt ikm info okmLen physAvail slotsAvail physNeed slotsNeed
        allocZeroedSN compressSN stackNeed hpn hsln hsn
        (ctx_htv hctx) hpl.ven_htv_shim hpl.ven_htv_allocz hpl.ven_htv_slice
        hdeps.shim_ok (hdeps.alloc_zeroed_ok physAvail slotsAvail)
        (fun pa sa okmPtr => hkdf_to_slice_closed_ok hpl hctx hdeps pa sa
          saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info okmLen))
    · dsimp only [hkdfToVecCallSpec, hkdfToVecSpec]
      apply pure_sepConj_elim_left
      intro ⟨h0, h1, h2, h3, h4, h5, h6, h8, hsb, hib, hnb, hsa, hs24, hle, hmx, hp, hs⟩
      exact pure_sepConj_intro_left
        ⟨h0, h1, h2, h3, h4, h5, h6, h8, hsalt60, hikm60, hinfo60,
         hsb, hib, hnb, hsa, hs24, hle, hmx, hp, hs⟩ Entails.rfl
    · dsimp only [hkdfToVecSpec, hkdfToVecCallSpec]
      rw [hkdfToVecUnchecked_eq_spqrHkdfWith]; exact Entails.rfl
  exact Reaches.mono_pre (by unfold hkdfToVecCallSpec; dsimp only; sep_perm)
    (hok rb stackNeed hsp (Nat.le_refl _))

/-! ## 2. **Export 14** (`spqrAuthUpdateSym`) — `Authenticator::update` -/

/-- **Export 14** (`spqrAuthUpdateSym`) `AbiCallOk` contract (`ChunkedRecvDeps` & `Cli`). -/
theorem spqr_auth_update_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress} {m : MallocngIface onExit pl}
    {allocSN allocZeroedSN deallocSN compressSN : Nat}
    (hpl : SpqrKdfAuthPlacement pl) (hctx : ctx ⊢ SpqrKdfAuthCodeCtx pl)
    (hdeps : SpqrKdfAuthExtDeps F onExit pl ctx m allocSN allocZeroedSN deallocSN compressSN)
    (selfPtr kPtr : BitVec 64) (dqK : Dfrac)
    (auth : Authenticator) (ep : Epoch) (k : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpn : authUpdatePhysNeed (auth.rootKey.length + k.length) ≤ physNeed)
    (hsln : authUpdateSlotsNeed (auth.rootKey.length + k.length) ≤ slotsNeed)
    (hsn : 1392 + allocSN + allocZeroedSN + compressSN + deallocSN ≤ stackNeed) :
    AbiCallOk onExit (pl.symAddr spqrAuthUpdateSym) ctx
      (ChunkedRecvDeps.authUpdateCallSpec F m.Heap m.Block selfPtr kPtr dqK
        auth ep k physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [hpl.sym_auth_update]
  exact auth_update_of_slice_ok F m selfPtr kPtr dqK auth ep k
    physAvail slotsAvail physNeed slotsNeed allocSN allocZeroedSN compressSN deallocSN stackNeed
    hpn hsln hsn (ctx_upd hctx) (ctx_cat hctx) (ctx_ro138 hctx) (ctx_ro0 hctx)
    hpl.ven_cat_shim hpl.ven_cat_alloc hpl.ven_cat_mc0 hpl.ven_cat_mc1
    hpl.ven_upd_cat1 hpl.ven_upd_cat2 hpl.ven_upd_shim0 hpl.ven_upd_allocz
    hpl.ven_upd_hkdf hpl.ven_upd_shim1 hpl.ven_upd_alloc1 hpl.ven_upd_free_rk
    hpl.ven_upd_shim2 hpl.ven_upd_alloc2 hpl.ven_upd_free_mk
    hpl.ven_upd_free_kdf hpl.ven_upd_free_info hpl.ven_upd_free_ikm
    hdeps.shim_ok hdeps.alloc_ok hdeps.alloc_zeroed_ok hdeps.dealloc_ok hdeps.memcpy_ok
    (fun pa sa ikmPtr infoPtr okmPtr =>
      hkdf_to_slice_closed_ok hpl hctx hdeps pa sa
        (pl.atomAddr cst32_off0Atom.id) ikmPtr infoPtr okmPtr .discarded .full .full
        (List.replicate 32 0#8) (auth.rootKey ++ k)
        (Authenticator.updateLabel ++ toBEBytes 8 ep) 64)

@[expose] def authUpdateUniformPhysNeed (a : Authenticator) : Nat :=
  Nat.max (mallocPhysCost (a.rootKey.length + 32)) (authUpdatePhysNeed MAX_MALLOC_REQ)

@[expose] def authUpdateUniformSlotsNeed : Nat :=
  32 + mallocSlotsCost 53 + mallocSlotsCost 64 + 2 * mallocSlotsCost 32

theorem auth_update_uniform_phys_ge (a : Authenticator) :
    mallocPhysCost (a.rootKey.length + 32) ≤ authUpdateUniformPhysNeed a := Nat.le_max_left _ _

theorem spqr_auth_update_uniform_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress} {m : MallocngIface onExit pl}
    {allocSN allocZeroedSN deallocSN compressSN authUpdateSN : Nat}
    (hsn : 1392 + allocSN + allocZeroedSN + compressSN + deallocSN ≤ authUpdateSN)
    (hpl : SpqrKdfAuthPlacement pl) (hctx : ctx ⊢ SpqrKdfAuthCodeCtx pl)
    (hdeps : SpqrKdfAuthExtDeps F onExit pl ctx m allocSN allocZeroedSN deallocSN compressSN)
    (selfPtr kPtr : BitVec 64) (dqK : Dfrac)
    (auth : Authenticator) (ep : Epoch) (k : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr spqrAuthUpdateSym) ctx
      (ChunkedRecvDeps.authUpdateCallSpec F m.Heap m.Block selfPtr kPtr dqK auth ep k pa sa
        (authUpdateUniformPhysNeed auth) authUpdateUniformSlotsNeed authUpdateSN) := by
  by_cases hikm : auth.rootKey.length + k.length ≤ MAX_MALLOC_REQ
  · have hpn : authUpdatePhysNeed (auth.rootKey.length + k.length) ≤
        authUpdateUniformPhysNeed auth := by
      refine Nat.le_trans ?_ (Nat.le_max_right _ _)
      dsimp only [authUpdatePhysNeed]
      have hm := optAllocPhysCost_le_max (auth.rootKey.length + k.length) hikm; omega
    have hsln : authUpdateSlotsNeed (auth.rootKey.length + k.length) ≤
        authUpdateUniformSlotsNeed := by
      dsimp only [authUpdateSlotsNeed, authUpdateUniformSlotsNeed]
      have hm := optAllocSlotsCost_le_32 (auth.rootKey.length + k.length); omega
    exact spqr_auth_update_sym_ok hpl hctx hdeps selfPtr kPtr dqK auth ep k pa sa
      (authUpdateUniformPhysNeed auth) authUpdateUniformSlotsNeed authUpdateSN hpn hsln hsn
  · apply AbiCallOk.of_exact_stack; intro _ _
    dsimp only [ChunkedRecvDeps.authUpdateCallSpec]
    refine reaches_pull_pure_4th fun ⟨_, _, _, _, _, _, _, hmx, _, _⟩ => absurd hmx hikm

/-! ## 3. **Export 15** (`spqrAuthMacHdrSym`) — `Authenticator::mac_hdr` -/

/-- Caller-aligned `AbiSpec` for **Export 15** (`spqrAuthMacHdrSym`), matching
`Cli.SpqrSendExtSpqrSpecs.authMacHdrCallSpec`. -/
@[expose] def authMacHdrCallSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr hdrPtr sretPtr : BitVec 64) (dqSelf dqHdr : Dfrac)
    (auth : Authenticator) (ep : Epoch) (hdr mac : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = ep ∧ rb.x2 = hdrPtr ∧ rb.x3 = BitVec.ofNat 64 hdr.length ∧
      rb.x8 = sretPtr ∧ auth.macHdr F ep hdr = .ok mac ∧
      selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
      hdrPtr.toNat + hdr.length ≤ 2 ^ 64 ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      41 + hdr.length ≤ MAX_MALLOC_REQ ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗ AuthenticatorOwn block selfPtr dqSelf auth ∗
    ptsTo hdrPtr dqHdr hdr ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      SpqrByteVecOwn block sretPtr .full mac ∗ AuthenticatorOwn block selfPtr dqSelf auth ∗
      ptsTo hdrPtr dqHdr hdr ∗ heap physAfter slotsAfter

@[simp] theorem authMacHdrCallSpec_frameX16 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr hdrPtr sretPtr : BitVec 64) (dqSelf dqHdr : Dfrac)
    (auth : Authenticator) (ep : Epoch) (hdr mac : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (authMacHdrCallSpec F heap block selfPtr hdrPtr sretPtr dqSelf dqHdr auth ep hdr mac
      pa sa pn sln sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem authMacHdrCallSpec_frameX30 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr hdrPtr sretPtr : BitVec 64) (dqSelf dqHdr : Dfrac)
    (auth : Authenticator) (ep : Epoch) (hdr mac : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (authMacHdrCallSpec F heap block selfPtr hdrPtr sretPtr dqSelf dqHdr auth ep hdr mac
      pa sa pn sln sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem reaches_mono_tail {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : Carbon.MachineRegs} {R R' : SepProp} {Q : BitVec 64 → SepProp}
    (h : R ⊢ R') (hk : Reaches onExit pc (ctx ∗ regsOwn rb ∗ R') Q) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) Q :=
  Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ h)) hk

private theorem reaches_mono_tail3 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C R R' : SepProp} {Q : BitVec 64 → SepProp}
    (h : R ⊢ R') (hk : Reaches onExit pc (A ∗ B ∗ C ∗ R') Q) :
    Reaches onExit pc (A ∗ B ∗ C ∗ R) Q :=
  Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ h))) hk

private theorem reaches_pull_pure_5th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D R : SepProp} {P : Prop} {Q : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ R) Q) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ ⌜P⌝ ∗ R) Q :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)

private theorem reaches_open_budget_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C R : SepProp} {P : Nat → Nat → SepProp} {Q : BitVec 64 → SepProp}
    (h : ∀ pa sa : Nat, Reaches onExit pc (A ∗ B ∗ C ∗ P pa sa ∗ R) Q) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (∃ₛ pa sa : Nat, P pa sa) ∗ R) Q := by
  have heq : (A ∗ B ∗ C ∗ (∃ₛ pa sa : Nat, P pa sa) ∗ R) =
      (∃ₛ pa sa : Nat, A ∗ B ∗ C ∗ P pa sa ∗ R) := by
    simp only [Carbon.sepExists_sepConj_left, Carbon.sepExists_sepConj_right]
  rw [heq]; apply Reaches.exists_left; intro pa; apply Reaches.exists_left; intro sa
  exact h pa sa

private theorem macHdr_ok_facts {F : ShaCompress} {auth : Authenticator} {ep : Epoch}
    {hdr mac : List (BitVec 8)} (h : auth.macHdr F ep hdr = .ok mac) :
    auth.macKey.length < 2 ^ 32 ∧
    (Authenticator.hdrLabel ++ toBEBytes 8 ep ++ hdr).length < 2 ^ 32 ∧
    (hmacWith F auth.macKey (Authenticator.hdrLabel ++ toBEBytes 8 ep ++ hdr)).take 32 = mac := by
  dsimp only [Authenticator.macHdr, Authenticator.macHdrUnchecked] at h
  split_ifs at h with hcond
  exact ⟨hcond.1, hcond.2, Except.ok.inj h⟩

private theorem spqrByteVec_buf_to_uninit (ptr : BitVec 64) (bs : List (BitVec 8))
    (cap : Nat) (hle : bs.length ≤ cap) (hcap : cap ≤ 2 ^ 64) :
    (ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
      |==> ptsToUninit ptr cap := by
  refine Entails.trans (sepConj_mono (ptsTo_uninit_of_full ptr bs) Entails.rfl) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  rw [← ptsToUninit_add (by omega), Nat.add_sub_cancel' hle]
  exact Entails.rfl

set_option maxHeartbeats 600000 in
/-- **Export 15** (`spqrAuthMacHdrSym`) over `ChunkedRecvDeps.libcruxHmacSha256CallSpec`. -/
theorem spqr_auth_mac_hdr_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress} {m : MallocngIface onExit pl}
    {allocSN allocZeroedSN deallocSN compressSN hmacPhysNeed hmacSlotsNeed hmacSN : Nat}
    (hpl : SpqrKdfAuthPlacement pl) (hctx : ctx ⊢ SpqrKdfAuthCodeCtx pl)
    (hdeps : SpqrKdfAuthExtDeps F onExit pl ctx m allocSN allocZeroedSN deallocSN compressSN)
    (selfPtr hdrPtr sretPtr : BitVec 64) (dqSelf dqHdr : Dfrac)
    (auth : Authenticator) (ep : Epoch) (hdr mac : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpn : mallocPhysCost (41 + hdr.length) + hmacPhysNeed ≤ physNeed)
    (hsln : mallocSlotsCost (41 + hdr.length) + hmacSlotsNeed ≤ slotsNeed)
    (hsn : 208 + allocSN + hmacSN + deallocSN ≤ stackNeed)
    (hhmac : ∀ (keyPtr dataPtr : BitVec 64) (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr extLibcruxHmacSym) ctx
        (ChunkedRecvDeps.libcruxHmacSha256CallSpec F m.Heap m.Block sretPtr keyPtr dataPtr
          dqSelf .full auth.macKey (Authenticator.hdrLabel ++ toBEBytes 8 ep ++ hdr)
          pa sa hmacPhysNeed hmacSlotsNeed hmacSN)) :
    AbiCallOk onExit (pl.symAddr spqrAuthMacHdrSym) ctx
      (authMacHdrCallSpec F m.Heap m.Block selfPtr hdrPtr sretPtr dqSelf dqHdr
        auth ep hdr mac physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [hpl.sym_auth_mac_hdr]
  refine AbiCallOk.conseq
    (spec := authMacHdrCallSpec F m.Heap m.Block selfPtr hdrPtr sretPtr dqSelf dqHdr
      auth ep hdr mac physAvail slotsAvail physNeed slotsNeed (208 + allocSN + hmacSN + deallocSN))
    hsn (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [authMacHdrCallSpec]
  refine reaches_pull_pure_4th fun ⟨hx0, hx1, hx2, hx3, hx8, hok,
      _hself_al, hself48, hhdr_bnd, hsret_al, hsret24, hmax_tot, hp_avail, hs_avail⟩ => ?_
  subst hx0 hx1 hx2 hx8
  obtain ⟨hk_lt32, hd_lt32, hmac_eq⟩ := macHdr_ok_facts hok
  simp only [List.length_append] at hd_lt32
  have hcode := ctx_mh hctx
  have _vc := hpl.ven_mh_cat; have _vh := hpl.ven_mh_hmac; have _vf := hpl.ven_mh_free
  refine with_roData_ptsTo (ctx_ro140 hctx) rfl (by decide) fun _hro_bnd => ?_
  rw [lanon_140_eq_hdrLabel]
  have hcode' : (ctx ∗ ptsTo (pl.atomAddr lanon140Atom.id) .discarded Authenticator.hdrLabel) ⊢
      CodeAtomLoaded authMacHdrAtom pl := Entails.trans (sepConj_elim_left _ _) hcode
  have ha32 : (rb.x0 + 24#64) + 8#64 = rb.x0 + 32#64 := by rw [BitVec.add_assoc]; rfl
  refine Reaches.mono_pre (P' := (ctx ∗ regsOwn rb ∗
      StackBelow rb.sp (208 + allocSN + hmacSN + deallocSN) ∗
      ptsTo (pl.atomAddr lanon140Atom.id) .discarded Authenticator.hdrLabel ∗
      ptsToUninit rb.x8 24) ∗
      AuthenticatorOwn m.Block rb.x0 dqSelf auth ∗
      (ptsTo rb.x2 dqHdr hdr ∗ m.Heap physAvail slotsAvail)) (by sep_cancel) ?_
  refine with_authenticator_macKey m.Block rb.x0 dqSelf auth
    fun macCap macKeyPtr hmac24 hmac_le hmac_c63 hmac_ne hmac_cap_bnd hmac_bnd => ?_
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗
      StackBelow rb.sp (208 + allocSN + hmacSN + deallocSN) ∗
      ptsTo (pl.atomAddr lanon140Atom.id) .discarded Authenticator.hdrLabel ∗
      ptsToUninit rb.x8 24 ∗ SpqrByteVecOwn m.Block rb.x0 dqSelf auth.rootKey ∗
      ptsToU64 (rb.x0 + 24#64) dqSelf (BitVec.ofNat 64 macCap) ∗
      ptsTo (rb.x0 + 32#64) dqSelf (leBytes64 macKeyPtr ++ leBytes64 (BitVec.ofNat 64 auth.macKey.length)) ∗
      ptsTo macKeyPtr dqSelf auth.macKey ∗
      (if macCap = 0 then emp else if dqSelf = .full then
         ptsToUninit (macKeyPtr + BitVec.ofNat 64 auth.macKey.length)
           (macCap - auth.macKey.length) ∗ m.Block macKeyPtr macCap else emp) ∗
      ptsTo rb.x2 dqHdr hdr ∗ m.Heap physAvail slotsAvail) (by sep_cancel) ?_
  sym_stack_alloc 112
  have hsp1_bnd : (rb.sp - 112#64).toNat + 112 ≤ 2 ^ 64 := by
    have _ := rb.sp.isLt
    rw [BitVec.toNat_sub_of_le (by change 112 ≤ rb.sp.toNat; exact hsp_bound)]
    change rb.sp.toNat - 112 + 112 ≤ 2 ^ 64; omega
  sym_steps
  rw [hx3, add_sub_off (rb.sp - 112#64) 80#64 8#64 72#64 rfl,
      show BitVec.ofNat 64 (80 + 18446744073709551608) = 72#64 from rfl,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 from rfl,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 3#64) = 3#64 from rfl,
      leBytes64_rev64_eq_toBEBytes8 rb.x1]
  have hs0_p := (ptsToU64_pair_eq ((rb.sp - 112#64) + 24#64) (pl.atomAddr lanon140Atom.id) 33#64).symm
  have hs1_p := (ptsToU64_pair_eq ((rb.sp - 112#64) + 40#64) ((rb.sp - 112#64) + 72#64) 8#64).symm
  have hs2_p := (ptsToU64_pair_eq ((rb.sp - 112#64) + 56#64) rb.x2 (BitVec.ofNat 64 hdr.length)).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs0_p hs1_p hs2_p
  refine reaches_mono_tail (by sep_rw [hs0_p]; sep_rw [hs1_p]; sep_rw [hs2_p]; exact Entails.rfl) ?_
  let s0 := Authenticator.hdrLabel; let s1 := toBEBytes 8 rb.x1
  let tot := s0.length + s1.length + hdr.length
  have hs0_len : s0.length = 33 := by decide
  have hs1_len : s1.length = 8 := by simp [s1, toBEBytes]
  have htot_eq : tot = 41 + hdr.length := by dsimp [tot]; rw [hs0_len, hs1_len]
  have htot_pos : tot ≠ 0 := by omega
  have hcost_p : optAllocPhysCost tot = mallocPhysCost (41 + hdr.length) := by
    rw [htot_eq]; unfold optAllocPhysCost; split_ifs with h <;> omega
  have hcost_s : optAllocSlotsCost tot = mallocSlotsCost (41 + hdr.length) := by
    rw [htot_eq]; unfold optAllocSlotsCost; split_ifs with h <;> omega
  have hs24_48 : ((rb.sp - 112#64) + 24#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have hp0_bnd : (pl.atomAddr lanon140Atom.id).toNat + s0.length ≤ 2 ^ 64 := by
    rw [hs0_len]; have : lanon140Atom.size = 33 := by decide
    omega
  have hp1_bnd : ((rb.sp - 112#64) + 72#64).toNat + s1.length ≤ 2 ^ 64 := by
    rw [hs1_len, BitVec.toNat_add, show (72#64 : BitVec 64).toNat = 72 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have htot_max : s0.length + s1.length + hdr.length ≤ MAX_MALLOC_REQ := htot_eq ▸ hmax_tot
  have hp_opt : optAllocPhysCost (s0.length + s1.length + hdr.length) ≤ physAvail := by
    change optAllocPhysCost tot ≤ physAvail; rw [hcost_p]; omega
  have hs_opt : optAllocSlotsCost (s0.length + s1.length + hdr.length) ≤ slotsAvail := by
    change optAllocSlotsCost tot ≤ slotsAvail; rw [hcost_s]; omega
  have hcat := slice_concat3_exact_atom_ok m (rb.sp - 112#64) ((rb.sp - 112#64) + 24#64)
    (pl.atomAddr lanon140Atom.id) ((rb.sp - 112#64) + 72#64) rb.x2
    .full .discarded .full dqHdr s0 s1 hdr physAvail slotsAvail allocSN (ctx_cat hctx)
    hpl.ven_cat_shim hpl.ven_cat_alloc hpl.ven_cat_mc0 hpl.ven_cat_mc1 hpl.ven_cat_mc2
    hdeps.shim_ok (hdeps.alloc_ok physAvail slotsAvail) hdeps.memcpy_ok
  sym_call hcat; unfold SpqrExactByteVecOwn
  have hlen_ct : (s0 ++ s1 ++ hdr).length = tot := by dsimp [tot]; simp [Nat.add_assoc]
  simp only [hlen_ct, htot_pos, ↓reduceIte]
  refine reaches_open_5th fun catPtr ⟨_hsp1_24, _htot63, hcat_ne, hcat_bnd⟩ => ?_
  have hcat_pair := ptsToU64_pair_eq ((rb.sp - 112#64) + 8#64) catPtr (BitVec.ofNat 64 tot)
  rw [show ((rb.sp - 112#64) + 8#64) + 8#64 = (rb.sp - 112#64) + 16#64 by rw [BitVec.add_assoc]; rfl] at hcat_pair
  refine reaches_mono_tail3 (by sep_rw [hcat_pair]; exact Entails.rfl) ?_
  sym_steps
  let pa1 := physAvail - optAllocPhysCost tot; let sa1 := slotsAvail - optAllocSlotsCost tot
  have hcat_bv : BitVec.ofNat 64 tot = BitVec.ofNat 64 (s0 ++ s1 ++ hdr).length := by rw [hlen_ct]
  have hcat_bnd' : catPtr.toNat + (s0 ++ s1 ++ hdr).length ≤ 2 ^ 64 := hlen_ct ▸ hcat_bnd
  have hp_hmac : hmacPhysNeed ≤ pa1 := by dsimp [pa1]; rw [hcost_p]; omega
  have hs_hmac : hmacSlotsNeed ≤ sa1 := by dsimp [sa1]; rw [hcost_s]; omega
  sym_call (hhmac macKeyPtr catPtr pa1 sa1)
  refine reaches_open_budget_5th fun paHm saHm => ?_
  simp only [Carbon.sepConj_assoc]
  refine reaches_pull_pure_5th fun ⟨hpaHm, hsaHm⟩ => ?_
  sym_steps
  sym_branch hbr_free0
  · exfalso; rw [beq_iff_eq] at hbr_free0
    exact ofNat64_ne_zero htot_pos (by omega : tot < 2 ^ 64) hbr_free0
  · have hdeg_cat : ptsTo catPtr .full (s0 ++ s1 ++ hdr) ⊢ |==> ptsToUninit catPtr tot := by
      conv => rhs; rw [← hlen_ct]
      exact ptsTo_uninit_of_full catPtr (s0 ++ s1 ++ hdr)
    refine Reaches.bupd_left (by sep_rw [hdeg_cat]; sep_frame; exact bupd_intro _) ?_
    sym_steps; sym_call (hdeps.dealloc_ok catPtr tot paHm saHm)
    sym_steps; sym_stack_free; sym_ret
    let pa2 := paHm + freePhysRefund tot
    have hrestore := spqrByteVec_restore_borrow m.Block (rb.x0 + 24#64) macKeyPtr dqSelf
      auth.macKey macCap hmac24 hmac_le hmac_c63 hmac_ne hmac_cap_bnd
    rw [ha32] at hrestore
    rw [hmac_eq]
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_ (sepExists_intro _ pa2)
    refine Entails.trans ?_ (sepExists_intro _ saHm)
    refine pure_sepConj_intro_left
      ⟨by dsimp [pa2, pa1] at *; rw [hcost_p] at *; omega,
       by dsimp [sa1] at *; rw [hcost_s] at *; omega⟩ ?_
    unfold AuthenticatorOwn; sep_rw [hrestore]
    rw [Carbon.sepConj_assoc]
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left hself48 Entails.rfl))
    dsimp only [pa2]; sep_cancel

/-! ## 4. Internal `Authenticator::new` (`authNewAtom`, `InitApiDefs.authNewSpec`) -/

set_option maxHeartbeats 1200000 in
/-- Verifies `Authenticator::new` (`authNewAtom`) against `InitApiDefs.authNewSpec`. -/
theorem auth_new_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress} {m : MallocngIface onExit pl}
    {allocSN allocZeroedSN deallocSN compressSN authUpdateSN : Nat}
    (hpl : SpqrKdfAuthPlacement pl) (hctx : ctx ⊢ SpqrKdfAuthCodeCtx pl)
    (hdeps : SpqrKdfAuthExtDeps F onExit pl ctx m allocSN allocZeroedSN deallocSN compressSN)
    (outPtr rootKeyVecPtr : BitVec 64) (rootKey : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hmax : 32 + rootKey.length ≤ MAX_MALLOC_REQ ∨ physAvail ≤ MAX_HEAP_PHYS_INIT)
    (hpn : authNewPhysNeed rootKey ≤ physNeed) (hsln : authNewSlotsNeed rootKey ≤ slotsNeed)
    (hupd_sn : 1392 + allocSN + allocZeroedSN + compressSN + deallocSN ≤ authUpdateSN)
    (hsn : 96 + Nat.max allocZeroedSN (Nat.max authUpdateSN deallocSN) ≤ stackNeed) :
    AbiCallOk onExit (pl.atomAddr authNewAtom.id) ctx
      (authNewSpec F m.Heap m.Block outPtr rootKeyVecPtr rootKey
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [authNewSpec]
  refine reaches_pull_pure_4th fun ⟨hx0, hx1, _hout_ne, _hout_al, hout48,
      _hvec_ne, _hvec_al, _hvec24, _hrk_lt62, hp_avail, hs_avail⟩ => ?_
  subst hx0 hx1
  have hmx32 : 32 + rootKey.length ≤ MAX_MALLOC_REQ := by
    rcases hmax with h | h; · exact h
    · by_contra hgt; have : authNewPhysNeed rootKey = MAX_HEAP_PHYS_INIT + 1 := by
        simp [authNewPhysNeed, hgt]
      omega
  have hp_eq : authNewPhysNeed rootKey =
      2 * mallocPhysCost 32 + authUpdatePhysNeed (32 + rootKey.length) := by
    simp [authNewPhysNeed, hmx32]
  have hcode := ctx_new hctx
  have _vs1 := hpl.ven_new_shim1; have _vaz1 := hpl.ven_new_allocz1
  have _vs2 := hpl.ven_new_shim2; have _vaz2 := hpl.ven_new_allocz2
  have _vupd := hpl.ven_new_upd; have _vfr := hpl.ven_new_free
  refine unpack_rootKey_vec m.Block rb.x1 rootKey fun rkCap rkPtr hrk_le _hc63 hrk_ne hrk_bnd => ?_
  sym_stack_alloc 96
  have hsn_sub : Nat.max allocZeroedSN (Nat.max authUpdateSN deallocSN) ≤ stackNeed - 96 := by omega
  simp only [Nat.max_le] at hsn_sub
  let sp1 := rb.sp - 96#64
  have hsp1_al : sp1.toNat % 8 = 0 := by
    dsimp only [sp1]
    rw [BitVec.toNat_sub_of_le (by change 96 ≤ rb.sp.toNat; exact hsp_bound),
        show (96#64 : BitVec 64).toNat = 96 from rfl]
    omega
  have hsp1_48 : sp1.toNat + 48 ≤ 2 ^ 64 := by
    dsimp only [sp1]; have _ := rb.sp.isLt
    rw [BitVec.toNat_sub_of_le (by change 96 ≤ rb.sp.toNat; exact hsp_bound)]
    change rb.sp.toNat - 96 + 48 ≤ 2 ^ 64; omega
  have hsp1_24 : sp1.toNat + 24 ≤ 2 ^ 64 := by omega
  have hsp24_24 : (sp1 + 24#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  sym_steps; sym_call hdeps.shim_ok; sym_steps
  have hp_az0 : mallocPhysCost (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat ≤ physAvail := by
    change mallocPhysCost 32 ≤ physAvail; rw [hp_eq] at hpn; omega
  have hs_az0 : mallocSlotsCost (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat ≤ slotsAvail := by
    change mallocSlotsCost 32 ≤ slotsAvail; dsimp [authNewSlotsNeed] at hsln; omega
  have hcap_az : allocZeroedSN ≤ stackNeed - 96 := by omega
  sym_call (hdeps.alloc_zeroed_ok physAvail slotsAvail)
  refine reaches_pull_pure_4th fun ⟨hbuf0_ne, _, _, hbuf0_bnd⟩ => ?_
  obtain ⟨buf0, hbuf0_eq⟩ := name_alloc_ptr hbuf0_ne
  rw [hbuf0_eq] at hbuf0_ne hbuf0_bnd ⊢; change buf0.toNat + 32 ≤ 2 ^ 64 at hbuf0_bnd
  sym_branch hbr_oom0
  · exfalso; rw [beq_iff_eq] at hbr_oom0; exact hbuf0_ne hbr_oom0
  · sym_steps; sym_call hdeps.shim_ok; sym_steps
    let pa1 := physAvail - mallocPhysCost 32; let sa1 := slotsAvail - mallocSlotsCost 32
    have hp_az1 : mallocPhysCost (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat ≤ pa1 := by
      change mallocPhysCost 32 ≤ pa1; dsimp [pa1]; rw [hp_eq] at hpn; omega
    have hs_az1 : mallocSlotsCost (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat ≤ sa1 := by
      change mallocSlotsCost 32 ≤ sa1; dsimp [sa1, authNewSlotsNeed] at hsln ⊢; omega
    sym_call (hdeps.alloc_zeroed_ok pa1 sa1)
    refine reaches_pull_pure_4th fun ⟨hbuf1_ne, _, _, hbuf1_bnd⟩ => ?_
    obtain ⟨buf1, hbuf1_eq⟩ := name_alloc_ptr hbuf1_ne
    rw [hbuf1_eq] at hbuf1_ne hbuf1_bnd ⊢; change buf1.toNat + 32 ≤ 2 ^ 64 at hbuf1_bnd
    sym_branch hbr_oom1
    · exfalso; rw [beq_iff_eq] at hbr_oom1; exact hbuf1_ne hbr_oom1
    · sym_steps
      have hdup32 : (mapSimdLanes true 64 0#128 fun _ =>
          BitVec.zeroExtend 128 32#64 &&& 18446744073709551615#128) =
          0x0000000000000020_0000000000000020#128 := by
        dsimp only [mapSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
      rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = 32#64 from rfl,
          show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl,
          hdup32, dup2d_32_bytes]
      have hs_lo := (ptsToU64_pair_eq sp1 32#64 buf0).symm
      have hs_mid := (ptsToU64_pair_eq (sp1 + 16#64) 32#64 32#64).symm
      have hs_hi := (ptsToU64_pair_eq (sp1 + 32#64) buf1 32#64).symm
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs_mid hs_hi
      have hpack0 := pack_zero32_vec (block := m.Block) hsp1_24 hbuf0_ne hbuf0_bnd
      have hpack1 := pack_zero32_vec (block := m.Block) hsp24_24 hbuf1_ne hbuf1_bnd
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack1
      let initAuth : Authenticator := { rootKey := List.replicate 32 0, macKey := List.replicate 32 0 }
      have hpack_auth :
          (ptsTo sp1 .full (leBytes64 32#64 ++ leBytes64 buf0) ∗
           ptsTo (sp1 + 16#64) .full (leBytes64 32#64 ++ leBytes64 32#64) ∗
           ptsTo (sp1 + 32#64) .full (leBytes64 buf1 ++ leBytes64 32#64) ∗
           ptsTo buf0 .full (List.replicate 32 0#8) ∗ m.Block buf0 32 ∗
           ptsTo buf1 .full (List.replicate 32 0#8) ∗ m.Block buf1 32) ⊢
            AuthenticatorOwn m.Block sp1 .full initAuth := by
        unfold AuthenticatorOwn; dsimp only [initAuth]
        sep_rw [hs_lo]; sep_rw [hs_mid]; sep_rw [hs_hi]; sep_rw [hpack0]; sep_rw [hpack1]
        exact pure_sepConj_intro_left hsp1_48 (by sep_cancel)
      refine reaches_mono_tail (by dsimp only [sp1] at hpack_auth; sep_rw [hpack_auth]; exact Entails.rfl) ?_
      let pa2 := pa1 - mallocPhysCost 32; let sa2 := sa1 - mallocSlotsCost 32
      have hinit_len : initAuth.rootKey.length = 32 := List.length_replicate
      have hmx_init : initAuth.rootKey.length + rootKey.length ≤ MAX_MALLOC_REQ := hinit_len ▸ hmx32
      have hp_upd : authUpdatePhysNeed (32 + rootKey.length) ≤ pa2 := by
        dsimp [pa2, pa1]; rw [hp_eq] at hpn; omega
      have hs_upd : authUpdateSlotsNeed (32 + rootKey.length) ≤ sa2 := by
        dsimp [sa2, sa1, authNewSlotsNeed] at hsln ⊢; omega
      have hcap_upd : authUpdateSN ≤ stackNeed - 96 := by omega
      sym_call (spqr_auth_update_sym_ok hpl hctx hdeps sp1 rkPtr .full initAuth 1#64 rootKey pa2 sa2
        (authUpdatePhysNeed (32 + rootKey.length)) (authUpdateSlotsNeed (32 + rootKey.length))
        authUpdateSN (by rw [hinit_len]) (by rw [hinit_len]) hupd_sn)
      refine reaches_open_budget_4th fun pa3 sa3 => ?_
      simp only [Carbon.sepConj_assoc]
      refine reaches_pull_pure_4th fun ⟨hpa3, hsa3⟩ => ?_
      rw [show initAuth.update F 1#64 rootKey = Authenticator.new F rootKey 1#64 from rfl]
      refine Reaches.mono_pre
        (P' := ctx ∗ regsOwn _ ∗ StackBelow sp1 (stackNeed - 96) ∗
          AuthenticatorOwn m.Block sp1 .full (Authenticator.new F rootKey 1#64) ∗
          (ptsToUninit rb.x0 48 ∗ ptsToU64 rb.x1 .full (BitVec.ofNat 64 rkCap) ∗
           ptsTo (rb.x1 + 8#64) .full (leBytes64 rkPtr ++ leBytes64 (BitVec.ofNat 64 rootKey.length)) ∗
           ptsTo rkPtr .full rootKey ∗
           (if rkCap = 0 then emp
            else ptsToUninit (rkPtr + BitVec.ofNat 64 rootKey.length) (rkCap - rootKey.length) ∗
              m.Block rkPtr rkCap) ∗
           ptsTo (sp1 + 48#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
           ptsTo (sp1 + 64#64) .full (leBytes64 rb.x21) ∗ ptsToUninit (sp1 + 72#64) 8 ∗
           ptsTo (sp1 + 80#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗ m.Heap pa3 sa3))
        (by dsimp only [sp1]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel) ?_
      refine reaches_reloc_4th
        (relocatable_authenticatorOwn m.Block (Authenticator.new F rootKey 1#64))
        hsp1_48 fun bs H hlen hrec => ?_
      have hsp1_split := ptsTo_48_split_add sp1 0#64 hlen
      simp only [BitVec.add_zero, BitVec.zero_add] at hsp1_split
      have hout_split := ptsToUninit_add (addr := rb.x0) (m := 32) (n := 16) (by decide)
      change ptsToUninit rb.x0 48 = (ptsToUninit rb.x0 32 ∗ ptsToUninit (rb.x0 + 32#64) 16) at hout_split
      rw [hsp1_split, hout_split]; dsimp only [sp1]; sym_steps
      have h48_out : (ptsTo rb.x0 .full
          (leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16)) ∗
          ptsTo (rb.x0 + 32#64) .full (leBytes128 (word128OfBytesLE bs 32))) ⊢
          ptsTo rb.x0 .full bs := by rw [ptsTo_48_from_32_16_at rb.x0 hlen]; exact Entails.rfl
      have hpack_out := hrec rb.x0 hout48
      have hd_sp48 := uninit48_of_3x16 (rb.sp - 96#64)
        (leBytes128 (word128OfBytesLE bs 0)) (leBytes128 (word128OfBytesLE bs 16))
        (leBytes128 (word128OfBytesLE bs 32)) rfl rfl rfl
      have hd_vec24 := uninit24_of_hdr rb.x1 (BitVec.ofNat 64 rkCap) rkPtr (BitVec.ofNat 64 rootKey.length)
      refine reaches_mono_tail (by sep_rw [h48_out]; sep_rw [hpack_out]; exact Entails.rfl) ?_
      refine Reaches.bupd_left (by sep_rw [hd_sp48]; sep_rw [hd_vec24]; sep_frame; exact bupd_intro _) ?_
      by_cases hrk_z : rkCap = 0
      · have hrk_nil : rootKey = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp only [hrk_z, hrk_nil, ptsTo_nil, ↓reduceIte]
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl]
        sym_steps; sym_stack_free; sym_ret
        refine Entails.trans ?_ (bupd_intro _)
        refine Entails.trans ?_ (sepExists_intro _ pa3)
        refine Entails.trans ?_ (sepExists_intro _ sa3)
        refine pure_sepConj_intro_left
          ⟨by dsimp [pa2, pa1] at *; rw [hp_eq] at hpn; omega,
           by dsimp [sa2, sa1, authNewSlotsNeed] at *; omega⟩ (by sep_cancel)
      · simp only [hrk_z, ↓reduceIte]; sym_branch hbr_rk0
        · exfalso; rw [beq_iff_eq] at hbr_rk0; exact ofNat64_ne_zero hrk_z (by omega) hbr_rk0
        · have hd_rk := spqrByteVec_buf_to_uninit rkPtr rootKey rkCap hrk_le (by omega)
          refine Reaches.bupd_left (by sep_rw [hd_rk]; sep_frame; exact bupd_intro _) ?_
          sym_steps; sym_stack_free
          have hcap_free : deallocSN ≤ stackNeed := by omega
          sym_call (hdeps.dealloc_ok rkPtr rkCap pa3 sa3)
          let pa4 := pa3 + freePhysRefund rkCap
          refine Entails.trans ?_ (sepExists_intro _ pa4)
          refine Entails.trans ?_ (sepExists_intro _ sa3)
          refine pure_sepConj_intro_left
            ⟨by dsimp [pa4, pa2, pa1] at *; rw [hp_eq] at hpn; omega,
             by dsimp [sa2, sa1, authNewSlotsNeed] at *; omega⟩ (by dsimp only [pa4]; sep_cancel)

/-- `SpqrInitApiDeps.auth_new_ok` adapter for any `MallocngIface` with `pa ≤ MAX_HEAP_PHYS_INIT`. -/
theorem auth_new_for_init_deps_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress} {m : MallocngIface onExit pl}
    {allocSN allocZeroedSN deallocSN compressSN authUpdateSN authNewSN : Nat}
    (hpl : SpqrKdfAuthPlacement pl) (hctx : ctx ⊢ SpqrKdfAuthCodeCtx pl)
    (hdeps : SpqrKdfAuthExtDeps F onExit pl ctx m allocSN allocZeroedSN deallocSN compressSN)
    (hheap_max : ∀ pa sa : Nat, m.Heap pa sa ⊢ ⌜pa ≤ MAX_HEAP_PHYS_INIT⌝)
    (hupd_sn : 1392 + allocSN + allocZeroedSN + compressSN + deallocSN ≤ authUpdateSN)
    (hsn : 96 + Nat.max allocZeroedSN (Nat.max authUpdateSN deallocSN) ≤ authNewSN)
    (outPtr vecPtr : BitVec 64) (rk : List (BitVec 8)) (pa sa : Nat)
    (_ho_ne : outPtr ≠ 0#64) (_ho_al : outPtr.toNat % 8 = 0) (_ho48 : outPtr.toNat + 48 ≤ 2 ^ 64)
    (_hv_ne : vecPtr ≠ 0#64) (_hv_al : vecPtr.toNat % 8 = 0) (_hv24 : vecPtr.toNat + 24 ≤ 2 ^ 64) :
    AbiCallOk onExit (pl.atomAddr authNewAtom.id) ctx
      (authNewSpec F m.Heap m.Block outPtr vecPtr rk pa sa
        (authNewPhysNeed rk) (authNewSlotsNeed rk) authNewSN) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  refine Reaches.assert_pure
    (by unfold authNewSpec; dsimp only; refine Entails.trans ?_ (hheap_max pa sa); sep_cancel)
    fun (hpa_max : pa ≤ MAX_HEAP_PHYS_INIT) => ?_
  exact (auth_new_atom_ok hpl hctx hdeps outPtr vecPtr rk pa sa
    (authNewPhysNeed rk) (authNewSlotsNeed rk) authNewSN
    (Or.inr hpa_max) (Nat.le_refl _) (Nat.le_refl _) hupd_sn hsn) rb authNewSN hsp (Nat.le_refl _)

end LibsignalBinary.Proofs.Spqr.KdfAuth
