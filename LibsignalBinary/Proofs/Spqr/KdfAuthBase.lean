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
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RawVecBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KdfPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KdfExpandPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KdfConcat -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KdfConcat3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KdfUpdateBase -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `kdf::hkdf_to_vec` & `Authenticator::mac_hdr` Base Contracts (`KdfAuthBase`)

Defines `.rodata` extraction and external `libcrux_hmac::hmac` (`Algorithm::Sha256`, `Some(32)`)
call contracts, and proves `0-sorry` `AbiCallOk` contracts for:
- `spqr::kdf::hkdf_to_vec` (`hkdfToVecAtom`, `spqrHkdfToVecSym`) parameterized by `hkdf_to_slice`
  (closed end-to-end in `KdfAuth.lean`), and
- `<spqr::authenticator::Authenticator>::mac_hdr` (`authMacHdrAtom`, `spqrAuthMacHdrSym`)
in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.KdfAuthBase

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs
  emp ptsTo ptsToU64 ptsToUninit ptsTo_nil ptsTo_append ptsToUninit_zero
  ptsTo_uninit_of_full Reaches bupd_intro sepExists_intro pure_sepConj_intro_left sepConj_elim_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (CALLOC_ALLZEROP_ZERO_MAX MallocngIface freeBlockBudgetSpec
  freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost freePhysRefund)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.RustStd (
  rustAllocSym rustAllocZeroedSym rustDeallocSym rustNoAllocShimSym
  rustNoAllocShimSpec rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  rdlAllocZeroedSpec rdlAllocZeroedSpec_frameX16 rdlAllocZeroedSpec_frameX30
)
open CryptoGames.HMAC (ShaState toBEBytes hmacWith)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch Authenticator hkdfMaxOkmLen hkdfToSliceUnchecked hkdfToVecUnchecked length_hmacWith
)
open LibsignalBinary.Proofs.Spqr.Defs (
  spqrAuthMacHdrSym spqrHkdfToVecSym extMemcpySym extLibcruxHmacSym SpqrByteVecOwn AuthenticatorOwn
)
open LibsignalBinary.Proofs.Spqr.RawVecBase (ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Spqr.KdfPure (lanon_140_eq_hdrLabel leBytes64_rev64_eq_toBEBytes8)
open LibsignalBinary.Proofs.Spqr.KdfExpandPure (hkdfToSliceUnchecked_eq_expandTail length_hkdfExpandTail)
open LibsignalBinary.Proofs.Spqr.KdfConcat (
  sliceConcatAtom optAllocPhysCost optAllocSlotsCost SpqrExactByteVecOwn spqrExactByteVecOwn_to_vec
  max_malloc_req_lt_pow63 bit63_false_of_lt_pow63 ofNat64_ne_zero
  readSlice_leBytes64_pair ldp_pair_fst ldp_pair_snd pack_exact_sret
)
open LibsignalBinary.Proofs.Spqr.KdfConcat3 (
  sliceConcat3ExactSpec sliceConcat3ExactSpec_frameX16 sliceConcat3ExactSpec_frameX30
  slice_concat3_exact_atom_ok
)
open LibsignalBinary.Proofs.Spqr.KdfUpdateBase (
  hkdfToSliceAtom hkdfToSliceSpec hkdfToSliceSpec_frameX16 hkdfToSliceSpec_frameX30
)
open LibsignalBinary.Generated.Spqr (
  rNvNtCs9vWyNfiRYgx_4spqr3kdf11hkdf_to_vecAtom
  rNvMs1_NtCs9vWyNfiRYgx_4spqr13authenticatorNtB5_13Authenticator7mac_hdrAtom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_140Atom
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  rdlAllocZeroedSpec_frameX16 rdlAllocZeroedSpec_frameX30 freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 sliceConcat3ExactSpec_frameX16 sliceConcat3ExactSpec_frameX30
  hkdfToSliceSpec_frameX16 hkdfToSliceSpec_frameX30 readSlice_leBytes64_pair

abbrev hkdfToVecAtom := rNvNtCs9vWyNfiRYgx_4spqr3kdf11hkdf_to_vecAtom
abbrev authMacHdrAtom := rNvMs1_NtCs9vWyNfiRYgx_4spqr13authenticatorNtB5_13Authenticator7mac_hdrAtom
abbrev lanon140Atom := lanon_ee2a7c9dd87421076c4efda6f1cccc03_140Atom

/-! ## 1. `.rodata` Materialization & `libcrux_hmac::hmac` (`Some(32)`) Contract -/
/-- Duplicate a persistent `RODataAtomLoaded` resource from `ctx` as `.discarded` `ptsTo`. -/
theorem with_roData_ptsTo {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx] {atom : Carbon.ObjLink.ObjDataAtom} {pl : LinkPlacement}
    {post : BitVec 64 → SepProp} (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hnorel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by decide)
    (hk : (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48 →
      Reaches onExit pc ((ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) ∗ R) post) :
    Reaches onExit pc (ctx ∗ R) post := by
  have hb : ctx ⊢ ⌜(pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ :=
    hro.trans ((Carbon.ObjLink.roDataAtomLoaded_bounds atom pl).trans
      (Carbon.pure_elim fun h => Carbon.pure_intro h.2))
  have hp : ctx ⊢ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes :=
    hro.trans (Carbon.ObjLink.roDataAtomLoaded_noRelocs hnorel hlen)
  have hctx2 : ctx ⊢ ⌜(pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗ ctx :=
    Entails.trans (by rw [← Carbon.pers_dup ctx]; exact Entails.rfl)
      (Carbon.sepConj_mono hb Entails.rfl)
  have hctx3 : ctx ⊢ (⌜(pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗ ctx) ∗
      ptsTo (pl.atomAddr atom.id) .discarded atom.bytes :=
    Entails.trans (by rw [← Carbon.pers_dup ctx]; exact Entails.rfl)
      (Carbon.sepConj_mono hctx2 hp)
  have hpre : (ctx ∗ R) ⊢ ⌜(pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗
      ((ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) ∗ R) := by
    sep_rw [hctx3]; sep_cancel
  exact Reaches.mono_pre hpre (Reaches.pure_left hk)

/-- Peak physical heap budget of `libcrux_hmac::hmac` (`3 × 64` B scratch + `32` B tag). -/
@[expose] def libcruxHmacPhysCost : Nat := 3 * mallocPhysCost 64 + mallocPhysCost 32

/-- Peak `mallocng` slot budget of `libcrux_hmac::hmac`. -/
@[expose] def libcruxHmacSlotsCost : Nat := 3 * mallocSlotsCost 64 + mallocSlotsCost 32

/-- `AbiSpec` for `_RNvCshkD2QSGMpml_12libcrux_hmac4hmac` on `Algorithm::Sha256` (`w0 = 0`, `Some(32)`). -/
@[expose] def libcruxHmacSha256CallSpec (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8))
    (dataPtr : BitVec 64) (dqData : Dfrac) (data : List (BitVec 8)) (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = 0#32 ∧ rb.x1 = keyPtr ∧ rb.x2.toNat = key.length ∧ key.length < 2 ^ 32 ∧
      keyPtr.toNat + key.length ≤ 2 ^ 64 ∧ rb.x3 = dataPtr ∧ rb.x4.toNat = data.length ∧
      data.length < 2 ^ 32 ∧ dataPtr.toNat + data.length ≤ 2 ^ 64 ∧
      (rb.x5.truncate 32 &&& 1#32 = 1#32 ∧ rb.x6 = 32#64) ∧
      rb.x8 = sretPtr ∧ sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      libcruxHmacPhysCost ≤ physAvail ∧ libcruxHmacSlotsCost ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗ ptsTo keyPtr dqKey key ∗ ptsTo dataPtr dqData data ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ outPtr : BitVec 64,
      ⌜outPtr ≠ 0#64 ∧ outPtr.toNat % 16 = 0 ∧ outPtr.toNat + 32 ≤ USER_VA_LIMIT ∧
        outPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToU64 sretPtr .full 32#64 ∗ ptsToU64 (sretPtr + 8#64) .full outPtr ∗
      ptsToU64 (sretPtr + 16#64) .full 32#64 ∗
      ptsTo outPtr .full (hmacWith F key data) ∗ block outPtr 32 ∗
      ptsTo keyPtr dqKey key ∗ ptsTo dataPtr dqData data ∗
      heap (physAvail - libcruxHmacPhysCost) (slotsAvail - libcruxHmacSlotsCost)

@[simp] theorem libcruxHmacSha256CallSpec_frameX16 (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8))
    (dataPtr : BitVec 64) (dqData : Dfrac) (data : List (BitVec 8)) (pa sa sn : Nat) :
    (libcruxHmacSha256CallSpec F heap block sretPtr keyPtr dqKey key dataPtr dqData data pa sa sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem libcruxHmacSha256CallSpec_frameX30 (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8))
    (dataPtr : BitVec 64) (dqData : Dfrac) (data : List (BitVec 8)) (pa sa sn : Nat) :
    (libcruxHmacSha256CallSpec F heap block sretPtr keyPtr dqKey key dataPtr dqData data pa sa sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

attribute [local simp] libcruxHmacSha256CallSpec_frameX16 libcruxHmacSha256CallSpec_frameX30

theorem reaches_pull_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  LibsignalBinary.Proofs.Spqr.RawVecBase.reaches_pure_4th hk

theorem pack_exact_sret_u64 {block : BitVec 64 → Nat → SepProp}
    {sret bufPtr : BitVec 64} {bs : List (BitVec 8)}
    (hsret24 : sret.toNat + 24 ≤ 2 ^ 64) (hlt63 : bs.length < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsToU64 sret .full (BitVec.ofNat 64 bs.length) ∗ ptsToU64 (sret + 8#64) .full bufPtr ∗
      ptsToU64 (sret + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      (if bs.length = 0 then emp else ptsTo bufPtr .full bs ∗ block bufPtr bs.length)) ⊢
    SpqrExactByteVecOwn block sret .full bs := by
  unfold SpqrExactByteVecOwn
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hsret24, hlt63, hne, hbnd⟩ ?_
  by_cases hz : bs.length = 0 <;> simp only [hz, ↓reduceIte] <;> sep_cancel

theorem add_sub_off (a b c d : BitVec 64) (h : b - c = d) : a + b - c = a + d := by
  subst h; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_sub]; omega

/-! ## 2. `spqr::kdf::hkdf_to_vec` (`hkdfToVecAtom`, `spqrHkdfToVecSym`) -/

/-- Exact-capacity `AbiSpec` for `spqr::kdf::hkdf_to_vec(salt @ x0/x1, ikm @ x2/x3, info @ x4/x5,
okm_len @ x6, sret @ x8)`. -/
@[expose] def hkdfToVecExactSpec (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (saltPtr ikmPtr infoPtr sretPtr : BitVec 64) (dqSalt dqIkm dqInfo : Dfrac)
    (salt ikm info : List (BitVec 8)) (okmLen : Nat)
    (physAvail slotsAvail allocZeroedStackNeed compressStackNeed : Nat) : AbiSpec where
  stackNeed := 1232 + allocZeroedStackNeed + compressStackNeed
  pre := fun rb =>
    ⌜rb.x0 = saltPtr ∧ rb.x1 = BitVec.ofNat 64 salt.length ∧
      rb.x2 = ikmPtr ∧ rb.x3 = BitVec.ofNat 64 ikm.length ∧
      rb.x4 = infoPtr ∧ rb.x5 = BitVec.ofNat 64 info.length ∧
      rb.x6 = BitVec.ofNat 64 okmLen ∧ rb.x8 = sretPtr ∧
      salt.length < 2 ^ 60 ∧ ikm.length < 2 ^ 60 ∧ info.length < 2 ^ 60 ∧
      okmLen ≤ hkdfMaxOkmLen ∧ okmLen ≤ MAX_MALLOC_REQ ∧
      saltPtr.toNat + salt.length ≤ 2 ^ 64 ∧ ikmPtr.toNat + ikm.length ≤ 2 ^ 64 ∧
      infoPtr.toNat + info.length ≤ 2 ^ 64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      optAllocPhysCost okmLen ≤ physAvail ∧ optAllocSlotsCost okmLen ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗ ptsTo saltPtr dqSalt salt ∗ ptsTo ikmPtr dqIkm ikm ∗
    ptsTo infoPtr dqInfo info ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    SpqrExactByteVecOwn block sretPtr .full (hkdfToVecUnchecked F salt ikm info okmLen) ∗
    ptsTo saltPtr dqSalt salt ∗ ptsTo ikmPtr dqIkm ikm ∗ ptsTo infoPtr dqInfo info ∗
    heap (physAvail - optAllocPhysCost okmLen) (slotsAvail - optAllocSlotsCost okmLen)

@[simp] theorem hkdfToVecExactSpec_frameX16 (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (saltPtr ikmPtr infoPtr sretPtr : BitVec 64) (dqSalt dqIkm dqInfo : Dfrac)
    (salt ikm info : List (BitVec 8)) (okmLen pa sa azsn csn : Nat) :
    (hkdfToVecExactSpec F heap block saltPtr ikmPtr infoPtr sretPtr dqSalt dqIkm dqInfo
      salt ikm info okmLen pa sa azsn csn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem hkdfToVecExactSpec_frameX30 (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (saltPtr ikmPtr infoPtr sretPtr : BitVec 64) (dqSalt dqIkm dqInfo : Dfrac)
    (salt ikm info : List (BitVec 8)) (okmLen pa sa azsn csn : Nat) :
    (hkdfToVecExactSpec F heap block saltPtr ikmPtr infoPtr sretPtr dqSalt dqIkm dqInfo
      salt ikm info okmLen pa sa azsn csn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `SpqrByteVecOwn` `AbiSpec` for `spqr::kdf::hkdf_to_vec` (`spqrHkdfToVecSym`), matching
`Cli.SpqrSendExtSpqrSpecs.hkdfToVecCallSpec`. -/
@[expose] def hkdfToVecSpec (F : ShaState → List (BitVec 8) → ShaState)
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
      salt.length < 2 ^ 60 ∧ ikm.length < 2 ^ 60 ∧ info.length < 2 ^ 60 ∧
      saltPtr.toNat + salt.length ≤ 2 ^ 64 ∧ ikmPtr.toNat + ikm.length ≤ 2 ^ 64 ∧
      infoPtr.toNat + info.length ≤ 2 ^ 64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      okmLen ≤ hkdfMaxOkmLen ∧ okmLen ≤ MAX_MALLOC_REQ ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗ ptsTo saltPtr dqSalt salt ∗ ptsTo ikmPtr dqIkm ikm ∗
    ptsTo infoPtr dqInfo info ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      SpqrByteVecOwn block sretPtr .full (hkdfToVecUnchecked F salt ikm info okmLen) ∗
      ptsTo saltPtr dqSalt salt ∗ ptsTo ikmPtr dqIkm ikm ∗ ptsTo infoPtr dqInfo info ∗
      heap physAfter slotsAfter

@[simp] theorem hkdfToVecSpec_frameX16 (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (saltPtr ikmPtr infoPtr sretPtr : BitVec 64) (dqSalt dqIkm dqInfo : Dfrac)
    (salt ikm info : List (BitVec 8)) (okmLen pa sa pn sln sn : Nat) :
    (hkdfToVecSpec F heap block saltPtr ikmPtr infoPtr sretPtr dqSalt dqIkm dqInfo
      salt ikm info okmLen pa sa pn sln sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem hkdfToVecSpec_frameX30 (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (saltPtr ikmPtr infoPtr sretPtr : BitVec 64) (dqSalt dqIkm dqInfo : Dfrac)
    (salt ikm info : List (BitVec 8)) (okmLen pa sa pn sln sn : Nat) :
    (hkdfToVecSpec F heap block saltPtr ikmPtr infoPtr sretPtr dqSalt dqIkm dqInfo
      salt ikm info okmLen pa sa pn sln sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

set_option maxHeartbeats 400000 in
theorem hkdf_to_vec_exact_of_slice_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaState → List (BitVec 8) → ShaState)
    (m : MallocngIface onExit pl)
    (saltPtr ikmPtr infoPtr sretPtr : BitVec 64) (dqSalt dqIkm dqInfo : Dfrac)
    (salt ikm info : List (BitVec 8)) (okmLen : Nat)
    (physAvail slotsAvail allocZeroedStackNeed compressStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded hkdfToVecAtom pl)
    (hven_shim : pl.veneerAt hkdfToVecAtom.id 0x54 = none)
    (hven_allocz : pl.veneerAt hkdfToVecAtom.id 0x64 = none)
    (hven_slice : pl.veneerAt hkdfToVecAtom.id 0xb8 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (hallocz : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocZeroedSpec m.Heap m.Block CALLOC_ALLZEROP_ZERO_MAX physAvail slotsAvail allocZeroedStackNeed))
    (hslice : ∀ (pa sa : Nat) (okmPtr : BitVec 64),
      AbiCallOk onExit (pl.atomAddr hkdfToSliceAtom.id) ctx
        (hkdfToSliceSpec F (m.Heap pa sa) saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo
          salt ikm info okmLen compressStackNeed)) :
    AbiCallOk onExit (pl.atomAddr hkdfToVecAtom.id) ctx
      (hkdfToVecExactSpec F m.Heap m.Block saltPtr ikmPtr infoPtr sretPtr dqSalt dqIkm dqInfo
        salt ikm info okmLen physAvail slotsAvail allocZeroedStackNeed compressStackNeed) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [hkdfToVecExactSpec]
  refine reaches_pull_pure_4th fun ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx8,
      hsalt_lt, hikm_lt, hinfo_lt, hokm_le, hokm_max,
      hsalt_bnd, hikm_bnd, hinfo_bnd, hsret_al, hsret24, hphys, hslots⟩ => ?_
  subst hx0 hx2 hx4 hx8
  have hokm63 : okmLen < 2 ^ 63 := Nat.lt_of_le_of_lt hokm_max max_malloc_req_lt_pow63
  have hokm64 : okmLen < 2 ^ 64 := by omega
  have hlen_slice : ∀ n, (hkdfToSliceUnchecked F salt ikm info n).length = n := fun n => by
    rw [hkdfToSliceUnchecked_eq_expandTail, length_hkdfExpandTail]
  have hlen_out : (hkdfToVecUnchecked F salt ikm info okmLen).length = okmLen := hlen_slice okmLen
  sym_stack_alloc 96
  sym_steps
  rw [hx1, hx3, hx5, hx6]
  sym_branch hbr_tbz
  · -- `tbz x6, #63, 0x34` taken
    by_cases hz : okmLen = 0
    · subst hz
      sym_steps
      sym_stack_free
      simp only [ldp_pair_fst, ldp_pair_snd]
      have hs0_pure : rb.x0 = rb.x0 ∧ BitVec.ofNat 64 salt.length = BitVec.ofNat 64 salt.length ∧
          rb.x2 = rb.x2 ∧ BitVec.ofNat 64 ikm.length = BitVec.ofNat 64 ikm.length ∧
          rb.x4 = rb.x4 ∧ BitVec.ofNat 64 info.length = BitVec.ofNat 64 info.length ∧
          BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 ∧ (0#64 : BitVec 64) = BitVec.ofNat 64 0 ∧
          salt.length < 2 ^ 60 ∧ ikm.length < 2 ^ 60 ∧ info.length < 2 ^ 60 ∧
          0 ≤ hkdfMaxOkmLen ∧
          rb.x0.toNat + salt.length ≤ 2 ^ 64 ∧ rb.x2.toNat + ikm.length ≤ 2 ^ 64 ∧
          rb.x4.toNat + info.length ≤ 2 ^ 64 ∧ (1#64 : BitVec 64).toNat + 0 ≤ 2 ^ 64 :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         hsalt_lt, hikm_lt, hinfo_lt, by decide,
         hsalt_bnd, hikm_bnd, hinfo_bnd, by decide⟩
      have hsl0 := hslice physAvail slotsAvail 1#64
      refine Reaches.mono_pre (P' := ptsToUninit 1#64 0 ∗ _)
        (by rw [ptsToUninit_zero 1#64, Carbon.emp_sepConj]; exact Entails.rfl) ?_
      sym_call hsl0
      have hout_nil : hkdfToSliceUnchecked F salt ikm info 0 = [] :=
        List.eq_nil_of_length_eq_zero (hlen_slice 0)
      have hvec_nil : hkdfToVecUnchecked F salt ikm info 0 = [] := hout_nil
      rw [hout_nil, hvec_nil, ptsTo_nil]
      have hpack := pack_exact_sret_u64 (block := m.Block) (sret := rb.x8)
        (bufPtr := 1#64) (bs := []) hsret24 (by decide) (by decide) (by decide)
      simp only [List.length_nil, ↓reduceIte, Carbon.sepConj_emp] at hpack
      have hsret_split := (ptsToU64_pair_eq rb.x8 0#64 1#64).symm
      try rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl]
      sep_rw [hsret_split]
      sep_rw [hpack]
      sep_cancel
    · sym_branch hbr_cbz
      · exfalso
        rw [beq_iff_eq] at hbr_cbz
        exact ofNat64_ne_zero hz hokm64 hbr_cbz
      · -- `okmLen > 0` (`+0x38 .. +0xb8`)
        have h1_okm : 1 ≤ okmLen := by omega
        have hcost_p : optAllocPhysCost okmLen = mallocPhysCost okmLen := by
          simp [optAllocPhysCost, hz]
        have hcost_s : optAllocSlotsCost okmLen = mallocSlotsCost okmLen := by
          simp [optAllocSlotsCost, hz]
        have hokm_nat : (BitVec.ofNat 64 okmLen).toNat = okmLen := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hokm64]
        sym_steps
        sym_call hshim
        sym_steps
        have haz_pure : 1 ≤ (BitVec.ofNat 64 okmLen).toNat ∧
            (BitVec.ofNat 64 okmLen).toNat ≤ CALLOC_ALLZEROP_ZERO_MAX ∧
            (1#64 : BitVec 64).toNat ≤ 16 ∧
            (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 okmLen).toNat ∧
            mallocPhysCost (BitVec.ofNat 64 okmLen).toNat ≤ physAvail ∧
            mallocSlotsCost (BitVec.ofNat 64 okmLen).toNat ≤ slotsAvail := by
          rw [hokm_nat, show (1#64 : BitVec 64).toNat = 1 from rfl]
          exact ⟨h1_okm, Nat.le_trans hokm_le (by decide), by decide, h1_okm, hcost_p ▸ hphys, hcost_s ▸ hslots⟩
        sym_call hallocz
        refine reaches_pull_pure_4th fun ⟨hbuf_ne, _hbuf_al, _hbuf_va, hbuf_bnd⟩ => ?_
        obtain ⟨buf, hbuf_eq⟩ := LibsignalBinary.Proofs.Spqr.KdfConcat.name_alloc_ptr hbuf_ne
        rw [hbuf_eq] at hbuf_ne hbuf_bnd ⊢
        rw [hokm_nat] at hbuf_bnd ⊢
        sym_branch hbr_oom
        · exfalso; rw [beq_iff_eq] at hbr_oom; exact hbuf_ne hbr_oom
        · have hdeg : ptsTo buf .full (List.replicate okmLen 0#8) ⊢
              |==> ptsToUninit buf okmLen := by
            have hl : (List.replicate okmLen 0#8).length = okmLen := List.length_replicate
            conv => rhs; rw [← hl]
            exact ptsTo_uninit_of_full buf (List.replicate okmLen 0#8)
          refine Reaches.bupd_left (by sep_rw [hdeg]; sep_frame; try exact bupd_intro _) ?_
          sym_steps
          sym_stack_free
          simp only [ldp_pair_fst, ldp_pair_snd]
          have hsl := hslice (physAvail - mallocPhysCost okmLen) (slotsAvail - mallocSlotsCost okmLen) buf
          sym_call hsl
          have hsret_split := (ptsToU64_pair_eq rb.x8 (BitVec.ofNat 64 okmLen) buf).symm
          have hpack := pack_exact_sret_u64 (block := m.Block) (sret := rb.x8)
            (bufPtr := buf) (bs := hkdfToVecUnchecked F salt ikm info okmLen) hsret24
            (by rw [hlen_out]; exact hokm63) hbuf_ne (by rw [hlen_out]; exact hbuf_bnd)
          simp only [hlen_out, hz, ↓reduceIte] at hpack
          rw [hcost_p, hcost_s]
          sep_rw [hsret_split]
          sep_rw [hpack]
          sep_cancel
  · exfalso
    rw [bit63_false_of_lt_pow63 hokm63] at hbr_tbz
    simp at hbr_tbz

theorem hkdf_to_vec_of_slice_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaState → List (BitVec 8) → ShaState)
    (m : MallocngIface onExit pl)
    (saltPtr ikmPtr infoPtr sretPtr : BitVec 64) (dqSalt dqIkm dqInfo : Dfrac)
    (salt ikm info : List (BitVec 8)) (okmLen : Nat)
    (physAvail slotsAvail physNeed slotsNeed allocZeroedStackNeed compressStackNeed stackNeed : Nat)
    (hpn : optAllocPhysCost okmLen ≤ physNeed)
    (hsln : optAllocSlotsCost okmLen ≤ slotsNeed)
    (hsn : 1232 + allocZeroedStackNeed + compressStackNeed ≤ stackNeed)
    (hcode : ctx ⊢ CodeAtomLoaded hkdfToVecAtom pl)
    (hven_shim : pl.veneerAt hkdfToVecAtom.id 0x54 = none)
    (hven_allocz : pl.veneerAt hkdfToVecAtom.id 0x64 = none)
    (hven_slice : pl.veneerAt hkdfToVecAtom.id 0xb8 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (hallocz : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocZeroedSpec m.Heap m.Block CALLOC_ALLZEROP_ZERO_MAX physAvail slotsAvail allocZeroedStackNeed))
    (hslice : ∀ (pa sa : Nat) (okmPtr : BitVec 64),
      AbiCallOk onExit (pl.atomAddr hkdfToSliceAtom.id) ctx
        (hkdfToSliceSpec F (m.Heap pa sa) saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo
          salt ikm info okmLen compressStackNeed)) :
    AbiCallOk onExit (pl.atomAddr hkdfToVecAtom.id) ctx
      (hkdfToVecSpec F m.Heap m.Block saltPtr ikmPtr infoPtr sretPtr dqSalt dqIkm dqInfo
        salt ikm info okmLen physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  refine AbiCallOk.conseq
    (spec := hkdfToVecExactSpec F m.Heap m.Block saltPtr ikmPtr infoPtr sretPtr
      dqSalt dqIkm dqInfo salt ikm info okmLen physAvail slotsAvail
      allocZeroedStackNeed compressStackNeed)
    hsn (fun rb => ?_) (fun _ _ => ?_)
    (hkdf_to_vec_exact_of_slice_ok F m saltPtr ikmPtr infoPtr sretPtr dqSalt dqIkm dqInfo
      salt ikm info okmLen physAvail slotsAvail allocZeroedStackNeed compressStackNeed
      hcode hven_shim hven_allocz hven_slice hshim hallocz hslice)
  · dsimp only [hkdfToVecSpec, hkdfToVecExactSpec]
    apply Carbon.pure_sepConj_elim_left
    intro ⟨h0, h1, h2, h3, h4, h5, h6, h8, hsl, hil, hnl, hsb, hib, hnb, hsa, hs24, hle, hmx, hp, hs⟩
    exact pure_sepConj_intro_left
      ⟨h0, h1, h2, h3, h4, h5, h6, h8, hsl, hil, hnl, hle, hmx, hsb, hib, hnb, hsa, hs24,
       Nat.le_trans hpn hp, Nat.le_trans hsln hs⟩ Entails.rfl
  · dsimp only [hkdfToVecExactSpec, hkdfToVecSpec]
    refine Entails.trans ?_ (sepExists_intro _ (physAvail - optAllocPhysCost okmLen))
    refine Entails.trans ?_ (sepExists_intro _ (slotsAvail - optAllocSlotsCost okmLen))
    refine pure_sepConj_intro_left ⟨by omega, by omega⟩ ?_
    sep_rw [spqrExactByteVecOwn_to_vec]
    exact Entails.rfl

/-! ## 3. `<spqr::authenticator::Authenticator>::mac_hdr` (`authMacHdrAtom`, `spqrAuthMacHdrSym`) -/

/-- Peak physical heap budget of `Authenticator::mac_hdr` on `hdr`. -/
@[expose] def authMacHdrPhysNeed (hdrLen : Nat) : Nat := mallocPhysCost (41 + hdrLen) + libcruxHmacPhysCost

/-- Peak `mallocng` slot budget of `Authenticator::mac_hdr` on `hdr`. -/
@[expose] def authMacHdrSlotsNeed (hdrLen : Nat) : Nat := mallocSlotsCost (41 + hdrLen) + libcruxHmacSlotsCost

/-- `AbiSpec` for `Authenticator::mac_hdr(&self @ x0, ep @ x1, hdr @ x2/x3, sret @ x8)`
(`spqrAuthMacHdrSym`), aligned with `Cli.SpqrSendExtSpqrSpecs.authMacHdrCallSpec`. -/
@[expose] def authMacHdrSpec (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr hdrPtr sretPtr : BitVec 64) (dqSelf dqHdr : Dfrac)
    (auth : Authenticator) (ep : Epoch) (hdr mac : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = ep ∧ rb.x2 = hdrPtr ∧ rb.x3 = BitVec.ofNat 64 hdr.length ∧
      rb.x8 = sretPtr ∧ auth.macHdr F ep hdr = .ok mac ∧
      selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x30 ≤ 2 ^ 64 ∧ hdrPtr.toNat + hdr.length ≤ 2 ^ 64 ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      41 + hdr.length ≤ MAX_MALLOC_REQ ∧ physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗ AuthenticatorOwn block selfPtr dqSelf auth ∗
    ptsTo hdrPtr dqHdr hdr ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      SpqrByteVecOwn block sretPtr .full mac ∗ AuthenticatorOwn block selfPtr dqSelf auth ∗
      ptsTo hdrPtr dqHdr hdr ∗ heap physAfter slotsAfter

@[simp] theorem authMacHdrSpec_frameX16 (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr hdrPtr sretPtr : BitVec 64) (dqSelf dqHdr : Dfrac)
    (auth : Authenticator) (ep : Epoch) (hdr mac : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (authMacHdrSpec F heap block selfPtr hdrPtr sretPtr dqSelf dqHdr auth ep hdr mac
      pa sa pn sln sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem authMacHdrSpec_frameX30 (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr hdrPtr sretPtr : BitVec 64) (dqSelf dqHdr : Dfrac)
    (auth : Authenticator) (ep : Epoch) (hdr mac : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (authMacHdrSpec F heap block selfPtr hdrPtr sretPtr dqSelf dqHdr auth ep hdr mac
      pa sa pn sln sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem spqrByteVec_expose_borrow (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    SpqrByteVecOwn block hdrPtr dq bs ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64 ∧ bufPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗
        ptsTo (hdrPtr + 8#64) dq (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
        ptsTo bufPtr dq bs ∗
        (if cap = 0 then emp
         else if dq = .full then
           ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
         else emp) := by
  unfold SpqrByteVecOwn
  apply Carbon.sepExists_elim; intro cap
  apply Carbon.sepExists_elim; intro bufPtr
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  apply Carbon.pure_sepConj_elim_left; intro ⟨h24, hle, hc63, hne, hbnd⟩
  refine pure_sepConj_intro_left ⟨h24, hle, hc63, hne, hbnd, by omega⟩ ?_
  have hpair : (ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 bs.length)) =
      ptsTo (hdrPtr + 8#64) dq (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) := by
    have ha : hdrPtr + 16#64 = (hdrPtr + 8#64) + 8#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha]
    exact (ptsTo_append (addr := hdrPtr + 8#64) (dq := dq)
      (bs1 := leBytes64 bufPtr) (bs2 := leBytes64 (BitVec.ofNat 64 bs.length))
      (by simp [leBytes64])).symm
  by_cases hz : cap = 0
  · have hbs0 : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz; subst hbs0
    simp only [↓reduceIte, ptsTo_nil]
    sep_rw [hpair]; sep_cancel
  · simp only [hz, ↓reduceIte]
    sep_rw [hpair]; sep_cancel

theorem spqrByteVec_restore_borrow (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (cap : Nat)
    (h24 : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hle : bs.length ≤ cap) (hc63 : cap < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗
      ptsTo (hdrPtr + 8#64) dq (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
      ptsTo bufPtr dq bs ∗
      (if cap = 0 then emp
       else if dq = .full then
         ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
       else emp)) ⊢
      SpqrByteVecOwn block hdrPtr dq bs := by
  unfold SpqrByteVecOwn
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨h24, hle, hc63, hne, hbnd⟩ ?_
  have hpair : ptsTo (hdrPtr + 8#64) dq (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) =
      (ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
        ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 bs.length)) := by
    have ha : hdrPtr + 16#64 = (hdrPtr + 8#64) + 8#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha]
    exact ptsTo_append (addr := hdrPtr + 8#64) (dq := dq)
      (bs1 := leBytes64 bufPtr) (bs2 := leBytes64 (BitVec.ofNat 64 bs.length))
      (by simp [leBytes64])
  by_cases hz : cap = 0
  · have hbs0 : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz; subst hbs0
    simp only [↓reduceIte, ptsTo_nil]
    sep_rw [hpair]; sep_cancel
  · simp only [hz, ↓reduceIte]
    sep_rw [hpair]; sep_cancel

theorem with_authenticator_macKey {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac) (auth : Authenticator)
    (hk : ∀ (macCap : Nat) (macKeyPtr : BitVec 64),
      (selfPtr + 24#64).toNat + 24 ≤ 2 ^ 64 → auth.macKey.length ≤ macCap →
      macCap < 2 ^ 63 → macKeyPtr ≠ 0#64 → macKeyPtr.toNat + macCap ≤ 2 ^ 64 →
      macKeyPtr.toNat + auth.macKey.length ≤ 2 ^ 64 →
      Reaches onExit pc (P ∗ SpqrByteVecOwn block selfPtr dq auth.rootKey ∗
        ptsToU64 (selfPtr + 24#64) dq (BitVec.ofNat 64 macCap) ∗
        ptsTo (selfPtr + 32#64) dq
          (leBytes64 macKeyPtr ++ leBytes64 (BitVec.ofNat 64 auth.macKey.length)) ∗
        ptsTo macKeyPtr dq auth.macKey ∗
        (if macCap = 0 then emp
         else if dq = .full then
           ptsToUninit (macKeyPtr + BitVec.ofNat 64 auth.macKey.length)
             (macCap - auth.macKey.length) ∗ block macKeyPtr macCap
         else emp) ∗ R) post) :
    Reaches onExit pc (P ∗ AuthenticatorOwn block selfPtr dq auth ∗ R) post := by
  have hexp : AuthenticatorOwn block selfPtr dq auth ⊢
      ∃ₛ macCap : Nat, ∃ₛ macKeyPtr : BitVec 64,
        ⌜(selfPtr + 24#64).toNat + 24 ≤ 2 ^ 64 ∧ auth.macKey.length ≤ macCap ∧
          macCap < 2 ^ 63 ∧ macKeyPtr ≠ 0#64 ∧ macKeyPtr.toNat + macCap ≤ 2 ^ 64 ∧
          macKeyPtr.toNat + auth.macKey.length ≤ 2 ^ 64⌝ ∗
        SpqrByteVecOwn block selfPtr dq auth.rootKey ∗
        ptsToU64 (selfPtr + 24#64) dq (BitVec.ofNat 64 macCap) ∗
        ptsTo (selfPtr + 32#64) dq
          (leBytes64 macKeyPtr ++ leBytes64 (BitVec.ofNat 64 auth.macKey.length)) ∗
        ptsTo macKeyPtr dq auth.macKey ∗
        (if macCap = 0 then emp
         else if dq = .full then
           ptsToUninit (macKeyPtr + BitVec.ofNat 64 auth.macKey.length)
             (macCap - auth.macKey.length) ∗ block macKeyPtr macCap
         else emp) := by
    unfold AuthenticatorOwn
    apply Carbon.pure_sepConj_elim_left; intro _
    have hb := spqrByteVec_expose_borrow block (selfPtr + 24#64) dq auth.macKey
    have ha32 : (selfPtr + 24#64) + 8#64 = selfPtr + 32#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha32] at hb
    refine Entails.trans (Carbon.sepConj_mono_right _ hb) ?_
    rw [Carbon.sepExists_sepConj_right]
    refine Carbon.sepExists_mono fun macCap => ?_
    rw [Carbon.sepExists_sepConj_right]
    refine Carbon.sepExists_mono fun macKeyPtr => ?_
    sep_cancel
  refine Reaches.mono_pre (P' := ∃ₛ macCap : Nat, ∃ₛ macKeyPtr : BitVec 64,
      P ∗ (⌜(selfPtr + 24#64).toNat + 24 ≤ 2 ^ 64 ∧ auth.macKey.length ≤ macCap ∧
        macCap < 2 ^ 63 ∧ macKeyPtr ≠ 0#64 ∧ macKeyPtr.toNat + macCap ≤ 2 ^ 64 ∧
        macKeyPtr.toNat + auth.macKey.length ≤ 2 ^ 64⌝ ∗
      SpqrByteVecOwn block selfPtr dq auth.rootKey ∗
      ptsToU64 (selfPtr + 24#64) dq (BitVec.ofNat 64 macCap) ∗
      ptsTo (selfPtr + 32#64) dq
        (leBytes64 macKeyPtr ++ leBytes64 (BitVec.ofNat 64 auth.macKey.length)) ∗
      ptsTo macKeyPtr dq auth.macKey ∗
      (if macCap = 0 then emp
       else if dq = .full then
         ptsToUninit (macKeyPtr + BitVec.ofNat 64 auth.macKey.length)
           (macCap - auth.macKey.length) ∗ block macKeyPtr macCap
       else emp)) ∗ R)
    (Entails.trans (Carbon.sepConj_mono_right P (Carbon.sepConj_mono_left R hexp)) ?_) ?_
  · rw [Carbon.sepExists_sepConj_left, Carbon.sepExists_sepConj_right]
    refine Carbon.sepExists_mono fun macCap => ?_
    rw [Carbon.sepExists_sepConj_left, Carbon.sepExists_sepConj_right]
    exact Entails.rfl
  · apply Reaches.exists_left; intro macCap
    apply Reaches.exists_left; intro macKeyPtr
    have hcont : Reaches onExit pc
        (⌜(selfPtr + 24#64).toNat + 24 ≤ 2 ^ 64 ∧ auth.macKey.length ≤ macCap ∧
          macCap < 2 ^ 63 ∧ macKeyPtr ≠ 0#64 ∧ macKeyPtr.toNat + macCap ≤ 2 ^ 64 ∧
          macKeyPtr.toNat + auth.macKey.length ≤ 2 ^ 64⌝ ∗ _) post :=
      Reaches.pure_left fun ⟨h1, h2, h3, h4, h5, h6⟩ => hk macCap macKeyPtr h1 h2 h3 h4 h5 h6
    exact Reaches.mono_pre (by sep_cancel) hcont

theorem reaches_open_5th {α : Type} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D rest : SepProp} {Q : α → Prop} {F : α → SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ x : α, Q x → Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ F x ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ (∃ₛ x : α, ⌜Q x⌝ ∗ F x) ∗ rest) post := by
  refine Reaches.mono_pre (P' := ∃ₛ x : α, ⌜Q x⌝ ∗ (A ∗ B ∗ C ∗ D ∗ F x ∗ rest)) ?_
    (Reaches.exists_left fun x => Reaches.pure_left (hk x))
  rw [Carbon.sepExists_sepConj_left]
  simp only [Carbon.sepExists_sepConj_right]
  exact Carbon.sepExists_mono fun _ => by sep_cancel

private theorem macHdr_ok_facts {F : ShaState → List (BitVec 8) → ShaState}
    {auth : Authenticator} {ep : Epoch} {hdr mac : List (BitVec 8)}
    (hok : auth.macHdr F ep hdr = .ok mac) :
    auth.macKey.length < 2 ^ 32 ∧
      (Authenticator.hdrLabel ++ toBEBytes 8 ep ++ hdr).length < 2 ^ 32 ∧
      mac = hmacWith F auth.macKey (Authenticator.hdrLabel ++ toBEBytes 8 ep ++ hdr) := by
  unfold Authenticator.macHdr at hok
  dsimp only at hok
  split_ifs at hok with hcond
  cases hok
  refine ⟨hcond.1, hcond.2, ?_⟩
  unfold Authenticator.macHdrUnchecked
  exact List.take_of_length_le (Nat.le_of_eq (length_hmacWith F _ _))

set_option maxHeartbeats 400000 in
theorem auth_mac_hdr_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl)
    (selfPtr hdrPtr sretPtr : BitVec 64) (dqSelf dqHdr : Dfrac)
    (auth : Authenticator) (ep : Epoch) (hdr mac : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed allocStackNeed hmacStackNeed freeStackNeed stackNeed : Nat)
    (hpn : authMacHdrPhysNeed hdr.length ≤ physNeed)
    (hsln : authMacHdrSlotsNeed hdr.length ≤ slotsNeed)
    (hsn : 208 + allocStackNeed + hmacStackNeed + freeStackNeed ≤ stackNeed)
    (hcode : ctx ⊢ CodeAtomLoaded authMacHdrAtom pl)
    (hcode_cat : ctx ⊢ CodeAtomLoaded sliceConcatAtom pl)
    (hro_140 : ctx ⊢ RODataAtomLoaded lanon140Atom pl)
    (hven_cat_shim : pl.veneerAt sliceConcatAtom.id 0x5c = none) (hven_cat_alloc : pl.veneerAt sliceConcatAtom.id 0x68 = none)
    (hven_cat_mc0 : pl.veneerAt sliceConcatAtom.id 0xa8 = none) (hven_cat_mc1 : pl.veneerAt sliceConcatAtom.id 0xe0 = none)
    (hven_cat_mc2 : pl.veneerAt sliceConcatAtom.id 0x11c = none) (hven_cat : pl.veneerAt authMacHdrAtom.id 0x4c = none)
    (hven_hmac : pl.veneerAt authMacHdrAtom.id 0x6c = none) (hven_free : pl.veneerAt authMacHdrAtom.id 0x80 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block pa sa allocStackNeed))
    (hmemcpy : ∀ (dq : Dfrac) (src : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec dq src))
    (hhmac : ∀ (keyPtr dataPtr : BitVec 64) (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr extLibcruxHmacSym) ctx
        (libcruxHmacSha256CallSpec F m.Heap m.Block sretPtr keyPtr dqSelf auth.macKey
          dataPtr .full (Authenticator.hdrLabel ++ toBEBytes 8 ep ++ hdr) pa sa hmacStackNeed))
    (hfree : ∀ (ptr : BitVec 64) (req pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa freeStackNeed)) :
    AbiCallOk onExit (pl.atomAddr authMacHdrAtom.id) ctx
      (authMacHdrSpec F m.Heap m.Block selfPtr hdrPtr sretPtr dqSelf dqHdr
        auth ep hdr mac physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  refine AbiCallOk.conseq
    (spec := authMacHdrSpec F m.Heap m.Block selfPtr hdrPtr sretPtr dqSelf dqHdr
      auth ep hdr mac physAvail slotsAvail physNeed slotsNeed
      (208 + allocStackNeed + hmacStackNeed + freeStackNeed))
    hsn (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [authMacHdrSpec]
  refine reaches_pull_pure_4th fun ⟨hx0, hx1, hx2, hx3, hx8, hok,
      _hself_al, hself48, hhdr_bnd, hsret_ne, hsret_al, hsret24,
      hmax_tot, hp_avail, hs_avail⟩ => ?_
  subst hx0 hx1 hx2 hx8
  obtain ⟨hk_lt32, hd_lt32, hmac_eq⟩ := macHdr_ok_facts hok
  dsimp only [authMacHdrPhysNeed, authMacHdrSlotsNeed] at hpn hsln
  refine with_roData_ptsTo hro_140 rfl (by decide) fun hro_bnd => ?_
  rw [lanon_140_eq_hdrLabel]
  have hcode' :
      (ctx ∗ ptsTo (pl.atomAddr lanon140Atom.id) .discarded Authenticator.hdrLabel) ⊢
        CodeAtomLoaded authMacHdrAtom pl :=
    Entails.trans (sepConj_elim_left _ _) hcode
  -- Unpack `AuthenticatorOwn` to expose `auth.macKey` (`macCap`, `macKeyPtr`) at `rb.x0 + 24`
  have ha32 : (rb.x0 + 24#64) + 8#64 = rb.x0 + 32#64 := by rw [BitVec.add_assoc]; rfl
  refine Reaches.mono_pre (P' := (ctx ∗ ptsTo (pl.atomAddr lanon140Atom.id) .discarded
      Authenticator.hdrLabel ∗ Carbon.regsOwn rb ∗
      Carbon.StackBelow rb.sp (208 + allocStackNeed + hmacStackNeed + freeStackNeed) ∗
      ptsToUninit rb.x8 24) ∗ AuthenticatorOwn m.Block rb.x0 dqSelf auth ∗
      (ptsTo rb.x2 dqHdr hdr ∗ m.Heap physAvail slotsAvail)) (by sep_cancel) ?_
  refine with_authenticator_macKey m.Block rb.x0 dqSelf auth
    fun macCap macKeyPtr hmac24 hmac_le hmac_c63 hmac_ne hmac_cap_bnd hmac_bnd => ?_
  refine Reaches.mono_pre (P' := (ctx ∗ ptsTo (pl.atomAddr lanon140Atom.id) .discarded
      Authenticator.hdrLabel) ∗ Carbon.regsOwn rb ∗
      Carbon.StackBelow rb.sp (208 + allocStackNeed + hmacStackNeed + freeStackNeed) ∗
      ptsToUninit rb.x8 24 ∗ SpqrByteVecOwn m.Block rb.x0 dqSelf auth.rootKey ∗
      ptsToU64 (rb.x0 + 24#64) dqSelf (BitVec.ofNat 64 macCap) ∗
      ptsTo (rb.x0 + 32#64) dqSelf
        (leBytes64 macKeyPtr ++ leBytes64 (BitVec.ofNat 64 auth.macKey.length)) ∗
      ptsTo macKeyPtr dqSelf auth.macKey ∗
      (if macCap = 0 then emp
       else if dqSelf = .full then
         ptsToUninit (macKeyPtr + BitVec.ofNat 64 auth.macKey.length)
           (macCap - auth.macKey.length) ∗ m.Block macKeyPtr macCap
       else emp) ∗ ptsTo rb.x2 dqHdr hdr ∗ m.Heap physAvail slotsAvail) (by sep_cancel) ?_
  sym_stack_alloc 112
  have hsp1_bnd : (rb.sp - 112#64).toNat + 112 ≤ 2 ^ 64 := by
    have _ := rb.sp.isLt
    rw [BitVec.toNat_sub_of_le (by change 112 ≤ rb.sp.toNat; exact hsp_bound)]
    change rb.sp.toNat - 112 + 112 ≤ 2 ^ 64; omega
  sym_steps
  rw [hx3]
  try rw [add_sub_off (rb.sp - 112#64) 80#64 8#64 72#64 rfl]
  try rw [show BitVec.ofNat 64 (80 + 18446744073709551608) = 72#64 from rfl]
  try rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 33#64) = 33#64 from rfl]
  try rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 from rfl]
  try rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 3#64) = 3#64 from rfl]
  rw [leBytes64_rev64_eq_toBEBytes8 rb.x1]
  -- Split the three 16-byte `stp` slice descriptors at `sp1 + 24`, `sp1 + 40`, `sp1 + 56`
  have hs0_p := (ptsToU64_pair_eq ((rb.sp - 112#64) + 24#64) (pl.atomAddr lanon140Atom.id) 33#64).symm
  have hs1_p := (ptsToU64_pair_eq ((rb.sp - 112#64) + 40#64) ((rb.sp - 112#64) + 72#64) 8#64).symm
  have hs2_p := (ptsToU64_pair_eq ((rb.sp - 112#64) + 56#64) rb.x2 (BitVec.ofNat 64 hdr.length)).symm
  try simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs0_p hs1_p hs2_p
  refine Reaches.mono_pre (by sep_rw [hs0_p]; sep_rw [hs1_p]; sep_rw [hs2_p]; exact Entails.rfl) ?_
  -- Call `sliceConcat3ExactSpec` at `+0x4c`
  let s0 := Authenticator.hdrLabel
  let s1 := toBEBytes 8 rb.x1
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
    rw [hs0_len]
    have : lanon140Atom.size = 33 := by decide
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
    .full .discarded .full dqHdr s0 s1 hdr physAvail slotsAvail allocStackNeed
    hcode_cat hven_cat_shim hven_cat_alloc hven_cat_mc0 hven_cat_mc1 hven_cat_mc2
    hshim (halloc physAvail slotsAvail) hmemcpy
  sym_call hcat
  -- Unpack `SpqrExactByteVecOwn` at `sp1`
  unfold SpqrExactByteVecOwn
  have hlen_ct : (s0 ++ s1 ++ hdr).length = tot := by dsimp [tot]; simp [Nat.add_assoc]
  simp only [hlen_ct, htot_pos, ↓reduceIte]
  refine reaches_open_5th fun catPtr ⟨_hsp1_24, _htot63, hcat_ne, hcat_bnd⟩ => ?_
  have hcat_pair := ptsToU64_pair_eq ((rb.sp - 112#64) + 8#64) catPtr (BitVec.ofNat 64 tot)
  have ha16 : ((rb.sp - 112#64) + 8#64) + 8#64 = (rb.sp - 112#64) + 16#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [ha16] at hcat_pair
  refine Reaches.mono_pre (by sep_rw [hcat_pair]; exact Entails.rfl) ?_
  sym_steps
  -- Call `libcrux_hmac::hmac` at `+0x6c`
  let pa1 := physAvail - optAllocPhysCost tot
  let sa1 := slotsAvail - optAllocSlotsCost tot
  have hk_nat : (BitVec.ofNat 64 auth.macKey.length).toNat = auth.macKey.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have htot_nat0 : (BitVec.ofNat 64 tot).toNat = tot := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : tot < 2 ^ 64)]
  simp only [List.length_append] at hd_lt32
  have htot_nat : (BitVec.ofNat 64 tot).toNat = (s0 ++ s1 ++ hdr).length :=
    htot_nat0.trans hlen_ct.symm
  have hcat_bnd' : catPtr.toNat + (s0 ++ s1 ++ hdr).length ≤ 2 ^ 64 := hlen_ct ▸ hcat_bnd
  have hcat_bnd2 : catPtr.toNat + (Authenticator.hdrLabel.length +
      (toBEBytes 8 rb.x1).length + hdr.length) ≤ 2 ^ 64 := by
    dsimp [tot, s0, s1] at hcat_bnd; omega
  have hp_hmac : libcruxHmacPhysCost ≤ pa1 := by dsimp [pa1]; rw [hcost_p]; omega
  have hs_hmac : libcruxHmacSlotsCost ≤ sa1 := by dsimp [sa1]; rw [hcost_s]; omega
  have hcall_hmac := hhmac macKeyPtr catPtr pa1 sa1
  sym_call hcall_hmac
  refine reaches_open_5th fun outPtr ⟨hout_ne, _hout_al, _hout_va, hout_bnd⟩ => ?_
  -- Load `[sp]` (`tot ≠ 0`) and call `__rust_dealloc(catPtr, tot, 1)` at `+0x80`
  dsimp only [ptsToU64]
  sym_steps
  sym_branch hbr_free0
  · exfalso
    rw [beq_iff_eq] at hbr_free0
    exact ofNat64_ne_zero htot_pos (by omega : tot < 2 ^ 64) hbr_free0
  · have hdeg_cat : ptsTo catPtr .full (s0 ++ s1 ++ hdr) ⊢ |==> ptsToUninit catPtr tot := by
      conv => rhs; rw [← hlen_ct]
      exact ptsTo_uninit_of_full catPtr (s0 ++ s1 ++ hdr)
    refine Reaches.bupd_left (by sep_rw [hdeg_cat]; sep_frame; try exact bupd_intro _) ?_
    sym_steps
    have hcall_free := hfree catPtr tot (pa1 - libcruxHmacPhysCost) (sa1 - libcruxHmacSlotsCost)
    sym_call hcall_free
    sym_steps
    sym_stack_free
    sym_ret
    -- Pack `SpqrByteVecOwn` at `rb.x8` and restore `AuthenticatorOwn` at `rb.x0`
    let pa2 := pa1 - libcruxHmacPhysCost + freePhysRefund tot
    let sa2 := sa1 - libcruxHmacSlotsCost
    have hrestore := spqrByteVec_restore_borrow m.Block (rb.x0 + 24#64) macKeyPtr dqSelf
      auth.macKey macCap hmac24 hmac_le hmac_c63 hmac_ne hmac_cap_bnd
    rw [ha32] at hrestore
    have hmac_len : mac.length = 32 := by rw [hmac_eq]; exact length_hmacWith F _ _
    have hpack_mac := pack_exact_sret_u64 (block := m.Block) (sret := rb.x8)
      (bufPtr := outPtr) (bs := mac) hsret24 (by rw [hmac_len]; decide) hout_ne
      (by rw [hmac_len]; omega)
    simp only [hmac_len, show ¬ (32 : Nat) = 0 by decide, ↓reduceIte] at hpack_mac
    rw [← hmac_eq]
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_ (sepExists_intro _ pa2)
    refine Entails.trans ?_ (sepExists_intro _ sa2)
    refine pure_sepConj_intro_left
      ⟨by dsimp [pa2, pa1]; rw [hcost_p]; omega, by dsimp [sa2, sa1]; rw [hcost_s]; omega⟩ ?_
    unfold AuthenticatorOwn
    sep_rw [hrestore]
    sep_rw [hpack_mac]; sep_rw [spqrExactByteVecOwn_to_vec]
    refine Entails.trans ?_
      (Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_left _ (pure_sepConj_intro_left hself48 Entails.rfl)))
    sep_cancel

/-- Exported symbol-addressed contract for `spqrAuthMacHdrSym` (`Authenticator::mac_hdr`). -/
theorem auth_mac_hdr_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl)
    (selfPtr hdrPtr sretPtr : BitVec 64) (dqSelf dqHdr : Dfrac)
    (auth : Authenticator) (ep : Epoch) (hdr mac : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed allocStackNeed hmacStackNeed freeStackNeed stackNeed : Nat)
    (hsym : pl.symAddr spqrAuthMacHdrSym = pl.atomAddr authMacHdrAtom.id)
    (hpn : authMacHdrPhysNeed hdr.length ≤ physNeed)
    (hsln : authMacHdrSlotsNeed hdr.length ≤ slotsNeed)
    (hsn : 208 + allocStackNeed + hmacStackNeed + freeStackNeed ≤ stackNeed)
    (hcode : ctx ⊢ CodeAtomLoaded authMacHdrAtom pl)
    (hcode_cat : ctx ⊢ CodeAtomLoaded sliceConcatAtom pl)
    (hro_140 : ctx ⊢ RODataAtomLoaded lanon140Atom pl)
    (hven_cat_shim : pl.veneerAt sliceConcatAtom.id 0x5c = none) (hven_cat_alloc : pl.veneerAt sliceConcatAtom.id 0x68 = none)
    (hven_cat_mc0 : pl.veneerAt sliceConcatAtom.id 0xa8 = none) (hven_cat_mc1 : pl.veneerAt sliceConcatAtom.id 0xe0 = none)
    (hven_cat_mc2 : pl.veneerAt sliceConcatAtom.id 0x11c = none) (hven_cat : pl.veneerAt authMacHdrAtom.id 0x4c = none)
    (hven_hmac : pl.veneerAt authMacHdrAtom.id 0x6c = none) (hven_free : pl.veneerAt authMacHdrAtom.id 0x80 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block pa sa allocStackNeed))
    (hmemcpy : ∀ (dq : Dfrac) (src : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec dq src))
    (hhmac : ∀ (keyPtr dataPtr : BitVec 64) (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr extLibcruxHmacSym) ctx
        (libcruxHmacSha256CallSpec F m.Heap m.Block sretPtr keyPtr dqSelf auth.macKey
          dataPtr .full (Authenticator.hdrLabel ++ toBEBytes 8 ep ++ hdr) pa sa hmacStackNeed))
    (hfree : ∀ (ptr : BitVec 64) (req pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa freeStackNeed)) :
    AbiCallOk onExit (pl.symAddr spqrAuthMacHdrSym) ctx
      (authMacHdrSpec F m.Heap m.Block selfPtr hdrPtr sretPtr dqSelf dqHdr
        auth ep hdr mac physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [hsym]
  exact auth_mac_hdr_atom_ok F m selfPtr hdrPtr sretPtr dqSelf dqHdr auth ep hdr mac
    physAvail slotsAvail physNeed slotsNeed allocStackNeed hmacStackNeed freeStackNeed stackNeed
    hpn hsln hsn hcode hcode_cat hro_140
    hven_cat_shim hven_cat_alloc hven_cat_mc0 hven_cat_mc1 hven_cat_mc2
    hven_cat hven_hmac hven_free hshim halloc hmemcpy hhmac hfree

end LibsignalBinary.Proofs.Spqr.KdfAuthBase
