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
public import LibsignalBinary.Proofs.Spqr.KdfUpdateBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KdfAuthBase -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `Authenticator::update` Base Contract (`KdfAuthUpdate`)

Proves `auth_update_of_slice_ok` (`authUpdateSpec`) for
`<spqr::authenticator::Authenticator>::update` (`authUpdateAtom`, `spqrAuthUpdateSym`)
parameterized by `hkdf_to_slice` (closed in `KdfAuth.lean`) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.KdfAuthUpdate

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs
  emp ptsTo ptsToU64 ptsToUninit ptsTo_nil ptsTo_append ptsToUninit_add
  ptsTo_uninit_of_full Reaches bupd_intro sepExists_intro pure_sepConj_intro_left sepConj_elim_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (CALLOC_ALLZEROP_ZERO_MAX MallocngIface freeBlockBudgetSpec
  freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost freePhysRefund
)
open VerifiedLibraries.MuslRust (
  memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open VerifiedLibraries.RustStd (
  rustAllocSym rustAllocZeroedSym rustDeallocSym rustNoAllocShimSym
  rustNoAllocShimSpec rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  rdlAllocZeroedSpec rdlAllocZeroedSpec_frameX16 rdlAllocZeroedSpec_frameX30
)
open CryptoGames.HMAC (ShaState toBEBytes)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch Authenticator hkdfToSliceUnchecked hkdfToVecUnchecked
)
open LibsignalBinary.Proofs.Spqr.Defs (
  extMemcpySym SpqrByteVecOwn AuthenticatorOwn
)
open LibsignalBinary.Proofs.Spqr.RawVecBase (ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Spqr.KdfPure (
  cst32_off0_eq_zeros32 lanon_138_eq_updateLabel leBytes64_rev64_eq_toBEBytes8
)
open LibsignalBinary.Proofs.Spqr.KdfExpandPure (
  hkdfToSliceUnchecked_eq_expandTail length_hkdfExpandTail
)
open LibsignalBinary.Proofs.Spqr.KdfConcat (
  sliceConcatAtom optAllocPhysCost optAllocSlotsCost SpqrExactByteVecOwn spqrExactByteVecOwn_to_vec
  sliceConcat2ExactSpec sliceConcat2ExactSpec_frameX16 sliceConcat2ExactSpec_frameX30
  slice_concat2_exact_atom_ok ofNat64_ne_zero readSlice_leBytes64_pair ldp_pair_fst ldp_pair_snd
  name_alloc_ptr
)
open LibsignalBinary.Proofs.Spqr.KdfUpdateBase (
  hkdfToSliceAtom hkdfToSliceSpec hkdfToSliceSpec_frameX16 hkdfToSliceSpec_frameX30
  leBytes128_readSlice32_0 leBytes128_readSlice32_16 readSlice_append_adj readSlice_zero_full
)
open LibsignalBinary.Proofs.Spqr.KdfAuthBase (
  with_roData_ptsTo reaches_pull_pure_4th pack_exact_sret_u64 add_sub_off
  spqrByteVec_expose_borrow with_authenticator_macKey
)
open LibsignalBinary.Generated.Spqr (
  rNvMs1_NtCs9vWyNfiRYgx_4spqr13authenticatorNtB5_13Authenticator6updateAtom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_138Atom cst32_off0Atom
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  rdlAllocZeroedSpec_frameX16 rdlAllocZeroedSpec_frameX30
  freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  sliceConcat2ExactSpec_frameX16 sliceConcat2ExactSpec_frameX30
  hkdfToSliceSpec_frameX16 hkdfToSliceSpec_frameX30
  readSlice_leBytes64_pair

abbrev authUpdateAtom :=
  rNvMs1_NtCs9vWyNfiRYgx_4spqr13authenticatorNtB5_13Authenticator6updateAtom

abbrev lanon138Atom := lanon_ee2a7c9dd87421076c4efda6f1cccc03_138Atom

/-! ## 1. Heap Budgets, `AbiSpec`, & Separation-Logic Framing Helpers -/

/-- Peak physical heap budget of `Authenticator::update` on `ikmLen = auth.rootKey.length + k.length`. -/
@[expose] def authUpdatePhysNeed (ikmLen : Nat) : Nat :=
  optAllocPhysCost ikmLen + mallocPhysCost 53 + mallocPhysCost 64 + 2 * mallocPhysCost 32

/-- Peak `mallocng` slot budget of `Authenticator::update` on `ikmLen = auth.rootKey.length + k.length`. -/
@[expose] def authUpdateSlotsNeed (ikmLen : Nat) : Nat :=
  optAllocSlotsCost ikmLen + mallocSlotsCost 53 + mallocSlotsCost 64 + 2 * mallocSlotsCost 32

/-- `AbiSpec` for `Authenticator::update(&mut self @ x0, ep @ x1, k @ x2/x3)` (`spqrAuthUpdateSym`),
definitionally matching `ChunkedRecvDeps.authUpdateCallSpec` and
`Cli.SpqrSendExtSpqrSpecs.authUpdateCallSpec`. -/
@[expose] def authUpdateSpec (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr kPtr : BitVec 64) (dqK : Dfrac)
    (auth : Authenticator) (ep : Epoch) (k : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = ep ∧ rb.x2 = kPtr ∧ rb.x3 = BitVec.ofNat 64 k.length ∧
      selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
      kPtr.toNat + k.length ≤ 2 ^ 64 ∧
      auth.rootKey.length + k.length ≤ MAX_MALLOC_REQ ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    AuthenticatorOwn block selfPtr .full auth ∗
    ptsTo kPtr dqK k ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      AuthenticatorOwn block selfPtr .full (auth.update F ep k) ∗
      ptsTo kPtr dqK k ∗
      heap physAfter slotsAfter

@[simp] theorem authUpdateSpec_frameX16 (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr kPtr : BitVec 64) (dqK : Dfrac)
    (auth : Authenticator) (ep : Epoch) (k : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (authUpdateSpec F heap block selfPtr kPtr dqK auth ep k pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem authUpdateSpec_frameX30 (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr kPtr : BitVec 64) (dqK : Dfrac)
    (auth : Authenticator) (ep : Epoch) (k : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (authUpdateSpec F heap block selfPtr kPtr dqK auth ep k pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem max_malloc_req_lt_pow60 : MAX_MALLOC_REQ < 2 ^ 60 := by decide

private theorem copy32_ldp_stp {bs : List (BitVec 8)} (hbs : bs.length = 32) :
    leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 0 32) 0) ++
      leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 0 32) 16) = bs := by
  rw [leBytes128_readSlice32_0 (by omega), leBytes128_readSlice32_16 (by omega),
    readSlice_append_adj (by omega), readSlice_zero_full hbs]

private theorem copy32_ldp_stp_direct {bs : List (BitVec 8)} (hbs : bs.length = 32) :
    leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) = bs := by
  conv => lhs; rw [← readSlice_zero_full hbs]
  exact copy32_ldp_stp hbs

private theorem read64_leBytes64 (w : BitVec 64) :
    word64OfBytesLE (Carbon.Pure.readSlice (leBytes64 w) 0 8) 0 = w := by
  have h : Carbon.Pure.readSlice (leBytes64 w) 0 8 = leBytes64 w := by
    unfold Carbon.Pure.readSlice Arm64.leBytes64; rfl
  rw [h]; simp

private theorem spqrByteVec_buf_to_uninit (bufPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (hle : bs.length ≤ cap) (hcap : cap ≤ 2 ^ 64 := by omega) :
    (ptsTo bufPtr .full bs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
      |==> ptsToUninit bufPtr cap := by
  have hd := ptsTo_uninit_of_full bufPtr bs
  refine Entails.trans (Carbon.sepConj_mono_left _ hd) ?_
  refine Entails.trans (Carbon.bupd_frame_r _ _) ?_
  have hm : (ptsToUninit bufPtr bs.length ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) =
      ptsToUninit bufPtr cap := by
    have hc : bs.length + (cap - bs.length) = cap := by omega
    conv => rhs; rw [← hc]
    exact (ptsToUninit_add (addr := bufPtr) (m := bs.length) (n := cap - bs.length)
      (by omega)).symm
  rw [hm]; exact Entails.rfl

private theorem hdr24_to_uninit16_8 (p : BitVec 64) (w0 : BitVec 64) (bs16 : List (BitVec 8))
    (h16 : bs16.length = 16) :
    (ptsToU64 p .full w0 ∗ ptsTo (p + 8#64) .full bs16) ⊢
      |==> (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 8) := by
  have hm : (ptsToU64 p .full w0 ∗ ptsTo (p + 8#64) .full bs16) =
      ptsTo p .full (leBytes64 w0 ++ bs16) :=
    (ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w0) (bs2 := bs16)
      (by simp [leBytes64, h16])).symm
  rw [hm]
  have hd := ptsTo_uninit_of_full p (leBytes64 w0 ++ bs16)
  have hl : (leBytes64 w0 ++ bs16).length = 16 + 8 := by simp [leBytes64, h16]
  rw [hl, ptsToUninit_add (addr := p) (m := 16) (n := 8) (by decide)] at hd
  exact hd

private theorem hdr24_u64_to_uninit16_8 (p : BitVec 64) (w0 w1 w2 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ⊢
      |==> (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 8) := by
  have hp := ptsToU64_pair_eq (p + 8#64) w1 w2
  have ha : (p + 8#64) + 8#64 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha] at hp
  rw [hp]
  exact hdr24_to_uninit16_8 p w0 (leBytes64 w1 ++ leBytes64 w2) (by simp [leBytes64])

private theorem pair_u64_to_uninit16 (p : BitVec 64) (w0 w1 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1) ⊢ |==> ptsToUninit p 16 := by
  rw [ptsToU64_pair_eq p w0 w1]
  have hd := ptsTo_uninit_of_full p (leBytes64 w0 ++ leBytes64 w1)
  have hl : (leBytes64 w0 ++ leBytes64 w1).length = 16 := by simp [leBytes64]
  rw [hl] at hd
  exact hd

private theorem reaches_open_6th {α : Type} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D E rest : SepProp} {Q : α → Prop} {F : α → SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ x : α, Q x → Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E ∗ F x ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E ∗ (∃ₛ x : α, ⌜Q x⌝ ∗ F x) ∗ rest) post := by
  refine Reaches.mono_pre (P' := ∃ₛ x : α, ⌜Q x⌝ ∗ (A ∗ B ∗ C ∗ D ∗ E ∗ F x ∗ rest)) ?_
    (Reaches.exists_left fun x => Reaches.pure_left (hk x))
  rw [Carbon.sepExists_sepConj_left]
  simp only [Carbon.sepExists_sepConj_right]
  exact Carbon.sepExists_mono fun _ => by sep_cancel

private theorem reaches_pull_pure_6th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D E rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)

private theorem reaches_join_free {onExit : ProcessOutcome → Prop}
    (pc_join : BitVec 64) (dropped kept : SepProp)
    {pc_cur : BitVec 64} {Pctx R frame : SepProp}
    {rb_cur : MachineRegs} {heap : Nat → Nat → SepProp} {pa_cur sa : Nat}
    {post : BitVec 64 → SepProp}
    (hsplit : R ⊢ dropped ∗ heap pa_cur sa ∗ frame)
    (hbranches :
      (∀ (pa : Nat) (rb_j : MachineRegs),
        pa_cur ≤ pa → Carbon.CalleeSavedPreserved rb_cur rb_j →
        Reaches onExit pc_join (Pctx ∗ Carbon.regsOwn rb_j ∗ kept ∗ heap pa sa ∗ frame) post) →
      Reaches onExit pc_cur (Pctx ∗ Carbon.regsOwn rb_cur ∗ dropped ∗ heap pa_cur sa ∗ frame) post)
    (hk : ∀ (pa : Nat) (rb_j : MachineRegs),
      pa_cur ≤ pa → Carbon.CalleeSavedPreserved rb_cur rb_j →
      Reaches onExit pc_join (Pctx ∗ Carbon.regsOwn rb_j ∗ kept ∗ heap pa sa ∗ frame) post) :
    Reaches onExit pc_cur (Pctx ∗ Carbon.regsOwn rb_cur ∗ R) post :=
  Reaches.mono_pre (by sep_rw [hsplit]; sep_perm) (hbranches hk)

private theorem callee_saved_gpr_eq {rb0 rb1 : MachineRegs}
    (hcs : Carbon.CalleeSavedPreserved rb0 rb1) :
    rb1 = { rb1 with
      sp := rb0.sp, x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21,
      x22 := rb0.x22, x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25,
      x26 := rb0.x26, x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29 } := by
  rcases hcs with ⟨h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, hsp, _⟩
  cases rb1; dsimp only at *
  subst h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 hsp; rfl

private theorem cs_after_call {a b c d : MachineRegs}
    (h : Carbon.CalleeSavedPreserved b c)
    (h1 : Carbon.CalleeSavedPreserved a b := by exact {})
    (hx19 : d.x19 = b.x19 := by rfl) (hx20 : d.x20 = b.x20 := by rfl)
    (hx21 : d.x21 = b.x21 := by rfl) (hx22 : d.x22 = b.x22 := by rfl)
    (hx23 : d.x23 = b.x23 := by rfl) (hx24 : d.x24 = b.x24 := by rfl)
    (hx25 : d.x25 = b.x25 := by rfl) (hx26 : d.x26 = b.x26 := by rfl)
    (hx27 : d.x27 = b.x27 := by rfl) (hx28 : d.x28 = b.x28 := by rfl)
    (hx29 : d.x29 = b.x29 := by rfl) (hsp : d.sp = b.sp := by rfl)
    (hsimd : d.simd = c.simd := by rfl) :
    Carbon.CalleeSavedPreserved a d := by
  refine h1.trans ⟨hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29, hsp,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hsimd]
  · exact h.d8_eq
  · exact h.d9_eq
  · exact h.d10_eq
  · exact h.d11_eq
  · exact h.d12_eq
  · exact h.d13_eq
  · exact h.d14_eq
  · exact h.d15_eq

private theorem with_authenticator_full {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (auth : Authenticator)
    (hk : ∀ (rkCap : Nat) (rkPtr : BitVec 64) (mkCap : Nat) (mkPtr : BitVec 64),
      selfPtr.toNat + 24 ≤ 2 ^ 64 → auth.rootKey.length ≤ rkCap →
      rkCap < 2 ^ 63 → rkPtr ≠ 0#64 → rkPtr.toNat + rkCap ≤ 2 ^ 64 →
      rkPtr.toNat + auth.rootKey.length ≤ 2 ^ 64 →
      (selfPtr + 24#64).toNat + 24 ≤ 2 ^ 64 → auth.macKey.length ≤ mkCap →
      mkCap < 2 ^ 63 → mkPtr ≠ 0#64 → mkPtr.toNat + mkCap ≤ 2 ^ 64 →
      mkPtr.toNat + auth.macKey.length ≤ 2 ^ 64 →
      Reaches onExit pc (P ∗
        ptsToU64 selfPtr .full (BitVec.ofNat 64 rkCap) ∗
        ptsTo (selfPtr + 8#64) .full
          (leBytes64 rkPtr ++ leBytes64 (BitVec.ofNat 64 auth.rootKey.length)) ∗
        ptsTo rkPtr .full auth.rootKey ∗
        (if rkCap = 0 then emp
         else ptsToUninit (rkPtr + BitVec.ofNat 64 auth.rootKey.length)
           (rkCap - auth.rootKey.length) ∗ block rkPtr rkCap) ∗
        ptsToU64 (selfPtr + 24#64) .full (BitVec.ofNat 64 mkCap) ∗
        ptsToU64 (selfPtr + 32#64) .full mkPtr ∗
        ptsToU64 (selfPtr + 40#64) .full (BitVec.ofNat 64 auth.macKey.length) ∗
        ptsTo mkPtr .full auth.macKey ∗
        (if mkCap = 0 then emp
         else ptsToUninit (mkPtr + BitVec.ofNat 64 auth.macKey.length)
           (mkCap - auth.macKey.length) ∗ block mkPtr mkCap) ∗ R) post) :
    Reaches onExit pc (P ∗ AuthenticatorOwn block selfPtr .full auth ∗ R) post := by
  refine with_authenticator_macKey block selfPtr .full auth
    fun mkCap mkPtr m1 m2 m3 m4 m5 m6 => ?_
  simp only [↓reduceIte]
  have hr := spqrByteVec_expose_borrow block selfPtr .full auth.rootKey
  simp only [↓reduceIte] at hr
  have hmk_split := (ptsToU64_pair_eq (selfPtr + 32#64) mkPtr
    (BitVec.ofNat 64 auth.macKey.length)).symm
  have ha40 : (selfPtr + 32#64) + 8#64 = selfPtr + 40#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha40] at hmk_split
  refine Reaches.mono_pre (P' := ∃ₛ rkCap : Nat, ∃ₛ rkPtr : BitVec 64,
      ⌜selfPtr.toNat + 24 ≤ 2 ^ 64 ∧ auth.rootKey.length ≤ rkCap ∧
        rkCap < 2 ^ 63 ∧ rkPtr ≠ 0#64 ∧ rkPtr.toNat + rkCap ≤ 2 ^ 64 ∧
        rkPtr.toNat + auth.rootKey.length ≤ 2 ^ 64⌝ ∗
      (P ∗ ptsToU64 selfPtr .full (BitVec.ofNat 64 rkCap) ∗
        ptsTo (selfPtr + 8#64) .full
          (leBytes64 rkPtr ++ leBytes64 (BitVec.ofNat 64 auth.rootKey.length)) ∗
        ptsTo rkPtr .full auth.rootKey ∗
        (if rkCap = 0 then emp
         else ptsToUninit (rkPtr + BitVec.ofNat 64 auth.rootKey.length)
           (rkCap - auth.rootKey.length) ∗ block rkPtr rkCap) ∗
        ptsToU64 (selfPtr + 24#64) .full (BitVec.ofNat 64 mkCap) ∗
        ptsToU64 (selfPtr + 32#64) .full mkPtr ∗
        ptsToU64 (selfPtr + 40#64) .full (BitVec.ofNat 64 auth.macKey.length) ∗
        ptsTo mkPtr .full auth.macKey ∗
        (if mkCap = 0 then emp
         else ptsToUninit (mkPtr + BitVec.ofNat 64 auth.macKey.length)
           (mkCap - auth.macKey.length) ∗ block mkPtr mkCap) ∗ R)) ?_ ?_
  · sep_rw [hr]; sep_rw [hmk_split]
    simp only [Carbon.sepExists_sepConj_left, Carbon.sepExists_sepConj_right]
    refine Carbon.sepExists_mono fun _ => Carbon.sepExists_mono fun _ => by sep_cancel
  · exact Reaches.exists_left fun rkCap => Reaches.exists_left fun rkPtr =>
      Reaches.pure_left fun ⟨r1, r2, r3, r4, r5, r6⟩ =>
        hk rkCap rkPtr mkCap mkPtr r1 r2 r3 r4 r5 r6 m1 m2 m3 m4 m5 m6

/-! ## 2. `Authenticator::update` (`authUpdateAtom`, `spqrAuthUpdateSym`) -/

set_option maxHeartbeats 1200000 in
theorem auth_update_of_slice_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl)
    (selfPtr kPtr : BitVec 64) (dqK : Dfrac)
    (auth : Authenticator) (ep : Epoch) (k : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed : Nat)
    (allocStackNeed allocZeroedStackNeed compressStackNeed freeStackNeed stackNeed : Nat)
    (hpn : authUpdatePhysNeed (auth.rootKey.length + k.length) ≤ physNeed)
    (hsln : authUpdateSlotsNeed (auth.rootKey.length + k.length) ≤ slotsNeed)
    (hsn : 1392 + allocStackNeed + allocZeroedStackNeed + compressStackNeed + freeStackNeed ≤ stackNeed)
    (hcode : ctx ⊢ CodeAtomLoaded authUpdateAtom pl)
    (hcode_cat : ctx ⊢ CodeAtomLoaded sliceConcatAtom pl)
    (hro_138 : ctx ⊢ RODataAtomLoaded lanon138Atom pl)
    (hro_0 : ctx ⊢ RODataAtomLoaded cst32_off0Atom pl)
    (hven_cat_shim : pl.veneerAt sliceConcatAtom.id 0x5c = none)
    (hven_cat_alloc : pl.veneerAt sliceConcatAtom.id 0x68 = none)
    (hven_cat_mc0 : pl.veneerAt sliceConcatAtom.id 0xa8 = none)
    (hven_cat_mc1 : pl.veneerAt sliceConcatAtom.id 0xe0 = none)
    (hven_cat1 : pl.veneerAt authUpdateAtom.id 0x40 = none)
    (hven_cat2 : pl.veneerAt authUpdateAtom.id 0x74 = none)
    (hven_shim0 : pl.veneerAt authUpdateAtom.id 0x80 = none)
    (hven_allocz : pl.veneerAt authUpdateAtom.id 0x8c = none)
    (hven_hkdf : pl.veneerAt authUpdateAtom.id 0xbc = none)
    (hven_shim1 : pl.veneerAt authUpdateAtom.id 0xc0 = none)
    (hven_alloc1 : pl.veneerAt authUpdateAtom.id 0xcc = none)
    (hven_free_rk : pl.veneerAt authUpdateAtom.id 0xf0 = none)
    (hven_shim2 : pl.veneerAt authUpdateAtom.id 0x100 = none)
    (hven_alloc2 : pl.veneerAt authUpdateAtom.id 0x10c = none)
    (hven_free_mk : pl.veneerAt authUpdateAtom.id 0x130 = none)
    (hven_free_kdf : pl.veneerAt authUpdateAtom.id 0x14c = none)
    (hven_free_info : pl.veneerAt authUpdateAtom.id 0x160 = none)
    (hven_free_ikm : pl.veneerAt authUpdateAtom.id 0x174 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block pa sa allocStackNeed))
    (hallocz : ∀ (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
        (rdlAllocZeroedSpec m.Heap m.Block CALLOC_ALLZEROP_ZERO_MAX pa sa allocZeroedStackNeed))
    (hfree : ∀ (ptr : BitVec 64) (req pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa freeStackNeed))
    (hmemcpy : ∀ (dq : Dfrac) (src : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec dq src))
    (hslice : ∀ (pa sa : Nat) (ikmPtr infoPtr okmPtr : BitVec 64),
      AbiCallOk onExit (pl.atomAddr hkdfToSliceAtom.id) ctx
        (hkdfToSliceSpec F (m.Heap pa sa) (pl.atomAddr cst32_off0Atom.id) ikmPtr infoPtr okmPtr
          .discarded .full .full (List.replicate 32 0#8)
          (auth.rootKey ++ k) (Authenticator.updateLabel ++ toBEBytes 8 ep) 64
          compressStackNeed)) :
    AbiCallOk onExit (pl.atomAddr authUpdateAtom.id) ctx
      (authUpdateSpec F m.Heap m.Block selfPtr kPtr dqK auth ep k
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  let sn0 := 1392 + allocStackNeed + allocZeroedStackNeed + compressStackNeed + freeStackNeed
  refine AbiCallOk.conseq
    (spec := authUpdateSpec F m.Heap m.Block selfPtr kPtr dqK auth ep k
      physAvail slotsAvail physNeed slotsNeed sn0)
    hsn (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [authUpdateSpec]
  refine reaches_pull_pure_4th fun ⟨hx0, hx1, hx2, hx3,
      _hself_al, hself48, hk_bnd, hikm_max, hp_avail, hs_avail⟩ => ?_
  subst hx0 hx1 hx2
  dsimp only [authUpdatePhysNeed, authUpdateSlotsNeed] at hpn hsln
  refine with_roData_ptsTo hro_138 rfl (by decide) fun hro138_bnd => ?_
  refine Reaches.mono_pre (by rw [Carbon.sepConj_assoc]; exact Entails.rfl) ?_
  refine with_roData_ptsTo hro_0 rfl (by decide) fun hro0_bnd => ?_
  rw [lanon_138_eq_updateLabel, cst32_off0_eq_zeros32]
  have hcode_2 :
      (ctx ∗ ptsTo (pl.atomAddr cst32_off0Atom.id) .discarded (List.replicate 32 0#8) ∗
        ptsTo (pl.atomAddr lanon138Atom.id) .discarded Authenticator.updateLabel) ⊢
        CodeAtomLoaded authUpdateAtom pl :=
    Entails.trans (sepConj_elim_left _ _) hcode
  have hcode_2la :
      ((ctx ∗ ptsTo (pl.atomAddr cst32_off0Atom.id) .discarded (List.replicate 32 0#8)) ∗
        ptsTo (pl.atomAddr lanon138Atom.id) .discarded Authenticator.updateLabel) ⊢
        CodeAtomLoaded authUpdateAtom pl := by
    simp only [Carbon.sepConj_assoc]; exact hcode_2
  -- Unpack `AuthenticatorOwn` (`rkCap`, `rkPtr`, `mkCap`, `mkPtr`)
  refine Reaches.mono_pre (P' :=
      ((ctx ∗ ptsTo (pl.atomAddr cst32_off0Atom.id) .discarded (List.replicate 32 0#8)) ∗
        ptsTo (pl.atomAddr lanon138Atom.id) .discarded Authenticator.updateLabel ∗
        Carbon.regsOwn rb ∗ Carbon.StackBelow rb.sp sn0) ∗
      AuthenticatorOwn m.Block rb.x0 .full auth ∗
      (ptsTo rb.x2 dqK k ∗ m.Heap physAvail slotsAvail)) (by sep_cancel) ?_
  refine with_authenticator_full m.Block rb.x0 auth
    fun rkCap rkPtr mkCap mkPtr hrk24 hrk_le hrk_c63 hrk_ne hrk_cap_bnd hrk_bnd
        hmk24 _hmk_le hmk_c63 hmk_ne _hmk_cap_bnd hmk_le' => ?_
  refine Reaches.mono_pre (P' :=
      ((ctx ∗ ptsTo (pl.atomAddr cst32_off0Atom.id) .discarded (List.replicate 32 0#8)) ∗
        ptsTo (pl.atomAddr lanon138Atom.id) .discarded Authenticator.updateLabel) ∗
      Carbon.regsOwn rb ∗ Carbon.StackBelow rb.sp sn0 ∗
      ptsToU64 rb.x0 .full (BitVec.ofNat 64 rkCap) ∗
      ptsTo (rb.x0 + 8#64) .full
        (leBytes64 rkPtr ++ leBytes64 (BitVec.ofNat 64 auth.rootKey.length)) ∗
      ptsTo rkPtr .full auth.rootKey ∗
      (if rkCap = 0 then emp
       else ptsToUninit (rkPtr + BitVec.ofNat 64 auth.rootKey.length)
         (rkCap - auth.rootKey.length) ∗ m.Block rkPtr rkCap) ∗
      ptsToU64 (rb.x0 + 24#64) .full (BitVec.ofNat 64 mkCap) ∗
      ptsToU64 (rb.x0 + 32#64) .full mkPtr ∗
      ptsToU64 (rb.x0 + 40#64) .full (BitVec.ofNat 64 auth.macKey.length) ∗
      ptsTo mkPtr .full auth.macKey ∗
      (if mkCap = 0 then emp
       else ptsToUninit (mkPtr + BitVec.ofNat 64 auth.macKey.length)
         (mkCap - auth.macKey.length) ∗ m.Block mkPtr mkCap) ∗
      ptsTo rb.x2 dqK k ∗ m.Heap physAvail slotsAvail) (by sep_cancel) ?_
  sym_stack_alloc 160
  have hsp1_bnd : (rb.sp - 160#64).toNat + 160 ≤ 2 ^ 64 := by
    have _ := rb.sp.isLt
    rw [BitVec.toNat_sub_of_le (by change 160 ≤ rb.sp.toNat; exact hsp_bound)]
    change rb.sp.toNat - 160 + 160 ≤ 2 ^ 64; omega
  -- Step `+0x00..+0x40` and call `sliceConcat2ExactSpec` #1 (`ikm = auth.rootKey ++ k`)
  sym_steps
  rw [hx3]
  try rw [add_sub_off (rb.sp - 160#64) 80#64 32#64 48#64 rfl]
  try rw [show BitVec.ofNat 64 (80 + 18446744073709551584) = 48#64 from rfl]
  try rw [show BitVec.ofNat 64 (80 + 18446744073709551592) = 56#64 from rfl]
  try rw [show BitVec.ofNat 64 (80 + 18446744073709551608) = 72#64 from rfl]
  try rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) = 2#64 from rfl]
  have hs_mid := (ptsToU64_pair_eq ((rb.sp - 160#64) + 56#64)
    (BitVec.ofNat 64 auth.rootKey.length) rb.x2).symm
  try simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs_mid
  refine Reaches.mono_pre (by sep_rw [hs_mid]; exact Entails.rfl) ?_
  let ikm := auth.rootKey ++ k
  let ikmLen := auth.rootKey.length + k.length
  have hsp48_32 : ((rb.sp - 160#64) + 48#64).toNat + 32 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (48#64 : BitVec 64).toNat = 48 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have hp_ikm : optAllocPhysCost (auth.rootKey.length + k.length) ≤ physAvail := by omega
  have hs_ikm : optAllocSlotsCost (auth.rootKey.length + k.length) ≤ slotsAvail := by omega
  have hcat1 := slice_concat2_exact_atom_ok m (rb.sp - 160#64) ((rb.sp - 160#64) + 48#64)
    rkPtr rb.x2 .full .full dqK auth.rootKey k physAvail slotsAvail allocStackNeed
    hcode_cat hven_cat_shim hven_cat_alloc hven_cat_mc0 hven_cat_mc1
    hshim (halloc physAvail slotsAvail) hmemcpy
  sym_call hcat1
  unfold SpqrExactByteVecOwn
  have hlen_ikm : ikm.length = ikmLen := List.length_append
  simp only [show (auth.rootKey ++ k).length = ikmLen from List.length_append, ↓reduceIte]
  refine reaches_open_6th fun ikmPtr ⟨_hsp0_24, hikm63, hikm_ne, hikm_bnd⟩ => ?_
  have hexpose_ikm :
      (if ikmLen = 0 then emp
       else ptsTo ikmPtr .full (auth.rootKey ++ k) ∗ m.Block ikmPtr ikmLen) =
      (ptsTo ikmPtr .full (auth.rootKey ++ k) ∗
       (if ikmLen = 0 then emp else m.Block ikmPtr ikmLen)) := by
    by_cases hz : ikmLen = 0
    · have hnil : auth.rootKey ++ k = [] :=
        List.eq_nil_of_length_eq_zero (by rw [List.length_append]; exact hz)
      simp [hz, hnil, ptsTo_nil]
    · simp [hz]
  rw [hexpose_ikm]
  -- Degrade the two 16-byte slice slots at `sp1 + 48` and `sp1 + 64` for `concat` #2
  have hd_sl0 := pair_u64_to_uninit16 ((rb.sp - 160#64) + 48#64)
    rkPtr (BitVec.ofNat 64 auth.rootKey.length)
  have hd_sl1 := pair_u64_to_uninit16 ((rb.sp - 160#64) + 64#64)
    rb.x2 (BitVec.ofNat 64 k.length)
  try simp only [BitVec.add_assoc, BitVec.reduceAdd] at hd_sl0 hd_sl1
  refine Reaches.bupd_left
    (by sep_rw [hd_sl0]; sep_rw [hd_sl1]; sep_frame; try exact bupd_intro _) ?_
  -- Step `+0x44..+0x74` and call `sliceConcat2ExactSpec` #2 (`info = updateLabel ++ toBEBytes 8 ep`)
  sym_steps
  try rw [add_sub_off (rb.sp - 160#64) 80#64 32#64 48#64 rfl]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  try rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 45#64) = 45#64 from rfl]
  try rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 from rfl]
  try rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) = 2#64 from rfl]
  rw [leBytes64_rev64_eq_toBEBytes8 rb.x1]
  have hs_i0 := (ptsToU64_pair_eq ((rb.sp - 160#64) + 48#64)
    (pl.atomAddr lanon138Atom.id) 45#64).symm
  have hs_i1 := (ptsToU64_pair_eq ((rb.sp - 160#64) + 64#64)
    ((rb.sp - 160#64) + 104#64) 8#64).symm
  try simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs_i0 hs_i1
  refine Reaches.mono_pre (by sep_rw [hs_i0]; sep_rw [hs_i1]; exact Entails.rfl) ?_
  let pa1 := physAvail - optAllocPhysCost ikmLen
  let sa1 := slotsAvail - optAllocSlotsCost ikmLen
  let info := Authenticator.updateLabel ++ toBEBytes 8 rb.x1
  have hul_len : Authenticator.updateLabel.length = 45 := by decide
  have hep_len : (toBEBytes 8 rb.x1).length = 8 := by simp [toBEBytes]
  have hinfo_len : info.length = 53 := by dsimp [info]; rw [ List.length_append, hul_len, hep_len]
  have hsp24_24 : ((rb.sp - 160#64) + 24#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have hp138_bnd : (pl.atomAddr lanon138Atom.id).toNat + Authenticator.updateLabel.length ≤ 2 ^ 64 := by
    rw [hul_len]; have : lanon138Atom.size = 45 := by decide
    omega
  have hp104_bnd : ((rb.sp - 160#64) + 104#64).toNat + (toBEBytes 8 rb.x1).length ≤ 2 ^ 64 := by
    rw [hep_len, BitVec.toNat_add, show (104#64 : BitVec 64).toNat = 104 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have hinfo_max : Authenticator.updateLabel.length + (toBEBytes 8 rb.x1).length ≤ MAX_MALLOC_REQ := by
    rw [hul_len, hep_len]; decide
  have hcost_i_p : optAllocPhysCost (Authenticator.updateLabel.length + (toBEBytes 8 rb.x1).length) =
      mallocPhysCost 53 := by rw [hul_len, hep_len]; rfl
  have hcost_i_s : optAllocSlotsCost (Authenticator.updateLabel.length + (toBEBytes 8 rb.x1).length) =
      mallocSlotsCost 53 := by rw [hul_len, hep_len]; rfl
  have hp_info : optAllocPhysCost (Authenticator.updateLabel.length + (toBEBytes 8 rb.x1).length) ≤ pa1 := by
    rw [hcost_i_p]; dsimp [pa1, ikmLen]; omega
  have hs_info : optAllocSlotsCost (Authenticator.updateLabel.length + (toBEBytes 8 rb.x1).length) ≤ sa1 := by
    rw [hcost_i_s]; dsimp [sa1, ikmLen]; omega
  have hcat2 := slice_concat2_exact_atom_ok m ((rb.sp - 160#64) + 24#64) ((rb.sp - 160#64) + 48#64)
    (pl.atomAddr lanon138Atom.id) ((rb.sp - 160#64) + 104#64)
    .full .discarded .full Authenticator.updateLabel (toBEBytes 8 rb.x1) pa1 sa1 allocStackNeed
    hcode_cat hven_cat_shim hven_cat_alloc hven_cat_mc0 hven_cat_mc1
    hshim (halloc pa1 sa1) hmemcpy
  sym_call hcat2
  unfold SpqrExactByteVecOwn
  simp only [show (Authenticator.updateLabel ++ toBEBytes 8 rb.x1).length = 53 from hinfo_len,
    show ¬ (53 : Nat) = 0 by decide, ↓reduceIte]
  refine reaches_open_6th fun infoPtr ⟨_hsp24_24', _h53_63, hinfo_ne, hinfo_bnd⟩ => ?_
  -- Pair `[sp + 8..24]` and `[sp + 32..48]` for `78: ldp x20, x24` and `7c: ldp x21, x25`
  have hikm_pair := ptsToU64_pair_eq ((rb.sp - 160#64) + 8#64) ikmPtr (BitVec.ofNat 64 ikmLen)
  have hinfo_pair := ptsToU64_pair_eq ((rb.sp - 160#64) + 32#64) infoPtr 53#64
  try simp only [BitVec.add_assoc, BitVec.reduceAdd] at hikm_pair hinfo_pair ⊢
  refine Reaches.mono_pre (by sep_rw [hikm_pair]; sep_rw [hinfo_pair]; exact Entails.rfl) ?_
  sym_steps
  -- `+0x80..+0x90`: `rustNoAllocShim` + `rdlAllocZeroedSpec(64, 1)` -> `kdfOutPtr`
  sym_call hshim
  sym_steps
  let pa2 := pa1 - mallocPhysCost 53
  let sa2 := sa1 - mallocSlotsCost 53
  rw [hcost_i_p, hcost_i_s]
  have hp_kdf : mallocPhysCost (BitVec.zeroExtend 64 (BitVec.truncate 32 64#64)).toNat ≤ pa2 := by
    change mallocPhysCost 64 ≤ pa2; dsimp [pa2, pa1, ikmLen]; omega
  have hs_kdf : mallocSlotsCost (BitVec.zeroExtend 64 (BitVec.truncate 32 64#64)).toNat ≤ sa2 := by
    change mallocSlotsCost 64 ≤ sa2; dsimp [sa2, sa1, ikmLen]; omega
  have hcall_az := hallocz pa2 sa2
  sym_call hcall_az
  refine reaches_pull_pure_6th fun ⟨hkdf_ne, _hkdf_al, _hkdf_va, hkdf_bnd⟩ => ?_
  obtain ⟨kdfOutPtr, hkdf_eq⟩ := name_alloc_ptr hkdf_ne
  rw [hkdf_eq] at hkdf_ne hkdf_bnd ⊢
  change kdfOutPtr.toNat + 64 ≤ 2 ^ 64 at hkdf_bnd
  sym_branch hbr_oom_kdf
  · exfalso; rw [beq_iff_eq] at hbr_oom_kdf; exact hkdf_ne hbr_oom_kdf
  · -- Degrade zeroed 64B `kdfOutPtr` to `ptsToUninit kdfOutPtr 64` and call `hkdf_to_slice` at `+0xbc`
    have hd_kdf : ptsTo kdfOutPtr .full (List.replicate 64 0#8) ⊢ |==> ptsToUninit kdfOutPtr 64 := by
      have hl : (List.replicate 64 (0#8 : BitVec 8)).length = 64 := List.length_replicate
      conv => rhs; rw [← hl]
      exact ptsTo_uninit_of_full kdfOutPtr (List.replicate 64 0#8)
    refine Reaches.bupd_left (by sep_rw [hd_kdf]; sep_frame; try exact bupd_intro _) ?_
    sym_steps
    have hsalt_bnd : (pl.atomAddr cst32_off0Atom.id).toNat + (List.replicate 32 (0#8 : BitVec 8)).length ≤ 2 ^ 64 := by
      rw [List.length_replicate]; have : cst32_off0Atom.size = 32 := by decide
      omega
    have hikm_lt60 : (auth.rootKey ++ k).length < 2 ^ 60 := by
      rw [List.length_append]; exact Nat.lt_of_le_of_lt hikm_max max_malloc_req_lt_pow60
    have hikm_lt60' : auth.rootKey.length + k.length < 1152921504606846976 :=
      Nat.lt_of_le_of_lt hikm_max max_malloc_req_lt_pow60
    have hinfo_lt60' : Authenticator.updateLabel.length + (toBEBytes 8 rb.x1).length < 1152921504606846976 := by
      rw [hul_len, hep_len]; decide
    have hikm_bnd' : ikmPtr.toNat + (auth.rootKey ++ k).length ≤ 2 ^ 64 := by
      rw [List.length_append]; exact hikm_bnd
    have hikm_bnd'' : ikmPtr.toNat + (auth.rootKey.length + k.length) ≤ 2 ^ 64 := hikm_bnd
    have hinfo_bnd' : infoPtr.toNat + (Authenticator.updateLabel ++ toBEBytes 8 rb.x1).length ≤ 2 ^ 64 := by
      rw [hinfo_len]; exact hinfo_bnd
    have hinfo_bnd'' : infoPtr.toNat + (Authenticator.updateLabel.length + (toBEBytes 8 rb.x1).length) ≤ 2 ^ 64 := by
      rw [hul_len, hep_len]; exact hinfo_bnd
    have hikm_bv : BitVec.ofNat 64 ikmLen = BitVec.ofNat 64 (auth.rootKey ++ k).length := by
      rw [List.length_append]
    have hinfo_bv : (53#64 : BitVec 64) =
        BitVec.ofNat 64 (Authenticator.updateLabel ++ toBEBytes 8 rb.x1).length := by
      rw [hinfo_len]
    have hinfo_bv' : (53#64 : BitVec 64) =
        BitVec.ofNat 64 (Authenticator.updateLabel.length + (toBEBytes 8 rb.x1).length) := by
      rw [hul_len, hep_len]
    have hcap_hkdf : 1232 + compressStackNeed ≤ sn0 - 160 := by dsimp [sn0]; omega
    have hcall_hkdf := hslice (pa2 - mallocPhysCost 64) (sa2 - mallocSlotsCost 64) ikmPtr infoPtr kdfOutPtr
    sym_call hcall_hkdf
    -- Split 64B `kdfOut` into `kdfOut.take 32` (`newRoot`) and `kdfOut.drop 32` (`newMac`)
    let kdfOut := hkdfToSliceUnchecked F (List.replicate 32 0#8)
      (auth.rootKey ++ k) (Authenticator.updateLabel ++ toBEBytes 8 rb.x1) 64
    have hkdf_len : kdfOut.length = 64 := by
      dsimp only [kdfOut]; rw [hkdfToSliceUnchecked_eq_expandTail]; exact length_hkdfExpandTail F _ _ 0 64
    have hlo_len : (kdfOut.take 32).length = 32 := by simp [hkdf_len]
    have hhi_len : (kdfOut.drop 32).length = 32 := by simp [hkdf_len]
    have hsplit_kdf : ptsTo kdfOutPtr .full kdfOut =
        (ptsTo kdfOutPtr .full (kdfOut.take 32) ∗ ptsTo (kdfOutPtr + 32#64) .full (kdfOut.drop 32)) := by
      conv => lhs; rw [← List.take_append_drop 32 kdfOut]
      rw [ptsTo_append (addr := kdfOutPtr) (dq := .full)
        (bs1 := kdfOut.take 32) (bs2 := kdfOut.drop 32) (by omega), hlo_len]
    refine Reaches.mono_pre (by sep_rw [Entails.of_eq hsplit_kdf]; exact Entails.rfl) ?_
    -- `+0xc0..+0xfc`: allocate `newRootPtr` (`32` B), copy `kdfOut.take 32`, free old `rootKey`, store header
    sym_call hshim
    sym_steps
    let pa3 := pa2 - mallocPhysCost 64
    let sa3 := sa2 - mallocSlotsCost 64
    have hp_nr : mallocPhysCost (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat ≤ pa3 := by
      change mallocPhysCost 32 ≤ pa3; dsimp [pa3, pa2, pa1, ikmLen]; omega
    have hs_nr : mallocSlotsCost (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat ≤ sa3 := by
      change mallocSlotsCost 32 ≤ sa3; dsimp [sa3, sa2, sa1, ikmLen]; omega
    sym_call (halloc pa3 sa3)
    refine reaches_pull_pure_6th fun ⟨hnr_ne, _hnr_al, _hnr_va, hnr_bnd⟩ => ?_
    obtain ⟨newRootPtr, hnr_eq⟩ := name_alloc_ptr hnr_ne
    rw [hnr_eq] at hnr_ne hnr_bnd ⊢
    change newRootPtr.toNat + 32 ≤ 2 ^ 64 at hnr_bnd
    sym_branch hbr_oom_nr
    · exfalso; rw [beq_iff_eq] at hbr_oom_nr; exact hnr_ne hbr_oom_nr
    · dsimp only [ptsToU64]
      sym_steps
      try rw [copy32_ldp_stp_direct hlo_len]
      try rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat = 32 from rfl]
      let sa4 := sa3 - mallocSlotsCost 32
      have hd_hdr0 := hdr24_to_uninit16_8 rb.x0 (BitVec.ofNat 64 rkCap)
        (leBytes64 rkPtr ++ leBytes64 (BitVec.ofNat 64 auth.rootKey.length)) (by simp [leBytes64])
      dsimp only [ptsToU64] at hd_hdr0
      -- Join both branches of `e4: cbz x1, 0xf4` (`rkCap = 0` vs `rkCap ≠ 0`) via `reaches_join_free`
      refine reaches_join_free (pl.atomAddr authUpdateAtom.id + 0xf4#64)
        (ptsTo rb.x0 .full (leBytes64 (BitVec.ofNat 64 rkCap)) ∗
         ptsTo (rb.x0 + 8#64) .full
           (leBytes64 rkPtr ++ leBytes64 (BitVec.ofNat 64 auth.rootKey.length)) ∗
         ptsTo rkPtr .full auth.rootKey ∗
         (if rkCap = 0 then emp
          else ptsToUninit (rkPtr + BitVec.ofNat 64 auth.rootKey.length)
            (rkCap - auth.rootKey.length) ∗ m.Block rkPtr rkCap))
        (ptsToUninit rb.x0 16 ∗ ptsToUninit (rb.x0 + 16#64) 8)
        (heap := m.Heap)
        (pa_cur := pa3 - mallocPhysCost 32)
        (sa := sa4)
        (by sep_cancel; exact Entails.rfl)
        (fun hjoin_rk => ?_) (fun pa4 rb_rk hpa4 hcs_rk => ?_)
      · by_cases hrk_z : rkCap = 0
        · have hrk_nil : auth.rootKey = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hd_rk0 :
              (ptsTo rb.x0 .full (leBytes64 (BitVec.ofNat 64 rkCap)) ∗
               ptsTo (rb.x0 + 8#64) .full
                 (leBytes64 rkPtr ++ leBytes64 (BitVec.ofNat 64 auth.rootKey.length)) ∗
               ptsTo rkPtr .full auth.rootKey ∗
               (if rkCap = 0 then emp
                else ptsToUninit (rkPtr + BitVec.ofNat 64 auth.rootKey.length)
                  (rkCap - auth.rootKey.length) ∗ m.Block rkPtr rkCap)) ⊢
              |==> (ptsToUninit rb.x0 16 ∗ ptsToUninit (rb.x0 + 16#64) 8) := by
            simpa only [hrk_z, hrk_nil, ↓reduceIte, ptsTo_nil, Carbon.sepConj_emp] using hd_hdr0
          refine Reaches.bupd_left (by sep_rw [hd_rk0]; sep_frame; try exact bupd_intro _) ?_
          rw [show BitVec.ofNat 64 rkCap = 0#64 by rw [hrk_z]]
          sym_steps to 0xf4
          exact Reaches.mono_pre (by sep_cancel)
            (hjoin_rk _ _ (Nat.le_refl _) (by exact {}))
        · simp only [hrk_z, ↓reduceIte]
          sym_branch hbr_rk0
          · exfalso
            rw [beq_iff_eq] at hbr_rk0
            exact ofNat64_ne_zero hrk_z (by omega) hbr_rk0
          · have hd_rk := spqrByteVec_buf_to_uninit rkPtr auth.rootKey rkCap hrk_le
            refine Reaches.bupd_left (by sep_rw [hd_rk]; sep_rw [hd_hdr0]; sep_frame; try exact bupd_intro _) ?_
            sym_steps
            sym_call (hfree rkPtr rkCap (pa3 - mallocPhysCost 32) sa4)
            exact Reaches.mono_pre (by sep_cancel)
              (hjoin_rk (pa3 - mallocPhysCost 32 + freePhysRefund rkCap) _ (by omega)
                (cs_after_call ‹Carbon.CalleeSavedPreserved _ _›))
      · rw [callee_saved_gpr_eq hcs_rk]
        -- Overwrite `[selfPtr + 0..24]` with `(32, newRootPtr, 32)`
        sym_steps
        -- `+0x100..+0x148`: allocate `newMacPtr` (`32` B), copy `kdfOut.drop 32`, free old `macKey`, store header
        sym_call hshim
        sym_steps
        have hp_nm : mallocPhysCost (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat ≤ pa4 := by
          change mallocPhysCost 32 ≤ pa4; dsimp [pa3, pa2, pa1, ikmLen] at hpa4; omega
        have hs_nm : mallocSlotsCost (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat ≤ sa4 := by
          change mallocSlotsCost 32 ≤ sa4; dsimp [sa4, sa3, sa2, sa1, ikmLen]; omega
        sym_call (halloc pa4 sa4)
        refine reaches_pull_pure_6th fun ⟨hnm_ne, _hnm_al, _hnm_va, hnm_bnd⟩ => ?_
        obtain ⟨newMacPtr, hnm_eq⟩ := name_alloc_ptr hnm_ne
        rw [hnm_eq] at hnm_ne hnm_bnd ⊢
        change newMacPtr.toNat + 32 ≤ 2 ^ 64 at hnm_bnd
        sym_branch hbr_oom_nm
        · exfalso; rw [beq_iff_eq] at hbr_oom_nm; exact hnm_ne hbr_oom_nm
        · sym_steps
          try rw [copy32_ldp_stp_direct hhi_len]
          try rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat = 32 from rfl]
          let sa5 := sa4 - mallocSlotsCost 32
          have hd_hdr1 := hdr24_u64_to_uninit16_8 (rb.x0 + 24#64)
            (BitVec.ofNat 64 mkCap) mkPtr (BitVec.ofNat 64 auth.macKey.length)
          try simp only [BitVec.add_assoc, BitVec.reduceAdd] at hd_hdr1
          try dsimp only [ptsToU64] at hd_hdr1
          -- Join both branches of `124: cbz x1, 0x134` (`mkCap = 0` vs `mkCap ≠ 0`) via `reaches_join_free`
          refine reaches_join_free (pl.atomAddr authUpdateAtom.id + 0x134#64)
            (ptsTo (rb.x0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 mkCap)) ∗
             ptsTo (rb.x0 + 32#64) .full (leBytes64 mkPtr) ∗
             ptsTo (rb.x0 + 40#64) .full (leBytes64 (BitVec.ofNat 64 auth.macKey.length)) ∗
             ptsTo mkPtr .full auth.macKey ∗
             (if mkCap = 0 then emp
              else ptsToUninit (mkPtr + BitVec.ofNat 64 auth.macKey.length)
                (mkCap - auth.macKey.length) ∗ m.Block mkPtr mkCap))
            (ptsToUninit (rb.x0 + 24#64) 16 ∗ ptsToUninit ((rb.x0 + 24#64) + 16#64) 8)
            (heap := m.Heap)
            (pa_cur := pa4 - mallocPhysCost 32)
            (sa := sa5)
            (by sep_cancel; exact Entails.rfl)
            (fun hjoin_mk => ?_) (fun pa5 rb_mk hpa5 hcs_mk => ?_)
          · by_cases hmk_z : mkCap = 0
            · have hmk_nil : auth.macKey = [] := List.eq_nil_of_length_eq_zero (by omega)
              have hd_mk0 :
                  (ptsTo (rb.x0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 mkCap)) ∗
                   ptsTo (rb.x0 + 32#64) .full (leBytes64 mkPtr) ∗
                   ptsTo (rb.x0 + 40#64) .full (leBytes64 (BitVec.ofNat 64 auth.macKey.length)) ∗
                   ptsTo mkPtr .full auth.macKey ∗
                   (if mkCap = 0 then emp
                    else ptsToUninit (mkPtr + BitVec.ofNat 64 auth.macKey.length)
                      (mkCap - auth.macKey.length) ∗ m.Block mkPtr mkCap)) ⊢
                  |==> (ptsToUninit (rb.x0 + 24#64) 16 ∗ ptsToUninit ((rb.x0 + 24#64) + 16#64) 8) := by
                try simp only [BitVec.add_assoc, BitVec.reduceAdd]
                simpa only [hmk_z, hmk_nil, ↓reduceIte, ptsTo_nil, Carbon.sepConj_emp] using hd_hdr1
              refine Reaches.bupd_left (by sep_rw [hd_mk0]; sep_frame; try exact bupd_intro _) ?_
              rw [show BitVec.ofNat 64 mkCap = 0#64 by rw [hmk_z]]
              sym_steps to 0x134
              exact Reaches.mono_pre (by try simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel)
                (hjoin_mk _ _ (Nat.le_refl _) (by exact {}))
            · simp only [hmk_z, ↓reduceIte]
              sym_branch hbr_mk0
              · exfalso
                rw [beq_iff_eq] at hbr_mk0
                exact ofNat64_ne_zero hmk_z (by omega) hbr_mk0
              · have hd_mk := spqrByteVec_buf_to_uninit mkPtr auth.macKey mkCap _hmk_le
                refine Reaches.bupd_left (by sep_rw [hd_mk]; sep_frame; try exact bupd_intro _) ?_
                sym_steps
                refine Reaches.bupd_left (by sep_rw [hd_hdr1]; sep_frame; try exact bupd_intro _) ?_
                sym_call (hfree mkPtr mkCap (pa4 - mallocPhysCost 32) sa5)
                exact Reaches.mono_pre (by try simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel)
                  (hjoin_mk (pa4 - mallocPhysCost 32 + freePhysRefund mkCap) _ (by omega)
                    (cs_after_call ‹Carbon.CalleeSavedPreserved _ _›))
          · rw [callee_saved_gpr_eq hcs_mk]
            try simp only [BitVec.add_assoc, BitVec.reduceAdd]
            -- Degrade `kdfOutPtr` (`32 + 32 = 64` B) and free at `+0x14c`
            have hd_kdf2 : (ptsTo kdfOutPtr .full (kdfOut.take 32) ∗
                ptsTo (kdfOutPtr + 32#64) .full (kdfOut.drop 32)) ⊢
                |==> ptsToUninit kdfOutPtr 64 := by
              rw [← hsplit_kdf, ← hkdf_len]
              exact ptsTo_uninit_of_full kdfOutPtr kdfOut
            refine Reaches.bupd_left (by sep_rw [hd_kdf2]; sep_frame; try exact bupd_intro _) ?_
            sym_steps
            sym_call (hfree kdfOutPtr 64 pa5 sa5)
            -- `+0x150..+0x160`: free `infoPtr` (`53` B)
            have hd_info : ptsTo infoPtr .full (Authenticator.updateLabel ++ toBEBytes 8 rb.x1) ⊢
                |==> ptsToUninit infoPtr 53 := by
              conv => rhs; rw [← hinfo_len]
              exact ptsTo_uninit_of_full infoPtr _
            refine Reaches.bupd_left (by sep_rw [hd_info]; sep_frame; try exact bupd_intro _) ?_
            sym_steps
            let pa6 := pa5 + freePhysRefund 64
            sym_call (hfree infoPtr 53 pa6 sa5)
            -- `+0x164..+0x178`: conditionally free `ikmPtr` (`ikmLen` B)
            sym_steps
            let pa7 := pa6 + freePhysRefund 53
            by_cases hikm_z : ikmLen = 0
            · have hikm_nil : auth.rootKey ++ k = [] :=
                List.eq_nil_of_length_eq_zero (by rw [List.length_append]; exact hikm_z)
              simp only [hikm_z, hikm_nil, ptsTo_nil, ↓reduceIte]
              sym_steps
              sym_stack_free
              sym_ret
              try rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = 32#64 from rfl]
              have hrk_s := (ptsToU64_pair_eq rb.x0 32#64 newRootPtr).symm
              have hmk_s := (ptsToU64_pair_eq (rb.x0 + 24#64) 32#64 newMacPtr).symm
              try simp only [BitVec.add_assoc, BitVec.reduceAdd] at hmk_s
              have hpack_nr := pack_exact_sret_u64 (block := m.Block) (sret := rb.x0)
                (bufPtr := newRootPtr) (bs := kdfOut.take 32) hrk24
                (by rw [hlo_len]; decide) hnr_ne (by rw [hlo_len]; exact hnr_bnd)
              have hpack_nm := pack_exact_sret_u64 (block := m.Block) (sret := rb.x0 + 24#64)
                (bufPtr := newMacPtr) (bs := kdfOut.drop 32) hmk24
                (by rw [hhi_len]; decide) hnm_ne (by rw [hhi_len]; exact hnm_bnd)
              simp only [hlo_len, hhi_len, show ¬ (32 : Nat) = 0 by decide, ↓reduceIte]
                at hpack_nr hpack_nm
              try simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_nm
              refine Entails.trans ?_ (bupd_intro _)
              refine Entails.trans ?_ (sepExists_intro _ pa7)
              refine Entails.trans ?_ (sepExists_intro _ sa5)
              refine pure_sepConj_intro_left ⟨by dsimp [pa7, pa6, pa3, pa2, pa1, ikmLen] at *; omega,
                by dsimp [sa5, sa4, sa3, sa2, sa1, ikmLen] at *; omega⟩ ?_
              unfold AuthenticatorOwn Authenticator.update
              dsimp only
              have hkdf_eq' : hkdfToVecUnchecked F (List.replicate 32 0)
                  (auth.rootKey ++ k) (Authenticator.updateLabel ++ toBEBytes 8 rb.x1) 64 =
                  kdfOut := rfl
              rw [hkdf_eq']
              sep_rw [hrk_s]; sep_rw [hmk_s]
              sep_rw [hpack_nr]; sep_rw [hpack_nm]
              sep_rw [spqrExactByteVecOwn_to_vec]; sep_rw [spqrExactByteVecOwn_to_vec]
              try rw [Carbon.sepConj_assoc]
              exact pure_sepConj_intro_left hself48 (by dsimp only [pa7]; sep_cancel)
            · simp only [hikm_z, ↓reduceIte]
              sym_branch hbr_ikm0
              · exfalso
                rw [beq_iff_eq] at hbr_ikm0
                exact ofNat64_ne_zero hikm_z (by dsimp [ikmLen]; omega) hbr_ikm0
              · have hd_ikm : ptsTo ikmPtr .full (auth.rootKey ++ k) ⊢
                    |==> ptsToUninit ikmPtr ikmLen := by
                  conv => rhs; rw [← hlen_ikm]
                  exact ptsTo_uninit_of_full ikmPtr _
                refine Reaches.bupd_left (by sep_rw [hd_ikm]; sep_frame; try exact bupd_intro _) ?_
                sym_steps
                sym_call (hfree ikmPtr ikmLen pa7 sa5)
                sym_steps
                sym_stack_free
                sym_ret
                try rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = 32#64 from rfl]
                have hrk_s := (ptsToU64_pair_eq rb.x0 32#64 newRootPtr).symm
                have hmk_s := (ptsToU64_pair_eq (rb.x0 + 24#64) 32#64 newMacPtr).symm
                try simp only [BitVec.add_assoc, BitVec.reduceAdd] at hmk_s
                have hpack_nr := pack_exact_sret_u64 (block := m.Block) (sret := rb.x0)
                  (bufPtr := newRootPtr) (bs := kdfOut.take 32) hrk24
                  (by rw [hlo_len]; decide) hnr_ne (by rw [hlo_len]; exact hnr_bnd)
                have hpack_nm := pack_exact_sret_u64 (block := m.Block) (sret := rb.x0 + 24#64)
                  (bufPtr := newMacPtr) (bs := kdfOut.drop 32) hmk24
                  (by rw [hhi_len]; decide) hnm_ne (by rw [hhi_len]; exact hnm_bnd)
                simp only [hlo_len, hhi_len, show ¬ (32 : Nat) = 0 by decide, ↓reduceIte]
                  at hpack_nr hpack_nm
                try simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_nm
                let pa8 := pa7 + freePhysRefund ikmLen
                refine Entails.trans ?_ (bupd_intro _)
                refine Entails.trans ?_ (sepExists_intro _ pa8)
                refine Entails.trans ?_ (sepExists_intro _ sa5)
                refine pure_sepConj_intro_left ⟨by dsimp [pa8, pa7, pa6, pa3, pa2, pa1, ikmLen] at *; omega,
                  by dsimp [sa5, sa4, sa3, sa2, sa1, ikmLen] at *; omega⟩ ?_
                unfold AuthenticatorOwn Authenticator.update
                dsimp only
                have hkdf_eq' : hkdfToVecUnchecked F (List.replicate 32 0)
                    (auth.rootKey ++ k) (Authenticator.updateLabel ++ toBEBytes 8 rb.x1) 64 =
                    kdfOut := rfl
                rw [hkdf_eq']
                sep_rw [hrk_s]; sep_rw [hmk_s]
                sep_rw [hpack_nr]; sep_rw [hpack_nm]
                sep_rw [spqrExactByteVecOwn_to_vec]; sep_rw [spqrExactByteVecOwn_to_vec]
                try rw [Carbon.sepConj_assoc]
                exact pure_sepConj_intro_left hself48 (by dsimp only [pa8]; sep_cancel)

end LibsignalBinary.Proofs.Spqr.KdfAuthUpdate
