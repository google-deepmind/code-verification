/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RawVecBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KdfConcat -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KdfConcat3 -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `util::is_non_zero`, `slice::concat`, & `Authenticator::from_pb` (`KdfSlice`)

Proves `0-sorry` `AbiCallOk` (`Reaches`) contracts for:
- `spqr::util::is_non_zero` (`isNonZero`),
- `<[&[u8]] as Concat<u8>>::concat` for 2 slices and 3 slices (`SpqrExactByteVecOwn` and
  `SpqrByteVecOwn`, re-exported via `KdfConcat` and `KdfConcat3`), and
- `spqr::authenticator::Authenticator::from_pb` (`Authenticator.fromPb`)
in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.KdfSlice

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails StackBelow
  emp ptsTo ptsToU64 ptsToUninit ptsTo_nil
  regsOwn Reaches bupd_intro sepExists_intro pure_sepConj_intro_left
  sepExists_sepConj_left sepExists_sepConj_right
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (
  memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open VerifiedLibraries.RustStd (
  rustAllocSym rustNoAllocShimSym
  rustNoAllocShimSpec rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.Defs (
  extMemcpySym SpqrByteVecOwn AuthenticatorOwn ProtoAuthenticatorOwn
  reaches_pull_pure_4
)
open LibsignalBinary.Proofs.Spqr.RawVecBase (
  ptsToU64_pair_eq
)
open LibsignalBinary.Proofs.Spqr.KdfConcat (
  optAllocPhysCost optAllocSlotsCost SpqrExactByteVecOwn spqrExactByteVecOwn_to_vec
  max_malloc_req_lt_pow63 ofNat64_ne_zero readSlice_leBytes64_pair ldp_pair_fst ldp_pair_snd
  name_alloc_ptr
)
open LibsignalBinary.Generated.Spqr (
  rNvNtCs9vWyNfiRYgx_4spqr4util11is_non_zeroAtom
  rNvMNtNtCs9vWyNfiRYgx_4spqr13authenticator9serializeNtB4_13Authenticator7from_pbAtom
)
open CryptoVerification.LibsignalSpqrV1 (isNonZero Authenticator ProtoAuthenticator)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  readSlice_leBytes64_pair

abbrev isNonZeroAtom := rNvNtCs9vWyNfiRYgx_4spqr4util11is_non_zeroAtom
abbrev authFromPbAtom :=
  rNvMNtNtCs9vWyNfiRYgx_4spqr13authenticator9serializeNtB4_13Authenticator7from_pbAtom

/-! ## 1. `spqr::util::is_non_zero` (`isNonZeroAtom`, 9 Instructions) -/

/-- `AbiSpec` for `spqr::util::is_non_zero(value: u8) -> u8` (`isNonZero`). -/
@[expose] def isNonZeroSpec : AbiSpec where
  stackNeed := 16
  pre := fun _ => emp
  post := fun rb rb' =>
    ⌜rb'.x0 = (isNonZero (rb.x0.truncate 8)).zeroExtend 64⌝

theorem isNonZeroSpec_frameX16 : isNonZeroSpec.FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem isNonZeroSpec_frameX30 : isNonZeroSpec.FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem is_non_zero_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded isNonZeroAtom pl) :
    AbiCallOk onExit (pl.atomAddr isNonZeroAtom.id) ctx isNonZeroSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [isNonZeroSpec]
  sym_stack_alloc 16
  sym_steps
  sym_stack_free
  sym_ret
  generalize BitVec.setWidth 8 rb.x0 = v
  revert v
  decide

/-! ## 2. `Authenticator::from_pb` (`authFromPbAtom`) -/

/-- `AbiSpec` for `Authenticator::from_pb(sret @ x0, pb @ x1)` cloning `pb.rootKey` and
`pb.macKey` into a fresh `AuthenticatorOwn` at `sret`. -/
@[expose] def authFromPbSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (sret pbPtr : BitVec 64) (dqPb : Dfrac) (pb : ProtoAuthenticator)
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 64 + allocStackNeed
  pre := fun rb =>
    let costP := optAllocPhysCost pb.rootKey.length + optAllocPhysCost pb.macKey.length
    let costS := optAllocSlotsCost pb.rootKey.length + optAllocSlotsCost pb.macKey.length
    ⌜rb.x0 = sret ∧
      rb.x1 = pbPtr ∧
      sret.toNat + 48 ≤ 2 ^ 64 ∧
      pb.rootKey.length ≤ MAX_MALLOC_REQ ∧
      pb.macKey.length ≤ MAX_MALLOC_REQ ∧
      costP ≤ physAvail ∧
      costS ≤ slotsAvail⌝ ∗
    ptsToUninit sret 48 ∗
    ProtoAuthenticatorOwn block pbPtr dqPb pb ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let costP := optAllocPhysCost pb.rootKey.length + optAllocPhysCost pb.macKey.length
    let costS := optAllocSlotsCost pb.rootKey.length + optAllocSlotsCost pb.macKey.length
    AuthenticatorOwn block sret .full (Authenticator.fromPb pb) ∗
    ProtoAuthenticatorOwn block pbPtr dqPb pb ∗
    heap (physAvail - costP) (slotsAvail - costS)

theorem authFromPbSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sret pbPtr : BitVec 64) (dqPb : Dfrac)
    (pb : ProtoAuthenticator) (physAvail slotsAvail allocStackNeed : Nat) :
    (authFromPbSpec heap block sret pbPtr dqPb pb physAvail slotsAvail allocStackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem authFromPbSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sret pbPtr : BitVec 64) (dqPb : Dfrac)
    (pb : ProtoAuthenticator) (physAvail slotsAvail allocStackNeed : Nat) :
    (authFromPbSpec heap block sret pbPtr dqPb pb physAvail slotsAvail allocStackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem spqrByteVec_expose_ptsTo {block : BitVec 64 → Nat → SepProp}
    {hdrPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} :
    SpqrByteVecOwn block hdrPtr dq bs ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧
          bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗
        ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
        ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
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
  apply Carbon.pure_sepConj_elim_left; intro hpure
  refine pure_sepConj_intro_left hpure ?_
  by_cases hcap : cap = 0
  · have hbs0 : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hcap hbs0
    simp only [↓reduceIte, ptsTo_nil]
    sep_cancel
  · simp only [hcap, ↓reduceIte]
    sep_cancel

private theorem spqrByteVec_restore_ptsTo {block : BitVec 64 → Nat → SepProp}
    {hdrPtr bufPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {cap : Nat}
    (hpure : hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗
      ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr dq bs ∗
      (if cap = 0 then emp
       else if dq = .full then
         ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
       else emp)) ⊢
    SpqrByteVecOwn block hdrPtr dq bs := by
  unfold SpqrByteVecOwn
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left hpure ?_
  by_cases hcap : cap = 0
  · have hbs0 : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hcap hbs0
    simp only [↓reduceIte, ptsTo_nil]
    sep_cancel
  · simp only [hcap, ↓reduceIte]
    sep_cancel

private theorem spqrByteVec_mk_cloned {block : BitVec 64 → Nat → SepProp}
    {hdrPtr bufPtr : BitVec 64} {bs : List (BitVec 8)}
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64)
    (hlen63 : bs.length < 2 ^ 63)
    (hne : bufPtr ≠ 0#64)
    (hbnd : bufPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 bs.length) ∗
      ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      (if bs.length = 0 then emp else ptsTo bufPtr .full bs ∗ block bufPtr bs.length)) ⊢
    SpqrByteVecOwn block hdrPtr .full bs := by
  refine Entails.trans ?_ spqrExactByteVecOwn_to_vec
  unfold SpqrExactByteVecOwn
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hhdr, hlen63, hne, hbnd⟩ ?_
  by_cases hz : bs.length = 0 <;> simp only [hz, ↓reduceIte] <;> sep_cancel

private theorem auth_from_pb_pack_sret {block : BitVec 64 → Nat → SepProp}
    {sret out0 out1 : BitVec 64} {pb : ProtoAuthenticator}
    (hsret48 : sret.toNat + 48 ≤ 2 ^ 64)
    (hlt0 : pb.rootKey.length < 2 ^ 63) (hlt1 : pb.macKey.length < 2 ^ 63)
    (hne0 : out0 ≠ 0#64) (hbnd0 : out0.toNat + pb.rootKey.length ≤ 2 ^ 64)
    (hne1 : out1 ≠ 0#64) (hbnd1 : out1.toNat + pb.macKey.length ≤ 2 ^ 64) :
    (ptsTo sret .full (leBytes64 (BitVec.ofNat 64 pb.rootKey.length) ++ leBytes64 out0) ∗
      ptsTo (sret + 16#64) .full
        (leBytes64 (BitVec.ofNat 64 pb.rootKey.length) ++
          leBytes64 (BitVec.ofNat 64 pb.macKey.length)) ∗
      ptsTo (sret + 16#64 + 16#64) .full
        (leBytes64 out1 ++ leBytes64 (BitVec.ofNat 64 pb.macKey.length)) ∗
      (if pb.rootKey.length = 0 then emp else ptsTo out0 .full pb.rootKey ∗ block out0 pb.rootKey.length) ∗
      (if pb.macKey.length = 0 then emp else ptsTo out1 .full pb.macKey ∗ block out1 pb.macKey.length)) ⊢
    AuthenticatorOwn block sret .full (Authenticator.fromPb pb) := by
  dsimp only [AuthenticatorOwn, Authenticator.fromPb]
  rw [← ptsToU64_pair_eq, ← ptsToU64_pair_eq, ← ptsToU64_pair_eq]
  have ha24 : (sret + 16#64) + 8#64 = sret + 24#64 := by rw [BitVec.add_assoc]; rfl
  have ha32 : sret + 16#64 + 16#64 = (sret + 24#64) + 8#64 := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have ha40 : ((sret + 24#64) + 8#64) + 8#64 = (sret + 24#64) + 16#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [ha24, ha32, ha40]
  have hs0 : sret.toNat + 24 ≤ 2 ^ 64 := by omega
  have hs1 : (sret + 24#64).toNat + 24 ≤ 2 ^ 64 := by
    have h24 : (24#64 : BitVec 64).toNat = 24 := rfl
    rw [BitVec.toNat_add, h24]
    rw [Nat.mod_eq_of_lt (b := 2 ^ 64)] <;> omega
  have hmk0 := spqrByteVec_mk_cloned (block := block) (hdrPtr := sret) (bufPtr := out0)
    (bs := pb.rootKey) hs0 hlt0 hne0 hbnd0
  have hmk1 := spqrByteVec_mk_cloned (block := block) (hdrPtr := sret + 24#64) (bufPtr := out1)
    (bs := pb.macKey) hs1 hlt1 hne1 hbnd1
  sep_rw [hmk0]; sep_rw [hmk1]
  exact pure_sepConj_intro_left hsret48 (by sep_cancel)

private theorem proto_auth_pack_pb {block : BitVec 64 → Nat → SepProp}
    {pbPtr buf0 buf1 : BitVec 64} {dqPb : Dfrac} {pb : ProtoAuthenticator} {cap0 cap1 : Nat}
    (hpb48 : pbPtr.toNat + 48 ≤ 2 ^ 64)
    (hp0 : pbPtr.toNat + 24 ≤ 2 ^ 64 ∧ pb.rootKey.length ≤ cap0 ∧ cap0 < 2 ^ 63 ∧
      buf0 ≠ 0#64 ∧ buf0.toNat + cap0 ≤ 2 ^ 64)
    (hp1 : (pbPtr + 24#64).toNat + 24 ≤ 2 ^ 64 ∧ pb.macKey.length ≤ cap1 ∧ cap1 < 2 ^ 63 ∧
      buf1 ≠ 0#64 ∧ buf1.toNat + cap1 ≤ 2 ^ 64) :
    (ptsToU64 pbPtr dqPb (BitVec.ofNat 64 cap0) ∗
      ptsToU64 (pbPtr + 8#64) dqPb buf0 ∗
      ptsToU64 (pbPtr + 16#64) dqPb (BitVec.ofNat 64 pb.rootKey.length) ∗
      ptsTo buf0 dqPb pb.rootKey ∗
      ptsToU64 (pbPtr + 24#64) dqPb (BitVec.ofNat 64 cap1) ∗
      ptsToU64 (pbPtr + 32#64) dqPb buf1 ∗
      ptsToU64 (pbPtr + 40#64) dqPb (BitVec.ofNat 64 pb.macKey.length) ∗
      ptsTo buf1 dqPb pb.macKey ∗
      (if cap0 = 0 then emp else if dqPb = .full then
        ptsToUninit (buf0 + BitVec.ofNat 64 pb.rootKey.length) (cap0 - pb.rootKey.length) ∗
          block buf0 cap0 else emp) ∗
      (if cap1 = 0 then emp else if dqPb = .full then
        ptsToUninit (buf1 + BitVec.ofNat 64 pb.macKey.length) (cap1 - pb.macKey.length) ∗
          block buf1 cap1 else emp)) ⊢
    ProtoAuthenticatorOwn block pbPtr dqPb pb := by
  unfold ProtoAuthenticatorOwn
  have hrest0 := spqrByteVec_restore_ptsTo (block := block) (hdrPtr := pbPtr)
    (bufPtr := buf0) (dq := dqPb) (bs := pb.rootKey) (cap := cap0) hp0
  have hrest1 := spqrByteVec_restore_ptsTo (block := block) (hdrPtr := pbPtr + 24#64)
    (bufPtr := buf1) (dq := dqPb) (bs := pb.macKey) (cap := cap1) hp1
  have ha32 : (pbPtr + 24#64) + 8#64 = pbPtr + 32#64 := by rw [BitVec.add_assoc]; rfl
  have ha40 : (pbPtr + 24#64) + 16#64 = pbPtr + 40#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha32, ha40] at hrest1
  sep_rw [hrest0]; sep_rw [hrest1]
  exact pure_sepConj_intro_left hpb48 (by sep_cancel)

set_option maxHeartbeats 400000 in
theorem auth_from_pb_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (sret pbPtr : BitVec 64) (dqPb : Dfrac) (pb : ProtoAuthenticator)
    (physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded authFromPbAtom pl)
    (hven_shim1 : pl.veneerAt authFromPbAtom.id 0x28 = none)
    (hven_alloc1 : pl.veneerAt authFromPbAtom.id 0x34 = none)
    (hven_memcpy1 : pl.veneerAt authFromPbAtom.id 0x48 = none)
    (hven_shim2 : pl.veneerAt authFromPbAtom.id 0x58 = none)
    (hven_alloc2 : pl.veneerAt authFromPbAtom.id 0x64 = none)
    (hven_memcpy2 : pl.veneerAt authFromPbAtom.id 0x78 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ pa sa : Nat, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block pa sa allocStackNeed))
    (hmemcpy : ∀ (dq : Dfrac) (src : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec dq src)) :
    AbiCallOk onExit (pl.atomAddr authFromPbAtom.id) ctx
      (authFromPbSpec m.Heap m.Block sret pbPtr dqPb pb physAvail slotsAvail allocStackNeed) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [authFromPbSpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hx1, hsret48, hmax0, hmax1, hphys, hslots⟩ => ?_
  subst hx0 hx1
  have hexp_pre :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (64 + allocStackNeed) ∗ ptsToUninit rb.x0 48 ∗
        ProtoAuthenticatorOwn m.Block rb.x1 dqPb pb ∗
        m.Heap physAvail slotsAvail) ⊢
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (64 + allocStackNeed) ∗ ptsToUninit rb.x0 48 ∗
        ⌜rb.x1.toNat + 48 ≤ 2 ^ 64⌝ ∗
        (∃ₛ cap0 : Nat, ∃ₛ buf0 : BitVec 64,
          ⌜rb.x1.toNat + 24 ≤ 2 ^ 64 ∧ pb.rootKey.length ≤ cap0 ∧ cap0 < 2 ^ 63 ∧
            buf0 ≠ 0#64 ∧ buf0.toNat + cap0 ≤ 2 ^ 64⌝ ∗
          ptsToU64 rb.x1 dqPb (BitVec.ofNat 64 cap0) ∗
          ptsToU64 (rb.x1 + 8#64) dqPb buf0 ∗
          ptsToU64 (rb.x1 + 16#64) dqPb (BitVec.ofNat 64 pb.rootKey.length) ∗
          ptsTo buf0 dqPb pb.rootKey ∗
          (if cap0 = 0 then emp else if dqPb = .full then
            ptsToUninit (buf0 + BitVec.ofNat 64 pb.rootKey.length) (cap0 - pb.rootKey.length) ∗
              m.Block buf0 cap0 else emp)) ∗
        (∃ₛ cap1 : Nat, ∃ₛ buf1 : BitVec 64,
          ⌜(rb.x1 + 24#64).toNat + 24 ≤ 2 ^ 64 ∧ pb.macKey.length ≤ cap1 ∧ cap1 < 2 ^ 63 ∧
            buf1 ≠ 0#64 ∧ buf1.toNat + cap1 ≤ 2 ^ 64⌝ ∗
          ptsToU64 (rb.x1 + 24#64) dqPb (BitVec.ofNat 64 cap1) ∗
          ptsToU64 ((rb.x1 + 24#64) + 8#64) dqPb buf1 ∗
          ptsToU64 ((rb.x1 + 24#64) + 16#64) dqPb (BitVec.ofNat 64 pb.macKey.length) ∗
          ptsTo buf1 dqPb pb.macKey ∗
          (if cap1 = 0 then emp else if dqPb = .full then
            ptsToUninit (buf1 + BitVec.ofNat 64 pb.macKey.length) (cap1 - pb.macKey.length) ∗
              m.Block buf1 cap1 else emp)) ∗
        m.Heap physAvail slotsAvail) := by
    unfold ProtoAuthenticatorOwn
    have h0 := spqrByteVec_expose_ptsTo (block := m.Block) (hdrPtr := rb.x1) (dq := dqPb) (bs := pb.rootKey)
    have h1 := spqrByteVec_expose_ptsTo (block := m.Block) (hdrPtr := rb.x1 + 24#64) (dq := dqPb) (bs := pb.macKey)
    sep_rw [h0]; sep_rw [h1]; sep_perm
  have hhoist :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (64 + allocStackNeed) ∗ ptsToUninit rb.x0 48 ∗
        ⌜rb.x1.toNat + 48 ≤ 2 ^ 64⌝ ∗
        (∃ₛ cap0 : Nat, ∃ₛ buf0 : BitVec 64,
          ⌜rb.x1.toNat + 24 ≤ 2 ^ 64 ∧ pb.rootKey.length ≤ cap0 ∧ cap0 < 2 ^ 63 ∧
            buf0 ≠ 0#64 ∧ buf0.toNat + cap0 ≤ 2 ^ 64⌝ ∗
          ptsToU64 rb.x1 dqPb (BitVec.ofNat 64 cap0) ∗
          ptsToU64 (rb.x1 + 8#64) dqPb buf0 ∗
          ptsToU64 (rb.x1 + 16#64) dqPb (BitVec.ofNat 64 pb.rootKey.length) ∗
          ptsTo buf0 dqPb pb.rootKey ∗
          (if cap0 = 0 then emp else if dqPb = .full then
            ptsToUninit (buf0 + BitVec.ofNat 64 pb.rootKey.length) (cap0 - pb.rootKey.length) ∗
              m.Block buf0 cap0 else emp)) ∗
        (∃ₛ cap1 : Nat, ∃ₛ buf1 : BitVec 64,
          ⌜(rb.x1 + 24#64).toNat + 24 ≤ 2 ^ 64 ∧ pb.macKey.length ≤ cap1 ∧ cap1 < 2 ^ 63 ∧
            buf1 ≠ 0#64 ∧ buf1.toNat + cap1 ≤ 2 ^ 64⌝ ∗
          ptsToU64 (rb.x1 + 24#64) dqPb (BitVec.ofNat 64 cap1) ∗
          ptsToU64 ((rb.x1 + 24#64) + 8#64) dqPb buf1 ∗
          ptsToU64 ((rb.x1 + 24#64) + 16#64) dqPb (BitVec.ofNat 64 pb.macKey.length) ∗
          ptsTo buf1 dqPb pb.macKey ∗
          (if cap1 = 0 then emp else if dqPb = .full then
            ptsToUninit (buf1 + BitVec.ofNat 64 pb.macKey.length) (cap1 - pb.macKey.length) ∗
              m.Block buf1 cap1 else emp)) ∗
        m.Heap physAvail slotsAvail) ⊢
      ∃ₛ cap1 : Nat, ∃ₛ buf1 : BitVec 64, ∃ₛ cap0 : Nat, ∃ₛ buf0 : BitVec 64,
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (64 + allocStackNeed) ∗ ptsToUninit rb.x0 48 ∗
          ⌜rb.x1.toNat + 48 ≤ 2 ^ 64⌝ ∗
          (⌜rb.x1.toNat + 24 ≤ 2 ^ 64 ∧ pb.rootKey.length ≤ cap0 ∧ cap0 < 2 ^ 63 ∧
              buf0 ≠ 0#64 ∧ buf0.toNat + cap0 ≤ 2 ^ 64⌝ ∗
            ptsToU64 rb.x1 dqPb (BitVec.ofNat 64 cap0) ∗
            ptsToU64 (rb.x1 + 8#64) dqPb buf0 ∗
            ptsToU64 (rb.x1 + 16#64) dqPb (BitVec.ofNat 64 pb.rootKey.length) ∗
            ptsTo buf0 dqPb pb.rootKey ∗
            (if cap0 = 0 then emp else if dqPb = .full then
              ptsToUninit (buf0 + BitVec.ofNat 64 pb.rootKey.length) (cap0 - pb.rootKey.length) ∗
                m.Block buf0 cap0 else emp)) ∗
          (⌜(rb.x1 + 24#64).toNat + 24 ≤ 2 ^ 64 ∧ pb.macKey.length ≤ cap1 ∧ cap1 < 2 ^ 63 ∧
              buf1 ≠ 0#64 ∧ buf1.toNat + cap1 ≤ 2 ^ 64⌝ ∗
            ptsToU64 (rb.x1 + 24#64) dqPb (BitVec.ofNat 64 cap1) ∗
            ptsToU64 ((rb.x1 + 24#64) + 8#64) dqPb buf1 ∗
            ptsToU64 ((rb.x1 + 24#64) + 16#64) dqPb (BitVec.ofNat 64 pb.macKey.length) ∗
            ptsTo buf1 dqPb pb.macKey ∗
            (if cap1 = 0 then emp else if dqPb = .full then
              ptsToUninit (buf1 + BitVec.ofNat 64 pb.macKey.length) (cap1 - pb.macKey.length) ∗
                m.Block buf1 cap1 else emp)) ∗
          m.Heap physAvail slotsAvail) := by
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    exact Entails.rfl
  refine Reaches.mono_pre (Entails.trans hexp_pre hhoist) ?_
  apply Reaches.exists_left; intro cap1
  apply Reaches.exists_left; intro buf1
  apply Reaches.exists_left; intro cap0
  apply Reaches.exists_left; intro buf0
  have hpull_pures : ∀ {A B C D E F G : SepProp} {P0 P1 P2 : Prop},
      (A ∗ B ∗ C ∗ D ∗ ⌜P0⌝ ∗ (⌜P1⌝ ∗ E) ∗ (⌜P2⌝ ∗ F) ∗ G) ⊢
      (⌜P0 ∧ P1 ∧ P2⌝ ∗ (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ G)) := by
    intro A B C D E F G P0 P1 P2
    have hp : (A ∗ B ∗ C ∗ D ∗ ⌜P0⌝ ∗ (⌜P1⌝ ∗ E) ∗ (⌜P2⌝ ∗ F) ∗ G) =
        (⌜P0⌝ ∗ ⌜P1⌝ ∗ ⌜P2⌝ ∗ (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ G)) := by sep_perm
    rw [hp]
    apply Carbon.pure_sepConj_elim_left; intro h0
    apply Carbon.pure_sepConj_elim_left; intro h1
    apply Carbon.pure_sepConj_elim_left; intro h2
    exact pure_sepConj_intro_left ⟨h0, h1, h2⟩ Entails.rfl
  refine Reaches.mono_pre hpull_pures ?_
  refine Reaches.pure_left fun ⟨hpb48, hp0, hp1⟩ => ?_
  have ha32 : (rb.x1 + 24#64) + 8#64 = rb.x1 + 32#64 := by rw [BitVec.add_assoc]; rfl
  have ha40 : (rb.x1 + 24#64) + 16#64 = rb.x1 + 40#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha32, ha40]
  have hlt0_63 : pb.rootKey.length < 2 ^ 63 := Nat.lt_of_le_of_lt hmax0 max_malloc_req_lt_pow63
  have hlt1_63 : pb.macKey.length < 2 ^ 63 := Nat.lt_of_le_of_lt hmax1 max_malloc_req_lt_pow63
  have hlt0_64 : pb.rootKey.length < 2 ^ 64 := by omega
  have hlt1_64 : pb.macKey.length < 2 ^ 64 := by omega
  have htoNat0 : (BitVec.ofNat 64 pb.rootKey.length).toNat = pb.rootKey.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt0_64]
  have htoNat1 : (BitVec.ofNat 64 pb.macKey.length).toNat = pb.macKey.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1_64]
  have hb0_bnd : buf0.toNat + pb.rootKey.length ≤ 2 ^ 64 := by omega
  have hb1_bnd : buf1.toNat + pb.macKey.length ≤ 2 ^ 64 := by omega
  have hmov1 : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl
  sym_stack_alloc 64
  sym_steps
  by_cases hz0 : pb.rootKey.length = 0
  · have hbv0 : BitVec.ofNat 64 pb.rootKey.length = 0#64 := by rw [hz0]
    rw [hbv0]
    sym_steps
    by_cases hz1 : pb.macKey.length = 0
    · have hbv1 : BitVec.ofNat 64 pb.macKey.length = 0#64 := by rw [hz1]
      rw [hbv1]
      sym_steps
      sym_stack_free
      simp only [ldp_pair_fst, ldp_pair_snd]
      sym_ret
      rw [hmov1]
      have hcost_p : optAllocPhysCost pb.rootKey.length + optAllocPhysCost pb.macKey.length = 0 := by
        simp [optAllocPhysCost, hz0, hz1]
      have hcost_s : optAllocSlotsCost pb.rootKey.length + optAllocSlotsCost pb.macKey.length = 0 := by
        simp [optAllocSlotsCost, hz0, hz1]
      rw [hcost_p, hcost_s, Nat.sub_zero, Nat.sub_zero]
      have hpack0 := auth_from_pb_pack_sret (block := m.Block) (sret := rb.x0)
        (out0 := 1#64) (out1 := 1#64) hsret48 hlt0_63 hlt1_63
        (by decide) (by rw [hz0]; decide) (by decide) (by rw [hz1]; decide)
      simp only [hz0, hz1, ↓reduceIte] at hpack0
      have hpack_pb := proto_auth_pack_pb (block := m.Block) (dqPb := dqPb) hpb48 hp0 hp1
      rw [hbv0, hbv1] at hpack_pb
      refine Entails.trans ?_ (bupd_intro _)
      sep_rw [hpack0]; sep_rw [hpack_pb]
      sep_cancel
    · have hne1 : BitVec.ofNat 64 pb.macKey.length ≠ 0#64 := ofNat64_ne_zero hz1 hlt1_64
      have hcost_p : optAllocPhysCost pb.rootKey.length + optAllocPhysCost pb.macKey.length =
          mallocPhysCost pb.macKey.length := by simp [optAllocPhysCost, hz0, hz1]
      have hcost_s : optAllocSlotsCost pb.rootKey.length + optAllocSlotsCost pb.macKey.length =
          mallocSlotsCost pb.macKey.length := by simp [optAllocSlotsCost, hz0, hz1]
      rw [hcost_p] at hphys
      rw [hcost_s] at hslots
      sym_branch hbr1
      · sym_steps
        sym_call hshim
        sym_steps
        have hpure_alloc1 :
            1 ≤ (BitVec.ofNat 64 pb.macKey.length).toNat ∧
              (BitVec.ofNat 64 pb.macKey.length).toNat ≤ MAX_MALLOC_REQ ∧
              (1#64 : BitVec 64).toNat ≤ 16 ∧
              (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 pb.macKey.length).toNat ∧
              mallocPhysCost (BitVec.ofNat 64 pb.macKey.length).toNat ≤ physAvail ∧
              mallocSlotsCost (BitVec.ofNat 64 pb.macKey.length).toNat ≤ slotsAvail := by
          rw [htoNat1]
          exact ⟨by omega, hmax1, by decide, by change 1 ≤ _; omega, hphys, hslots⟩
        have halloc1 := halloc physAvail slotsAvail
        sym_call halloc1
        refine reaches_pull_pure_4 fun ⟨hnew1_ne, _, _, hnew1_bnd⟩ => ?_
        obtain ⟨out1, hout1⟩ := name_alloc_ptr hnew1_ne
        rw [hout1] at hnew1_ne hnew1_bnd ⊢
        sym_branch hbr_oom1
        · exfalso; exact hnew1_ne (by simpa using hbr_oom1)
        · sym_steps
          have hmc1_pure :
              pb.macKey.length = (BitVec.ofNat 64 pb.macKey.length).toNat ∧
                out1.toNat + (BitVec.ofNat 64 pb.macKey.length).toNat ≤ 2 ^ 64 ∧
                buf1.toNat + (BitVec.ofNat 64 pb.macKey.length).toNat ≤ 2 ^ 64 :=
            ⟨htoNat1.symm, hnew1_bnd, by rw [htoNat1]; exact hb1_bnd⟩
          have hmc1 := hmemcpy dqPb pb.macKey
          sym_call hmc1
          sym_steps
          sym_stack_free
          simp only [ldp_pair_fst, ldp_pair_snd]
          sym_ret
          rw [htoNat1] at hnew1_bnd ⊢
          rw [hmov1, hcost_p, hcost_s]
          have hpack0 := auth_from_pb_pack_sret (block := m.Block) (sret := rb.x0)
            (out0 := 1#64) (out1 := out1) hsret48 hlt0_63 hlt1_63
            (by decide) (by rw [hz0]; decide) hnew1_ne hnew1_bnd
          simp only [hz0, hz1, ↓reduceIte] at hpack0
          have hpack_pb := proto_auth_pack_pb (block := m.Block) (dqPb := dqPb) hpb48 hp0 hp1
          rw [hbv0] at hpack_pb
          refine Entails.trans ?_ (bupd_intro _)
          sep_rw [hpack0]; sep_rw [hpack_pb]
          sep_cancel
      · exfalso; exact hne1 (by simpa using hbr1)
  · have hne0 : BitVec.ofNat 64 pb.rootKey.length ≠ 0#64 := ofNat64_ne_zero hz0 hlt0_64
    have hcost_p0 : optAllocPhysCost pb.rootKey.length = mallocPhysCost pb.rootKey.length := by
      simp [optAllocPhysCost, hz0]
    have hcost_s0 : optAllocSlotsCost pb.rootKey.length = mallocSlotsCost pb.rootKey.length := by
      simp [optAllocSlotsCost, hz0]
    rw [hcost_p0] at hphys
    rw [hcost_s0] at hslots
    sym_branch hbr0
    · exfalso; exact hne0 (by simpa using hbr0)
    · sym_steps
      sym_call hshim
      sym_steps
      have hpure_alloc0 :
          1 ≤ (BitVec.ofNat 64 pb.rootKey.length).toNat ∧
            (BitVec.ofNat 64 pb.rootKey.length).toNat ≤ MAX_MALLOC_REQ ∧
            (1#64 : BitVec 64).toNat ≤ 16 ∧
            (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 pb.rootKey.length).toNat ∧
            mallocPhysCost (BitVec.ofNat 64 pb.rootKey.length).toNat ≤ physAvail ∧
            mallocSlotsCost (BitVec.ofNat 64 pb.rootKey.length).toNat ≤ slotsAvail := by
        rw [htoNat0]
        exact ⟨by omega, hmax0, by decide, by change 1 ≤ _; omega, by omega, by omega⟩
      have halloc0 := halloc physAvail slotsAvail
      sym_call halloc0
      refine reaches_pull_pure_4 fun ⟨hnew0_ne, _, _, hnew0_bnd⟩ => ?_
      obtain ⟨out0, hout0⟩ := name_alloc_ptr hnew0_ne
      rw [hout0] at hnew0_ne hnew0_bnd ⊢
      sym_branch hbr_oom0
      · exfalso; exact hnew0_ne (by simpa using hbr_oom0)
      · sym_steps
        have hmc0_pure :
            pb.rootKey.length = (BitVec.ofNat 64 pb.rootKey.length).toNat ∧
              out0.toNat + (BitVec.ofNat 64 pb.rootKey.length).toNat ≤ 2 ^ 64 ∧
              buf0.toNat + (BitVec.ofNat 64 pb.rootKey.length).toNat ≤ 2 ^ 64 :=
          ⟨htoNat0.symm, hnew0_bnd, by rw [htoNat0]; exact hb0_bnd⟩
        have hmc0 := hmemcpy dqPb pb.rootKey
        sym_call hmc0
        sym_steps
        rw [htoNat0] at hnew0_bnd
        by_cases hz1 : pb.macKey.length = 0
        · have hbv1 : BitVec.ofNat 64 pb.macKey.length = 0#64 := by rw [hz1]
          have hcost_p1 : optAllocPhysCost pb.macKey.length = 0 := by simp [optAllocPhysCost, hz1]
          have hcost_s1 : optAllocSlotsCost pb.macKey.length = 0 := by simp [optAllocSlotsCost, hz1]
          rw [hbv1]
          sym_steps
          sym_stack_free
          simp only [ldp_pair_fst, ldp_pair_snd]
          sym_ret
          rw [hmov1, htoNat0, hcost_p0, hcost_p1, hcost_s0, hcost_s1, Nat.add_zero, Nat.add_zero]
          have hpack0 := auth_from_pb_pack_sret (block := m.Block) (sret := rb.x0)
            (out0 := out0) (out1 := 1#64) hsret48 hlt0_63 hlt1_63
            hnew0_ne hnew0_bnd (by decide) (by rw [hz1]; decide)
          simp only [hz0, hz1, ↓reduceIte] at hpack0
          have hpack_pb := proto_auth_pack_pb (block := m.Block) (dqPb := dqPb) hpb48 hp0 hp1
          rw [hbv1] at hpack_pb
          refine Entails.trans ?_ (bupd_intro _)
          sep_rw [hpack0]; sep_rw [hpack_pb]
          sep_cancel
        · have hne1 : BitVec.ofNat 64 pb.macKey.length ≠ 0#64 := ofNat64_ne_zero hz1 hlt1_64
          have hcost_p1 : optAllocPhysCost pb.macKey.length = mallocPhysCost pb.macKey.length := by
            simp [optAllocPhysCost, hz1]
          have hcost_s1 : optAllocSlotsCost pb.macKey.length = mallocSlotsCost pb.macKey.length := by
            simp [optAllocSlotsCost, hz1]
          rw [hcost_p1] at hphys
          rw [hcost_s1] at hslots
          sym_branch hbr1
          · exfalso; exact hne1 (by simpa using hbr1)
          · sym_steps
            sym_call hshim
            sym_steps
            rw [htoNat0]
            have hpure_alloc1 :
                1 ≤ (BitVec.ofNat 64 pb.macKey.length).toNat ∧
                  (BitVec.ofNat 64 pb.macKey.length).toNat ≤ MAX_MALLOC_REQ ∧
                  (1#64 : BitVec 64).toNat ≤ 16 ∧
                  (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 pb.macKey.length).toNat ∧
                  mallocPhysCost (BitVec.ofNat 64 pb.macKey.length).toNat ≤
                    physAvail - mallocPhysCost pb.rootKey.length ∧
                  mallocSlotsCost (BitVec.ofNat 64 pb.macKey.length).toNat ≤
                    slotsAvail - mallocSlotsCost pb.rootKey.length := by
              rw [htoNat1]
              exact ⟨by omega, hmax1, by decide, by change 1 ≤ _; omega, by omega, by omega⟩
            have halloc1 := halloc (physAvail - mallocPhysCost pb.rootKey.length)
              (slotsAvail - mallocSlotsCost pb.rootKey.length)
            sym_call halloc1
            refine reaches_pull_pure_4 fun ⟨hnew1_ne, _, _, hnew1_bnd⟩ => ?_
            obtain ⟨out1, hout1⟩ := name_alloc_ptr hnew1_ne
            rw [hout1] at hnew1_ne hnew1_bnd ⊢
            sym_branch hbr_oom1
            · exfalso; exact hnew1_ne (by simpa using hbr_oom1)
            · sym_steps
              have hmc1_pure :
                  pb.macKey.length = (BitVec.ofNat 64 pb.macKey.length).toNat ∧
                    out1.toNat + (BitVec.ofNat 64 pb.macKey.length).toNat ≤ 2 ^ 64 ∧
                    buf1.toNat + (BitVec.ofNat 64 pb.macKey.length).toNat ≤ 2 ^ 64 :=
                ⟨htoNat1.symm, hnew1_bnd, by rw [htoNat1]; exact hb1_bnd⟩
              have hmc1 := hmemcpy dqPb pb.macKey
              sym_call hmc1
              sym_steps
              sym_stack_free
              simp only [ldp_pair_fst, ldp_pair_snd]
              sym_ret
              rw [htoNat1] at hnew1_bnd ⊢
              rw [Nat.sub_sub, Nat.sub_sub, hcost_p0, hcost_p1, hcost_s0, hcost_s1]
              have hpack0 := auth_from_pb_pack_sret (block := m.Block) (sret := rb.x0)
                (out0 := out0) (out1 := out1) hsret48 hlt0_63 hlt1_63
                hnew0_ne hnew0_bnd hnew1_ne hnew1_bnd
              simp only [hz0, hz1, ↓reduceIte] at hpack0
              have hpack_pb := proto_auth_pack_pb (block := m.Block) (dqPb := dqPb) hpb48 hp0 hp1
              refine Entails.trans ?_ (bupd_intro _)
              sep_rw [hpack0]; sep_rw [hpack_pb]
              sep_cancel

end LibsignalBinary.Proofs.Spqr.KdfSlice
