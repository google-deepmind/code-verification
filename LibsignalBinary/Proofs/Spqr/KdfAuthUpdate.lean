/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KdfConcat -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KdfUpdateBase -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5AuthUpdateDecomp
import LibsignalBinary.Proofs.Spqr.RawVecBase
import LibsignalBinary.Proofs.Spqr.KdfPure
import LibsignalBinary.Proofs.Spqr.KdfExpandPure
import LibsignalBinary.Proofs.Spqr.KdfAuthBase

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
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs
  emp ptsTo ptsToU64 ptsToUninit ptsTo_nil ptsTo_append ptsToUninit_add
  ptsTo_uninit_of_full
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (CALLOC_ALLZEROP_ZERO_MAX MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost freePhysRefund
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (
  rustAllocSym rustAllocZeroedSym rustDeallocSym rustNoAllocShimSym
  rustNoAllocShimSpec rdlAllocSpec rdlAllocZeroedSpec
)
open CryptoGames.HMAC (ShaState toBEBytes)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch Authenticator hkdfToSliceUnchecked hkdfToVecUnchecked
)
open LibsignalBinary.Proofs.Spqr.Defs (
  extMemcpySym SpqrByteVecOwn AuthenticatorOwn
)
open LibsignalBinary.Proofs.Spqr.KdfConcat (
  sliceConcatAtom optAllocPhysCost optAllocSlotsCost SpqrExactByteVecOwn spqrExactByteVecOwn_to_vec
  slice_concat2_exact_atom_ok ofNat64_ne_zero
)
open LibsignalBinary.Proofs.Spqr.KdfUpdateBase (
  hkdfToSliceAtom hkdfToSliceSpec
)
open LibsignalBinary.Generated.Spqr (
  rNvMs1_NtCs9vWyNfiRYgx_4spqr13authenticatorNtB5_13Authenticator6updateAtom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_138Atom cst32_off0Atom
)

abbrev authUpdateAtom :=
  rNvMs1_NtCs9vWyNfiRYgx_4spqr13authenticatorNtB5_13Authenticator6updateAtom

abbrev lanon138Atom := lanon_ee2a7c9dd87421076c4efda6f1cccc03_138Atom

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

#derive_abi_frames authUpdateSpec

open GeneratedLean.VDec.SpqrV5AuthUpdateDecomp (
  spqrAuthUpdate_cc spqrAuthUpdate_ccEntries spqrAuthUpdate_ccTable
  spqrAuthUpdate_hints spqrAuthUpdate_l1 spqrAuthUpdate_l2
  spqrAuthUpdate_lowerSound spqrAuthUpdate_lowerSoundWith
)

private def authUpdateHintsLive : ProofLib.Arm64.V4.Arm64AtomHints :=
  { spqrAuthUpdate_hints with
    blocks := spqrAuthUpdate_hints.blocks.map fun b =>
      if b.off == 404 then { b with insnsLen := 0, dead := true } else b }

private def authUpdateFnL1Live : ProofLib.V4.V4Fn :=
  { spqrAuthUpdate_l1 with
    blocks := spqrAuthUpdate_l1.blocks.set 12 { params := [], ops := [], term := .unreachable } }

private def authUpdateFnL2Live : ProofLib.V4.V4Fn :=
  ProofLib.V4.L2.raiseFn .erased authUpdateFnL1Live {}

private theorem authUpdateFnL1Live_ok :
    ProofLib.Arm64.V4.checkArm64Atom authUpdateAtom spqrAuthUpdate_ccTable
      authUpdateHintsLive authUpdateFnL1Live = true := by
  decide +kernel

private theorem authUpdateFnL1Live_noTls :
    ProofLib.Arm64.V4.fnUsesTlsBase authUpdateFnL1Live = false := by
  decide

private theorem authUpdate_ab_rel {ab : ProofLib.V4.AllocaId → BitVec 64}
    (hab : ProofLib.Arm64.V4.FrameChunksAbLayout
      authUpdateHintsLive.frameSize authUpdateHintsLive.chunks ab) :
    ab 1 = (ab 0 + 80#64) + 24#64 := by
  rcases hab with ⟨entrySp, _, hab_eq⟩
  have hab0 : ab 0 = entrySp + BitVec.ofInt 64 (-160) := by rw [hab_eq]; rfl
  have hab1 : ab 1 = entrySp + BitVec.ofInt 64 (-56) := by rw [hab_eq]; rfl
  rw [hab0, hab1]; bv_omega

private theorem authUpdate_liveVeneers {pl : LinkPlacement}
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
    (hven_free_ikm : pl.veneerAt authUpdateAtom.id 0x174 = none) :
    emp ⊢ ProofLib.Arm64.V4.AtomLiveVeneersLoaded authUpdateAtom authUpdateHintsLive pl := by
  refine ProofLib.Arm64.V4.atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => ?_
  have hall : authUpdateAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if authUpdateHintsLive.blocks.any (fun b =>
            !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) then
          [0x40, 0x74, 0x80, 0x8c, 0xbc, 0xc0, 0xcc, 0xf0,
            0x100, 0x10c, 0x130, 0x14c, 0x160, 0x174].contains r.offset
        else true
      else true) = true := by decide
  rw [List.all_eq_true] at hall
  have hr' := hall r hr
  have hliveB : authUpdateHintsLive.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true := by
    rw [List.any_eq_true]
    rcases hlive with ⟨b, hb, hnd, hlo, hhi⟩
    exact ⟨b, hb, by simp [hnd, hlo, hhi]⟩
  rcases hkind with hk | hk <;> simp [hk, hliveB] at hr' <;>
    rcases hr' with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> assumption

private def authUpdateSymAddr (pl : LinkPlacement) : ProofLib.V4.SymId → BitVec 64
  | 0 => pl.atomAddr sliceConcatAtom.id
  | 1 => pl.atomAddr lanon138Atom.id
  | 2 => pl.symAddr rustNoAllocShimSym
  | 3 => pl.symAddr rustAllocZeroedSym
  | 4 => pl.atomAddr cst32_off0Atom.id
  | 5 => pl.atomAddr hkdfToSliceAtom.id
  | 6 => pl.symAddr rustAllocSym
  | 7 => pl.symAddr rustDeallocSym
  | 8 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
  | 9 => pl.atomAddr authUpdateAtom.id
  | _ => 0#64

private def authUpdateStackOf (allocStackNeed allocZeroedStackNeed compressStackNeed freeStackNeed : Nat) :
    ProofLib.V4.SymId → Nat
  | 0 => 96 + allocStackNeed
  | 2 => 0
  | 3 => allocZeroedStackNeed
  | 5 => 1232 + compressStackNeed
  | 6 => allocStackNeed
  | 7 => freeStackNeed
  | 9 => 1392 + allocStackNeed + allocZeroedStackNeed + compressStackNeed + freeStackNeed
  | _ => 0

private def sliceConcatV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sret slicesPtr p0 p1 : BitVec 64) (dqArr dq0 dq1 : Dfrac)
    (s0 s1 : List (BitVec 8)) (physAvail slotsAvail : Nat) : ProofLib.V4.V4CallSpec SepProp :=
  ProofLib.Arm64.V4.Bridges.mkV4GprSpec 1 3 1
    (fun xs =>
      let tot := s0.length + s1.length
      ⌜xs = [sret, slicesPtr, 2#64] ∧
        sret.toNat + 24 ≤ 2 ^ 64 ∧ slicesPtr.toNat + 32 ≤ 2 ^ 64 ∧
        p0.toNat + s0.length ≤ 2 ^ 64 ∧ p1.toNat + s1.length ≤ 2 ^ 64 ∧
        tot ≤ MAX_MALLOC_REQ ∧ optAllocPhysCost tot ≤ physAvail ∧ optAllocSlotsCost tot ≤ slotsAvail⌝ ∗
      ptsToUninit sret 24 ∗
      ptsToU64 slicesPtr dqArr p0 ∗
      ptsToU64 (slicesPtr + 8#64) dqArr (BitVec.ofNat 64 s0.length) ∗
      ptsToU64 (slicesPtr + 16#64) dqArr p1 ∗
      ptsToU64 (slicesPtr + 24#64) dqArr (BitVec.ofNat 64 s1.length) ∗
      ptsTo p0 dq0 s0 ∗ ptsTo p1 dq1 s1 ∗ heap physAvail slotsAvail)
    (fun _ _ =>
      let tot := s0.length + s1.length
      SpqrExactByteVecOwn block sret .full (s0 ++ s1) ∗
      ptsToU64 slicesPtr dqArr p0 ∗
      ptsToU64 (slicesPtr + 8#64) dqArr (BitVec.ofNat 64 s0.length) ∗
      ptsToU64 (slicesPtr + 16#64) dqArr p1 ∗
      ptsToU64 (slicesPtr + 24#64) dqArr (BitVec.ofNat 64 s1.length) ∗
      ptsTo p0 dq0 s0 ∗ ptsTo p1 dq1 s1 ∗
      heap (physAvail - optAllocPhysCost tot) (slotsAvail - optAllocSlotsCost tot))

private def noAllocShimV4Spec : ProofLib.V4.V4CallSpec SepProp :=
  ProofLib.Arm64.V4.Bridges.mkV4GprSpec 2 0 0 (fun _ => emp) (fun _ _ => emp)

private def allocZeroedV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pa sa : Nat) : ProofLib.V4.V4CallSpec SepProp :=
  ProofLib.Arm64.V4.Bridges.mkV4GprSpec 3 2 1
    (fun xs =>
      match xs with
      | [reqBv, alignBv] =>
        let req := reqBv.toNat
        let align := alignBv.toNat
        ⌜1 ≤ req ∧ req ≤ CALLOC_ALLZEROP_ZERO_MAX ∧ align ≤ 16 ∧ align ≤ req ∧
          mallocPhysCost req ≤ pa ∧ mallocSlotsCost req ≤ sa⌝ ∗ heap pa sa
      | _ => ⌜False⌝)
    (fun xs rs =>
      match xs, rs with
      | [reqBv, _], [ptr] =>
        let req := reqBv.toNat
        ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
        ptsTo ptr .full (List.replicate req 0#8) ∗ block ptr req ∗
        heap (pa - mallocPhysCost req) (sa - mallocSlotsCost req)
      | _, _ => ⌜False⌝)

private def allocV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pa sa : Nat) : ProofLib.V4.V4CallSpec SepProp :=
  ProofLib.Arm64.V4.Bridges.mkV4GprSpec 3 2 1
    (fun xs =>
      match xs with
      | [reqBv, alignBv] =>
        let req := reqBv.toNat
        let align := alignBv.toNat
        ⌜1 ≤ req ∧ req ≤ MAX_MALLOC_REQ ∧ align ≤ 16 ∧ align ≤ req ∧
          mallocPhysCost req ≤ pa ∧ mallocSlotsCost req ≤ sa⌝ ∗ heap pa sa
      | _ => ⌜False⌝)
    (fun xs rs =>
      match xs, rs with
      | [reqBv, _], [ptr] =>
        let req := reqBv.toNat
        ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
        ptsToUninit ptr req ∗ block ptr req ∗
        heap (pa - mallocPhysCost req) (sa - mallocSlotsCost req)
      | _, _ => ⌜False⌝)

private def freeBlockV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req pa sa : Nat) : ProofLib.V4.V4CallSpec SepProp :=
  ProofLib.Arm64.V4.Bridges.mkV4GprSpec 5 3 0
    (fun xs =>
      match xs with
      | [p, _, _] => ⌜p = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap pa sa
      | _ => ⌜False⌝)
    (fun _ _ => heap (pa + freePhysRefund req) sa)

private def hkdfToSliceV4Spec (F : ShaState → List (BitVec 8) → ShaState)
    (shaInv : SepProp) (saltPtr ikmPtr infoPtr okmPtr : BitVec 64)
    (ikm info : List (BitVec 8)) : ProofLib.V4.V4CallSpec SepProp :=
  ProofLib.Arm64.V4.Bridges.mkV4GprSpec 4 8 1
    (fun xs =>
      ⌜xs = [saltPtr, 32#64, ikmPtr, BitVec.ofNat 64 ikm.length,
          infoPtr, BitVec.ofNat 64 info.length, okmPtr, 64#64] ∧
        saltPtr.toNat + 32 ≤ 2 ^ 64 ∧ ikmPtr.toNat + ikm.length ≤ 2 ^ 64 ∧
        infoPtr.toNat + info.length ≤ 2 ^ 64 ∧ okmPtr.toNat + 64 ≤ 2 ^ 64 ∧
        ikm.length < 2 ^ 60 ∧ info.length < 2 ^ 60⌝ ∗
      shaInv ∗ ptsTo saltPtr .discarded (List.replicate 32 0#8) ∗
      ptsTo ikmPtr .full ikm ∗ ptsTo infoPtr .full info ∗ ptsToUninit okmPtr 64)
    (fun _ _ =>
      shaInv ∗ ptsTo saltPtr .discarded (List.replicate 32 0#8) ∗
      ptsTo ikmPtr .full ikm ∗ ptsTo infoPtr .full info ∗
      ptsTo okmPtr .full (hkdfToSliceUnchecked F (List.replicate 32 0#8) ikm info 64))

private def authUpdateExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl)
    (auth : Authenticator) (ep : Epoch) (k : List (BitVec 8)) :
    ProofLib.Arm64.V4.Arm64EnvCtx where
  symAddr := authUpdateSymAddr pl
  callConvs := spqrAuthUpdate_ccTable
  calls := fun sym cc sp =>
    match sym, cc with
    | 0, 1 => ∃ sret slicesPtr p0 p1 dqArr dq0 dq1 s0 s1 pa sa,
        sp = sliceConcatV4Spec m.Heap m.Block sret slicesPtr p0 p1 dqArr dq0 dq1 s0 s1 pa sa
    | 2, 2 => sp = noAllocShimV4Spec
    | 3, 3 => ∃ pa sa, sp = allocZeroedV4Spec m.Heap m.Block pa sa
    | 5, 4 => ∃ pa sa ikmPtr infoPtr okmPtr,
        sp = hkdfToSliceV4Spec F (m.Heap pa sa) (pl.atomAddr cst32_off0Atom.id)
          ikmPtr infoPtr okmPtr (auth.rootKey ++ k) (Authenticator.updateLabel ++ toBEBytes 8 ep)
    | 6, 3 => ∃ pa sa, sp = allocV4Spec m.Heap m.Block pa sa
    | 7, 5 => ∃ ptr req pa sa, sp = freeBlockV4Spec m.Heap m.Block ptr req pa sa
    | _, _ => False
  callsInd := fun _ _ _ => False

private def authUpdateMidProg : ProofLib.Core.V5.MidProg :=
  ProofLib.Core.V5.MidProg.add ProofLib.Core.V5.MidProg.empty 9
    { fn := authUpdateFnL2Live, cc := 0,
      abPred := ProofLib.Arm64.V4.FrameChunksAbLayout
        authUpdateHintsLive.frameSize authUpdateHintsLive.chunks }

private theorem authUpdateExtSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl)
    (auth : Authenticator) (ep : Epoch) (k : List (BitVec 8))
    (allocStackNeed allocZeroedStackNeed compressStackNeed freeStackNeed : Nat)
    (hcode_cat : ctx ⊢ CodeAtomLoaded sliceConcatAtom pl)
    (hven_cat_shim : pl.veneerAt sliceConcatAtom.id 0x5c = none)
    (hven_cat_alloc : pl.veneerAt sliceConcatAtom.id 0x68 = none)
    (hven_cat_mc0 : pl.veneerAt sliceConcatAtom.id 0xa8 = none)
    (hven_cat_mc1 : pl.veneerAt sliceConcatAtom.id 0xe0 = none)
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
    ProofLib.Arm64.V5.Arm64ExtSound onExit ctx (authUpdateExt F m auth ep k)
      (authUpdateStackOf allocStackNeed allocZeroedStackNeed compressStackNeed freeStackNeed) .sysv := by
  intro sym ccId cc sig sp hCall hCc hSig
  match sym, ccId with
  | 0, 1 =>
    rcases hCall with ⟨sret, slicesPtr, p0, p1, dqArr, dq0, dq1, s0, s1, pa, sa, rfl⟩
    cases (Option.some.inj (hCc.symm.trans (show spqrAuthUpdate_ccTable.lookup 1 = some _ from rfl))).symm
    cases (Option.some.inj (hSig.symm.trans rfl)).symm
    refine ProofLib.Arm64.V5.fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun rb => ?_) (fun _ _ => Entails.rfl)
      (slice_concat2_exact_atom_ok m sret slicesPtr p0 p1 dqArr dq0 dq1 s0 s1 pa sa allocStackNeed
        hcode_cat hven_cat_shim hven_cat_alloc hven_cat_mc0 hven_cat_mc1 hshim (halloc pa sa) hmemcpy)
    simp only [ProofLib.Arm64.V5.aapcs64GprVals, KdfConcat.sliceConcat2ExactSpec]
    refine AtomSep.pure_sepConj_elim_left fun ⟨hxs, h1, h2, h3, h4, h5, h6, h7⟩ => ?_
    simp only [List.cons.injEq, and_true] at hxs
    exact AtomSep.pure_sepConj_intro_left ⟨hxs.1, hxs.2.1, hxs.2.2, h1, h2, h3, h4, h5, h6, h7⟩ Entails.rfl
  | 2, 2 =>
    subst hCall
    cases (Option.some.inj (hCc.symm.trans (show spqrAuthUpdate_ccTable.lookup 2 = some _ from rfl))).symm
    cases (Option.some.inj (hSig.symm.trans rfl)).symm
    exact ProofLib.Arm64.V5.fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hshim
  | 3, 3 =>
    rcases hCall with ⟨pa, sa, rfl⟩
    cases (Option.some.inj (hCc.symm.trans (show spqrAuthUpdate_ccTable.lookup 3 = some _ from rfl))).symm
    cases (Option.some.inj (hSig.symm.trans rfl)).symm
    refine ProofLib.Arm64.V5.fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _)
      (fun _ => by simp only [ProofLib.Arm64.V5.aapcs64GprVals, rdlAllocZeroedSpec]; exact Entails.rfl)
      (fun _ _ => by
        simp only [ProofLib.Arm64.V5.aapcs64GprVals, rdlAllocZeroedSpec]
        exact AtomSep.pure_sepConj_elim_left fun ⟨h1, h2, _, h4⟩ => AtomSep.pure_sepConj_intro_left ⟨h1, h2, h4⟩ Entails.rfl)
      (hallocz pa sa)
  | 5, 4 =>
    rcases hCall with ⟨pa, sa, ikmPtr, infoPtr, okmPtr, rfl⟩
    cases (Option.some.inj (hCc.symm.trans (show spqrAuthUpdate_ccTable.lookup 4 = some _ from rfl))).symm
    cases (Option.some.inj (hSig.symm.trans rfl)).symm
    refine ProofLib.Arm64.V5.fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun rb => ?_) (fun _ _ => Entails.rfl)
      (hslice pa sa ikmPtr infoPtr okmPtr)
    simp only [ProofLib.Arm64.V5.aapcs64GprVals, hkdfToSliceSpec]
    refine AtomSep.pure_sepConj_elim_left fun ⟨hxs, h1, h2, h3, h4, h5, h6⟩ => ?_
    simp only [List.cons.injEq, and_true] at hxs
    rcases hxs with ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7⟩
    refine AtomSep.pure_sepConj_intro_left ?_ Entails.rfl
    simp only [List.length_replicate]
    exact ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, h1, by decide, h2, h5, h3, h6, h4, by decide⟩
  | 6, 3 =>
    rcases hCall with ⟨pa, sa, rfl⟩
    cases (Option.some.inj (hCc.symm.trans (show spqrAuthUpdate_ccTable.lookup 3 = some _ from rfl))).symm
    cases (Option.some.inj (hSig.symm.trans rfl)).symm
    refine ProofLib.Arm64.V5.fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _)
      (fun _ => by simp only [ProofLib.Arm64.V5.aapcs64GprVals, rdlAllocSpec]; exact Entails.rfl)
      (fun _ _ => by
        simp only [ProofLib.Arm64.V5.aapcs64GprVals, rdlAllocSpec]
        exact AtomSep.pure_sepConj_elim_left fun ⟨h1, h2, _, h4⟩ => AtomSep.pure_sepConj_intro_left ⟨h1, h2, h4⟩ Entails.rfl)
      (halloc pa sa)
  | 7, 5 =>
    rcases hCall with ⟨ptr, req, pa, sa, rfl⟩
    cases (Option.some.inj (hCc.symm.trans (show spqrAuthUpdate_ccTable.lookup 5 = some _ from rfl))).symm
    cases (Option.some.inj (hSig.symm.trans rfl)).symm
    exact ProofLib.Arm64.V5.fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _)
      (fun _ => by simp only [ProofLib.Arm64.V5.aapcs64GprVals, freeBlockBudgetSpec]; exact Entails.rfl)
      (fun _ _ => Entails.rfl) (hfree ptr req pa sa)
  | 0, 0 | 0, _ + 2 | 1, _ | 2, 0 | 2, 1 | 2, _ + 3 | 3, 0 | 3, 1 | 3, 2 | 3, _ + 4
  | 4, _ | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, _ + 5 | 6, 0 | 6, 1 | 6, 2 | 6, _ + 4
  | 7, 0 | 7, 1 | 7, 2 | 7, 3 | 7, 4 | 7, _ + 6 | _ + 8, _ => exact False.elim hCall

private theorem authUpdateLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl)
    (auth : Authenticator) (ep : Epoch) (k : List (BitVec 8))
    (allocStackNeed allocZeroedStackNeed compressStackNeed freeStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded authUpdateAtom pl)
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
    (hExt : ProofLib.Arm64.V5.Arm64ExtSound onExit ctx (authUpdateExt F m auth ep k)
      (authUpdateStackOf allocStackNeed allocZeroedStackNeed compressStackNeed freeStackNeed) .sysv) :
    ProofLib.Arm64.V5.Arm64ProgLinked onExit ctx authUpdateMidProg (authUpdateExt F m auth ep k)
      (authUpdateStackOf allocStackNeed allocZeroedStackNeed compressStackNeed freeStackNeed) .sysv := by
  refine ProofLib.Arm64.V5.arm64ProgLinked_add (ProofLib.Arm64.V5.arm64ProgLinked_empty hExt)
    (cc := spqrAuthUpdate_cc) rfl fun envCtx hSym _ hCc hCalls => ?_
  have hVen : ctx ⊢ ProofLib.Arm64.V4.AtomLiveVeneersLoaded authUpdateAtom authUpdateHintsLive pl := by
    rw [← AtomSep.emp_sepConj ctx]
    exact Entails.trans (AtomSep.sepConj_mono_left _
      (authUpdate_liveVeneers hven_cat1 hven_cat2 hven_shim0 hven_allocz hven_hkdf hven_shim1
        hven_alloc1 hven_free_rk hven_shim2 hven_alloc2 hven_free_mk hven_free_kdf
        hven_free_info hven_free_ikm)) (AtomSep.sepConj_elim_left _ _)
  let maxCallee := 1232 + allocStackNeed + allocZeroedStackNeed + compressStackNeed + freeStackNeed
  let stackOf := authUpdateStackOf allocStackNeed allocZeroedStackNeed compressStackNeed freeStackNeed
  have hL1 : ProofLib.Arm64.V4.Arm64AbiLowerSoundTermNoTpidrWith onExit
      (pl.atomAddr authUpdateAtom.id) ctx envCtx spqrAuthUpdate_cc
      (authUpdateHintsLive.frameSize + maxCallee) .sysv
      (ProofLib.Arm64.V4.FrameChunksAbLayout authUpdateHintsLive.frameSize authUpdateHintsLive.chunks)
      authUpdateFnL1Live := by
    refine ProofLib.Arm64.V4.arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
      onExit authUpdateAtom pl ctx spqrAuthUpdate_ccTable spqrAuthUpdate_cc
      authUpdateHintsLive authUpdateFnL1Live envCtx maxCallee (fun d => stackOf d.sym)
      rfl (by intro l hl; simp only [ProofLib.Arm64.V4.Arm64Loc.aapcs64Preserved,
        spqrAuthUpdate_cc, List.mem_cons, List.not_mem_nil, or_false] at hl ⊢; exact hl)
      authUpdateFnL1Live_noTls hcode hVen authUpdateFnL1Live_ok ?_ ?_
      (hSyms := ?_)
    · intro d hd
      simp only [authUpdateHintsLive, spqrAuthUpdate_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [stackOf, authUpdateStackOf, maxCallee] <;> omega
    · intro desc calleeCc sig spec hmem hcc hsig hcall
      have hcc' : (authUpdateExt F m auth ep k).callConvs.lookup desc.ccId = some calleeCc := hcc
      have hFn := hCalls desc.sym desc.ccId calleeCc sig spec hcc'
      simp only [authUpdateHintsLive, spqrAuthUpdate_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨rfl, by
          have h := hFn hsig hcall
          simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
            AtomSep.ObjLink.LinkPlacement.targetBase, show (BitVec.ofInt 64 0 : BitVec 64) = 0#64 from rfl,
            BitVec.add_zero]
          exact h⟩
    · intro sd hsd
      rw [hSym]
      simp only [authUpdateHintsLive, spqrAuthUpdate_hints, List.mem_cons, List.not_mem_nil, or_false] at hsd
      rcases hsd with rfl | rfl
      · simp [authUpdateExt, authUpdateSymAddr, AtomSep.ObjLink.LinkPlacement.resolveTarget,
          AtomSep.ObjLink.LinkPlacement.targetBase, lanon138Atom, BitVec.add_zero]
        rfl
      · simp [authUpdateExt, authUpdateSymAddr, AtomSep.ObjLink.LinkPlacement.resolveTarget,
          AtomSep.ObjLink.LinkPlacement.targetBase, cst32_off0Atom, BitVec.add_zero]
  have hRef : ProofLib.V4.FnRefinesTerm ProofLib.Arm64.V4.arm64V4Arch .erased emp
      (AtomSep.sepPersistent_emp) authUpdateFnL2Live authUpdateFnL1Live :=
    ProofLib.V4.L2.raiseFn_refines_term ProofLib.Arm64.V4.arm64V4Arch .erased emp
      AtomSep.sepPersistent_emp authUpdateFnL1Live {}
      (by simp [ProofLib.V4.L2.RodataCtxOk])
      (by intro _ _ h; simp [ProofLib.V4.L2.rawTableLookup] at h)
  have hL2 := ProofLib.Arm64.V4.Arm64AbiLowerSoundTermNoTpidrWith.of_refines
    (by simp [authUpdateFnL2Live, ProofLib.V4.L2.raiseFn_meta])
    (by rw [← AtomSep.emp_sepConj ctx]; exact AtomSep.sepConj_elim_left _ _) hRef hL1
  have hSn : authUpdateHintsLive.frameSize + maxCallee =
      authUpdateStackOf allocStackNeed allocZeroedStackNeed compressStackNeed freeStackNeed 9 := by
    change 160 + (1232 + allocStackNeed + allocZeroedStackNeed + compressStackNeed + freeStackNeed) =
      1392 + allocStackNeed + allocZeroedStackNeed + compressStackNeed + freeStackNeed
    omega
  change ProofLib.Arm64.V4.Arm64AbiLowerSoundTermNoTpidrWith onExit
    (pl.atomAddr authUpdateAtom.id) ctx envCtx spqrAuthUpdate_cc
    (authUpdateStackOf allocStackNeed allocZeroedStackNeed compressStackNeed freeStackNeed 9) .sysv _ _
  rw [← hSn]
  exact hL2

private theorem rodata_extract {ctx : SepProp} [SepPersistent ctx]
    {atom : AtomSep.ObjLink.ObjDataAtom} {pl : LinkPlacement}
    (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hnorel : atom.relocs = []) (hlen : atom.bytes.length = atom.size) :
    ctx ⊢ ⌜(pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr atom.id) .discarded atom.bytes := by
  have hb : ctx ⊢ ⌜(pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 64⌝ := by
    refine Entails.trans hro (Entails.trans (AtomSep.ObjLink.roDataAtomLoaded_bounds atom pl) ?_)
    refine AtomSep.pure_elim fun ⟨_, h48⟩ => ?_
    exact AtomSep.pure_intro (by omega)
  have hp : ctx ⊢ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes := by
    have h := AtomSep.ObjLink.roDataAtomLoaded_extract_slice (atom := atom) (pl := pl)
      (off := 0) (len := atom.size) (by omega) hnorel hlen
    simp only [BitVec.add_zero, List.drop_zero, ← hlen, List.take_length] at h
    exact Entails.trans hro h
  exact Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx))
    (AtomSep.sepConj_mono hb hp)

private theorem spqrByteVec_unpack_u64 (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (bs : List (BitVec 8)) :
    SpqrByteVecOwn block hdrPtr .full bs ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64 ∧ bufPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
        ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsTo bufPtr .full bs ∗
        (if cap = 0 then emp
         else ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap) := by
  have h := LibsignalBinary.Proofs.Spqr.KdfAuthBase.spqrByteVec_expose_borrow block hdrPtr .full bs
  simp only [↓reduceIte] at h
  refine Entails.trans h (AtomSep.sepExists_mono fun cap => AtomSep.sepExists_mono fun bufPtr => ?_)
  have hsp := (LibsignalBinary.Proofs.Spqr.RawVecBase.ptsToU64_pair_eq (hdrPtr + 8#64) bufPtr
    (BitVec.ofNat 64 bs.length)).symm
  have ha16 : (hdrPtr + 8#64) + 8#64 = hdrPtr + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha16] at hsp
  sep_rw [hsp]; sep_cancel

private theorem spqrExactByteVec_unpack_u64 (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (bs : List (BitVec 8)) :
    SpqrExactByteVecOwn block hdrPtr .full bs ⊢
      ∃ₛ bufPtr : BitVec 64,
        ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 hdrPtr .full (BitVec.ofNat 64 bs.length) ∗
        ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
        ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsTo bufPtr .full bs ∗
        (if bs.length = 0 then emp else block bufPtr bs.length) := by
  unfold SpqrExactByteVecOwn
  simp only [↓reduceIte]
  refine AtomSep.sepExists_mono fun bufPtr => ?_
  by_cases hz : bs.length = 0
  · have hnil : bs = [] := List.eq_nil_of_length_eq_zero hz
    simp only [hnil, ptsTo_nil, AtomSep.emp_sepConj]
    exact Entails.rfl
  · simp only [hz, ↓reduceIte]; sep_cancel

private theorem spqrByteVec_buf_to_uninit (bufPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (hle : bs.length ≤ cap) (hcap : cap ≤ 2 ^ 64 := by omega) :
    (ptsTo bufPtr .full bs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
      |==> ptsToUninit bufPtr cap := by
  refine Entails.trans (AtomSep.sepConj_mono_left _ (ptsTo_uninit_of_full bufPtr bs)) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
  have hm : (ptsToUninit bufPtr bs.length ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) =
      ptsToUninit bufPtr cap := by
    have hc : bs.length + (cap - bs.length) = cap := by omega
    conv => rhs; rw [← hc]
    exact (ptsToUninit_add (addr := bufPtr) (m := bs.length) (n := cap - bs.length) (by omega)).symm
  rw [hm]; exact Entails.rfl

private theorem ptsTo_split_16_16 (p : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 32) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 16) ∗ ptsTo (p + 16#64) .full (bs.drop 16)) := by
  conv => lhs; rw [← List.take_append_drop 16 bs]
  have h16 : (bs.take 16).length = 16 := by simp [hlen]
  have h16' : (bs.drop 16).length = 16 := by simp [hlen]
  rw [ptsTo_append (addr := p) (dq := .full) (bs1 := bs.take 16) (bs2 := bs.drop 16) (by omega), h16]

private theorem ptsTo_split_32_32 (p : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 64) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 32) ∗ ptsTo (p + 32#64) .full (bs.drop 32)) := by
  conv => lhs; rw [← List.take_append_drop 32 bs]
  have h32 : (bs.take 32).length = 32 := by simp [hlen]
  have h32' : (bs.drop 32).length = 32 := by simp [hlen]
  rw [ptsTo_append (addr := p) (dq := .full) (bs1 := bs.take 32) (bs2 := bs.drop 32) (by omega), h32]

private theorem leBytes128_word128_eq {bs : List (BitVec 8)} (h : bs.length = 16) :
    leBytes128 (word128OfBytesLE bs 0) = bs := by
  have h0 := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega)
  simpa [← h] using h0

private theorem ptsTo_encodeLE_w64 (p v : BitVec 64) :
    ptsTo p .full (ProofLib.V4.Val.encodeLE .w64 (.int .w64 v)) = ptsToU64 p .full v := rfl

private theorem encodeLE_decodeLE_w128 {bs : List (BitVec 8)} (h : bs.length = 16) :
    ProofLib.V4.Val.encodeLE .w128 (ProofLib.V4.Val.decodeLE .w128 (List.take 16 (List.drop 0 bs))) = bs := by
  simp only [List.drop_zero, ← h, List.take_length]
  exact leBytes128_word128_eq h

private theorem hkdf_to_slice_len64 (F : ShaState → List (BitVec 8) → ShaState)
    (salt ikm info : List (BitVec 8)) :
    (hkdfToSliceUnchecked F salt ikm info 64).length = 64 := by
  unfold hkdfToSliceUnchecked
  exact CryptoVerification.LibsignalSpqrV1.length_hkdfExpand F _ info 64

private theorem ptsTo_split_64_4x16 (p : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 64) :
    ptsTo p .full bs =
      (ptsTo p .full ((bs.take 32).take 16) ∗
        ptsTo (p + 16#64) .full ((bs.take 32).drop 16) ∗
        ptsTo (p + 32#64) .full ((bs.drop 32).take 16) ∗
        ptsTo (p + 48#64) .full ((bs.drop 32).drop 16)) := by
  have ht : (bs.take 32).length = 32 := by simp [hlen]
  have hd : (bs.drop 32).length = 32 := by simp [hlen]
  rw [ptsTo_split_32_32 p bs hlen, ptsTo_split_16_16 p (bs.take 32) ht,
    ptsTo_split_16_16 (p + 32#64) (bs.drop 32) hd,
    show (p + 32#64) + 16#64 = p + 48#64 by rw [BitVec.add_assoc]; rfl, AtomSep.sepConj_assoc]

private theorem max_malloc_req_lt_pow60 : MAX_MALLOC_REQ < 2 ^ 60 := by decide

private theorem step_noAllocShim {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {F : ShaState → List (BitVec 8) → ShaState} {m : MallocngIface onExit pl}
    {auth : Authenticator} {ep : Epoch} {k : List (BitVec 8)}
    {ab : ProofLib.V4.AllocaId → BitVec 64} {rest : List ProofLib.V4.Op}
    {env : List ProofLib.V4.Val} {cont : List ProofLib.V4.Val → SepProp} {Pre : SepProp}
    (hCont : Pre ⊢ ProofLib.V4.wpOps
      (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased authUpdateMidProg
        (authUpdateExt F m auth ep k) {} (fun o _ => onExit o))
      .erased (authUpdateExt F m auth ep k) {} ab (fun o _ => onExit o) rest env cont) :
    Pre ⊢ ProofLib.V4.wpOps
      (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased authUpdateMidProg
        (authUpdateExt F m auth ep k) {} (fun o _ => onExit o))
      .erased (authUpdateExt F m auth ep k) {} ab (fun o _ => onExit o) (.call 2 2 [] :: rest) env cont := by
  have hShimExt : (authUpdateExt F m auth ep k).calls 2 2 noAllocShimV4Spec := rfl
  unfold noAllocShimV4Spec at hShimExt
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 (xs := []) (hExt := hShimExt)
  · rfl
  · rfl
  · rfl
  · exact Entails.of_eq (AtomSep.emp_sepConj _).symm
  rw [AtomSep.emp_sepConj]; exact hCont

private theorem step_free_bupd {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {F : ShaState → List (BitVec 8) → ShaState} {m : MallocngIface onExit pl}
    {auth : Authenticator} {ep : Epoch} {k : List (BitVec 8)}
    {ab : ProofLib.V4.AllocaId → BitVec 64} {argVars : List ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List ProofLib.V4.Val}
    {cont : List ProofLib.V4.Val → SepProp} {ptr : BitVec 64} {req pa sa : Nat} {Buf Frame : SepProp}
    (hArgs : ProofLib.V4.envGetList env argVars =
      ([ptr, BitVec.ofNat 64 req, 1#64] : List (BitVec 64)).map (ProofLib.V4.Val.int .w64))
    (hne : ptr ≠ 0#64) (hBuf : Buf ⊢ |==> ptsToUninit ptr req)
    (hCont : (m.Heap (pa + freePhysRefund req) sa ∗ Frame) ⊢ ProofLib.V4.wpOps
      (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased authUpdateMidProg
        (authUpdateExt F m auth ep k) {} (fun o _ => onExit o))
      .erased (authUpdateExt F m auth ep k) {} ab (fun o _ => onExit o) rest env cont) :
    (Buf ∗ (m.Block ptr req ∗ m.Heap pa sa) ∗ Frame) ⊢ ProofLib.V4.wpOps
      (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased authUpdateMidProg
        (authUpdateExt F m auth ep k) {} (fun o _ => onExit o))
      .erased (authUpdateExt F m auth ep k) {} ab (fun o _ => onExit o) (.call 7 5 argVars :: rest) env cont := by
  have hExt : (authUpdateExt F m auth ep k).calls 7 5 (freeBlockV4Spec m.Heap m.Block ptr req pa sa) :=
    ⟨ptr, req, pa, sa, rfl⟩
  unfold freeBlockV4Spec at hExt
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (xs := [ptr, BitVec.ofNat 64 req, 1#64]) (hExt := hExt)
  · rfl
  · exact hArgs
  · rfl
  · refine Entails.trans (AtomSep.sepConj_mono_left _ hBuf) (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_))
    refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa sa) ∗ Frame) ?_
    exact AtomSep.sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left ⟨rfl, hne⟩ Entails.rfl)
  exact hCont

private theorem step_alloc32 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {F : ShaState → List (BitVec 8) → ShaState} {m : MallocngIface onExit pl}
    {auth : Authenticator} {ep : Epoch} {k : List (BitVec 8)}
    {ab : ProofLib.V4.AllocaId → BitVec 64} {argVars : List ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List ProofLib.V4.Val}
    {cont : List ProofLib.V4.Val → SepProp} {pa sa : Nat} {Frame : SepProp}
    (hArgs : ProofLib.V4.envGetList env argVars =
      ([32#64, 1#64] : List (BitVec 64)).map (ProofLib.V4.Val.int .w64))
    (hp : mallocPhysCost 32 ≤ pa) (hs : mallocSlotsCost 32 ≤ sa)
    (hCont : ∀ ptr : BitVec 64, ptr ≠ 0#64 → ptr.toNat + 32 ≤ 2 ^ 64 →
      ((ptsToUninit ptr 32 ∗ m.Block ptr 32 ∗ m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)) ∗ Frame) ⊢
      ProofLib.V4.wpOps
        (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased authUpdateMidProg
          (authUpdateExt F m auth ep k) {} (fun o _ => onExit o))
        .erased (authUpdateExt F m auth ep k) {} ab (fun o _ => onExit o) rest (.int .w64 ptr :: env) cont) :
    (m.Heap pa sa ∗ Frame) ⊢ ProofLib.V4.wpOps
      (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased authUpdateMidProg
        (authUpdateExt F m auth ep k) {} (fun o _ => onExit o))
      .erased (authUpdateExt F m auth ep k) {} ab (fun o _ => onExit o) (.call 6 3 argVars :: rest) env cont := by
  have hExt : (authUpdateExt F m auth ep k).calls 6 3 (allocV4Spec m.Heap m.Block pa sa) := ⟨pa, sa, rfl⟩
  unfold allocV4Spec at hExt
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 (xs := [32#64, 1#64]) (hExt := hExt)
  · rfl
  · exact hArgs
  · rfl
  · exact AtomSep.sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left ⟨by decide, by decide, by decide, by decide, hp, hs⟩ Entails.rfl)
  intro ptr; rw [AtomSep.sepConj_assoc]
  exact AtomSep.pure_sepConj_elim_left fun ⟨hne, _, hbnd⟩ => hCont ptr hne hbnd

private abbrev authUpdatePost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl)
    (selfPtr kPtr : BitVec 64) (dqK : Dfrac) (auth : Authenticator) (ep : Epoch)
    (k : List (BitVec 8)) (physAvail slotsAvail physNeed slotsNeed : Nat)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (rets : List ProofLib.V4.Val) : SepProp :=
  |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep
      [{ size := 80, align := 16 }, { size := 8, align := 8 }] ab ∗
    ProofLib.Arm64.V4.Bridges.matchGprList 0 rets fun _ =>
      ∃ₛ physAfter slotsAfter : Nat,
        ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
        AuthenticatorOwn m.Block selfPtr .full (auth.update F ep k) ∗
        ptsTo kPtr dqK k ∗ m.Heap physAfter slotsAfter)

private abbrev authUpdateBlk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl)
    (selfPtr kPtr : BitVec 64) (dqK : Dfrac) (auth : Authenticator) (ep : Epoch)
    (k : List (BitVec 8)) (physAvail slotsAvail physNeed slotsNeed : Nat)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (blk : Nat) (args : List ProofLib.V4.Val) : SepProp :=
  ProofLib.V4.wpBlockTerm
    (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased authUpdateMidProg
      (authUpdateExt F m auth ep k) {} (fun o _ => onExit o))
    .erased (authUpdateExt F m auth ep k) {} authUpdateFnL2Live ab
    (authUpdatePost F m selfPtr kPtr dqK auth ep k physAvail slotsAvail physNeed slotsNeed ab)
    (authUpdatePost F m selfPtr kPtr dqK auth ep k physAvail slotsAvail physNeed slotsNeed ab)
    (fun o _ => onExit o) blk args

private abbrev authUpdateStackFrame (pl : LinkPlacement)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (ikmLen : Nat) (ikmPtr infoPtr : BitVec 64)
    (ep : Epoch) : SepProp :=
  ptsToU64 (ab 0) .full (BitVec.ofNat 64 ikmLen) ∗
  ptsToU64 (ab 0 + 8#64) .full ikmPtr ∗
  ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 ikmLen) ∗
  ptsToU64 (ab 0 + 24#64) .full 53#64 ∗
  ptsToU64 (ab 0 + 32#64) .full infoPtr ∗
  ptsToU64 (ab 0 + 40#64) .full 53#64 ∗
  ptsToU64 (ab 0 + 48#64) .full (pl.atomAddr lanon138Atom.id) ∗
  ptsToU64 (ab 0 + 56#64) .full 45#64 ∗
  ptsToU64 (ab 0 + 64#64) .full (ab 0 + 104#64) ∗
  ptsToU64 (ab 0 + 72#64) .full 8#64 ∗
  ptsTo (ab 0 + 104#64) .full (toBEBytes 8 ep)

private theorem authUpdate_blk11_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl)
    (selfPtr kPtr : BitVec 64) (dqK : Dfrac) (auth : Authenticator) (ep : Epoch)
    (k : List (BitVec 8)) (physAvail slotsAvail physNeed slotsNeed : Nat)
    (ab : ProofLib.V4.AllocaId → BitVec 64)
    (ikmPtr infoPtr newRootPtr newMacPtr : BitVec 64) (paFinal saFinal : Nat)
    (hself48 : selfPtr.toNat + 48 ≤ 2 ^ 64)
    (hrk24 : selfPtr.toNat + 24 ≤ 2 ^ 64) (hmk24 : (selfPtr + 24#64).toNat + 24 ≤ 2 ^ 64)
    (hab0_80 : (ab 0).toNat + 80 ≤ 2 ^ 64) (hab1_8 : (ab 1).toNat + 8 ≤ 2 ^ 64)
    (hab_rel : ab 1 = (ab 0 + 80#64) + 24#64)
    (hnr_ne : newRootPtr ≠ 0#64) (hnr_bnd : newRootPtr.toNat + 32 ≤ 2 ^ 64)
    (hnm_ne : newMacPtr ≠ 0#64) (hnm_bnd : newMacPtr.toNat + 32 ≤ 2 ^ 64)
    (hpaFinal : physAvail - physNeed ≤ paFinal) (hsaFinal : slotsAvail - slotsNeed ≤ saFinal) :
    let kdfOut := hkdfToSliceUnchecked F (List.replicate 32 0#8) (auth.rootKey ++ k)
      (Authenticator.updateLabel ++ toBEBytes 8 ep) 64
    (ptsTo newRootPtr .full (kdfOut.take 32) ∗ m.Block newRootPtr 32 ∗
      ptsTo newMacPtr .full (kdfOut.drop 32) ∗ m.Block newMacPtr 32 ∗
      ptsToU64 selfPtr .full 32#64 ∗ ptsToU64 (selfPtr + 8#64) .full newRootPtr ∗
      ptsToU64 (selfPtr + 16#64) .full 32#64 ∗
      ptsToU64 (selfPtr + 24#64) .full 32#64 ∗ ptsToU64 (selfPtr + 32#64) .full newMacPtr ∗
      ptsToU64 (selfPtr + 40#64) .full 32#64 ∗
      authUpdateStackFrame pl ab (auth.rootKey.length + k.length) ikmPtr infoPtr ep ∗
      ptsTo kPtr dqK k ∗ m.Heap paFinal saFinal) ⊢
    authUpdateBlk F m selfPtr kPtr dqK auth ep k physAvail slotsAvail physNeed slotsNeed ab 11 [] := by
  intro kdfOut
  have hkdf_len : kdfOut.length = 64 := hkdf_to_slice_len64 F _ _ _
  have htake32_len : (kdfOut.take 32).length = 32 := by simp [hkdf_len]
  have hdrop32_len : (kdfOut.drop 32).length = 32 := by simp [hkdf_len]
  have h104 : ab 0 + 104#64 = ab 1 := by rw [hab_rel, BitVec.add_assoc]; rfl
  wp_erased_enter_l2
  prog_steps_block
  have hPackRoot : (ptsToU64 selfPtr .full 32#64 ∗ ptsToU64 (selfPtr + 8#64) .full newRootPtr ∗
      ptsToU64 (selfPtr + 16#64) .full 32#64 ∗
      ptsTo newRootPtr .full (kdfOut.take 32) ∗ m.Block newRootPtr 32) ⊢
      SpqrByteVecOwn m.Block selfPtr .full (kdfOut.take 32) := by
    have hp := LibsignalBinary.Proofs.Spqr.KdfAuthBase.pack_exact_sret_u64 (block := m.Block)
      (sret := selfPtr) (bufPtr := newRootPtr) (bs := kdfOut.take 32)
      hrk24 (by omega) hnr_ne (by omega)
    simp only [htake32_len, show ¬ (32 : Nat) = 0 by decide, ↓reduceIte] at hp
    exact Entails.trans (by sep_perm) (Entails.trans hp spqrExactByteVecOwn_to_vec)
  have hPackMac : (ptsToU64 (selfPtr + 24#64) .full 32#64 ∗ ptsToU64 (selfPtr + 32#64) .full newMacPtr ∗
      ptsToU64 (selfPtr + 40#64) .full 32#64 ∗
      ptsTo newMacPtr .full (kdfOut.drop 32) ∗ m.Block newMacPtr 32) ⊢
      SpqrByteVecOwn m.Block (selfPtr + 24#64) .full (kdfOut.drop 32) := by
    have hp := LibsignalBinary.Proofs.Spqr.KdfAuthBase.pack_exact_sret_u64 (block := m.Block)
      (sret := selfPtr + 24#64) (bufPtr := newMacPtr) (bs := kdfOut.drop 32)
      hmk24 (by omega) hnm_ne (by omega)
    simp only [hdrop32_len, show ¬ (32 : Nat) = 0 by decide, ↓reduceIte,
      BitVec.add_assoc, BitVec.reduceAdd] at hp
    exact Entails.trans (by sep_perm) (Entails.trans hp spqrExactByteVecOwn_to_vec)
  have hPackAuth : (ptsToU64 selfPtr .full 32#64 ∗ ptsToU64 (selfPtr + 8#64) .full newRootPtr ∗
      ptsToU64 (selfPtr + 16#64) .full 32#64 ∗
      ptsTo newRootPtr .full (kdfOut.take 32) ∗ m.Block newRootPtr 32 ∗
      ptsToU64 (selfPtr + 24#64) .full 32#64 ∗ ptsToU64 (selfPtr + 32#64) .full newMacPtr ∗
      ptsToU64 (selfPtr + 40#64) .full 32#64 ∗
      ptsTo newMacPtr .full (kdfOut.drop 32) ∗ m.Block newMacPtr 32) ⊢
      AuthenticatorOwn m.Block selfPtr .full (auth.update F ep k) := by
    unfold AuthenticatorOwn Authenticator.update
    refine AtomSep.pure_sepConj_intro_left hself48 ?_
    exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono hPackRoot hPackMac)
  have hPostOk : (AuthenticatorOwn m.Block selfPtr .full (auth.update F ep k) ∗
      ptsTo kPtr dqK k ∗ m.Heap paFinal saFinal) ⊢
      ProofLib.Arm64.V4.Bridges.matchGprList 0 [] (fun _ =>
        ∃ₛ physAfter slotsAfter : Nat,
          ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
          AuthenticatorOwn m.Block selfPtr .full (auth.update F ep k) ∗
          ptsTo kPtr dqK k ∗ m.Heap physAfter slotsAfter) := by
    simp only [ProofLib.Arm64.V4.Bridges.matchGprList]
    refine Entails.trans ?_ (AtomSep.sepExists_intro _ paFinal)
    refine Entails.trans ?_ (AtomSep.sepExists_intro _ saFinal)
    exact AtomSep.pure_sepConj_intro_left ⟨hpaFinal, hsaFinal⟩ Entails.rfl
  dsimp only [authUpdateStackFrame]
  have hBe64 : toBEBytes 8 ep = leBytes64 (Arm64.rev64 ep) :=
    (LibsignalBinary.Proofs.Spqr.KdfPure.leBytes64_rev64_eq_toBEBytes8 ep).symm
  rw [h104, hBe64]
  change _ ⊢ _
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 selfPtr .full 32#64 ∗ ptsToU64 (selfPtr + 8#64) .full newRootPtr ∗
      ptsToU64 (selfPtr + 16#64) .full 32#64 ∗
      ptsTo newRootPtr .full (kdfOut.take 32) ∗ m.Block newRootPtr 32 ∗
      ptsToU64 (selfPtr + 24#64) .full 32#64 ∗ ptsToU64 (selfPtr + 32#64) .full newMacPtr ∗
      ptsToU64 (selfPtr + 40#64) .full 32#64 ∗
      ptsTo newMacPtr .full (kdfOut.drop 32) ∗ m.Block newMacPtr 32) ∗ _) ?_
  refine Entails.trans (AtomSep.sepConj_mono_left _ hPackAuth) ?_
  rw [show ptsTo (ab 1) .full (leBytes64 (Arm64.rev64 ep)) = ptsToU64 (ab 1) .full (Arm64.rev64 ep) from rfl]
  refine Entails.trans (by sep_perm : _ ⊢
    (AuthenticatorOwn m.Block selfPtr .full (auth.update F ep k) ∗
      ptsTo kPtr dqK k ∗ m.Heap paFinal saFinal) ∗ _) ?_
  refine Entails.trans (AtomSep.sepConj_mono_left _ hPostOk) ?_
  dsimp only [authUpdatePost]
  prog_reclaim

private theorem authUpdate_blk7_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl)
    (selfPtr kPtr : BitVec 64) (dqK : Dfrac) (auth : Authenticator) (ep : Epoch)
    (k : List (BitVec 8)) (physAvail slotsAvail physNeed slotsNeed : Nat)
    (ab : ProofLib.V4.AllocaId → BitVec 64)
    (mkCap : Nat) (mkPtr ikmPtr infoPtr kdfOutPtr newRootPtr newMacPtr : BitVec 64)
    (pa5 sa5 : Nat)
    (hself48 : selfPtr.toNat + 48 ≤ 2 ^ 64)
    (hrk24 : selfPtr.toNat + 24 ≤ 2 ^ 64) (hmk24 : (selfPtr + 24#64).toNat + 24 ≤ 2 ^ 64)
    (hab0_80 : (ab 0).toNat + 80 ≤ 2 ^ 64) (hab1_8 : (ab 1).toNat + 8 ≤ 2 ^ 64)
    (hab_rel : ab 1 = (ab 0 + 80#64) + 24#64)
    (hikm63 : auth.rootKey.length + k.length < 2 ^ 63)
    (hikm_ne : ikmPtr ≠ 0#64) (hinfo_ne : infoPtr ≠ 0#64) (hkdf_ne : kdfOutPtr ≠ 0#64)
    (hnr_ne : newRootPtr ≠ 0#64) (hnr_bnd : newRootPtr.toNat + 32 ≤ 2 ^ 64)
    (hnm_ne : newMacPtr ≠ 0#64) (hnm_bnd : newMacPtr.toNat + 32 ≤ 2 ^ 64)
    (hpa5 : physAvail - physNeed ≤ pa5) (hsa5 : slotsAvail - slotsNeed ≤ sa5) :
    let ikmLen := auth.rootKey.length + k.length
    let kdfOut := hkdfToSliceUnchecked F (List.replicate 32 0#8) (auth.rootKey ++ k)
      (Authenticator.updateLabel ++ toBEBytes 8 ep) 64
    (ptsTo newRootPtr .full (kdfOut.take 32) ∗ m.Block newRootPtr 32 ∗
      ptsTo newMacPtr .full (kdfOut.drop 32) ∗ m.Block newMacPtr 32 ∗
      ptsToU64 selfPtr .full 32#64 ∗ ptsToU64 (selfPtr + 8#64) .full newRootPtr ∗
      ptsToU64 (selfPtr + 16#64) .full 32#64 ∗
      ptsToU64 (selfPtr + 24#64) .full (BitVec.ofNat 64 mkCap) ∗
      ptsToU64 (selfPtr + 32#64) .full mkPtr ∗
      ptsToU64 (selfPtr + 40#64) .full (BitVec.ofNat 64 auth.macKey.length) ∗
      ptsTo kdfOutPtr .full ((kdfOut.take 32).take 16) ∗
      ptsTo (kdfOutPtr + 16#64) .full ((kdfOut.take 32).drop 16) ∗
      ptsTo (kdfOutPtr + 32#64) .full ((kdfOut.drop 32).take 16) ∗
      ptsTo (kdfOutPtr + 48#64) .full ((kdfOut.drop 32).drop 16) ∗
      m.Block kdfOutPtr 64 ∗
      ptsTo ikmPtr .full (auth.rootKey ++ k) ∗
      (if ikmLen = 0 then emp else m.Block ikmPtr ikmLen) ∗
      ptsTo infoPtr .full (Authenticator.updateLabel ++ toBEBytes 8 ep) ∗
      m.Block infoPtr 53 ∗
      authUpdateStackFrame pl ab ikmLen ikmPtr infoPtr ep ∗
      ptsTo kPtr dqK k ∗ m.Heap pa5 sa5) ⊢
    authUpdateBlk F m selfPtr kPtr dqK auth ep k physAvail slotsAvail physNeed slotsNeed ab 7
      [.int .w64 selfPtr, .int .w64 ikmPtr, .int .w64 infoPtr, .int .w64 newMacPtr, .int .w64 kdfOutPtr] := by
  intro ikmLen kdfOut
  have hkdf_len : kdfOut.length = 64 := hkdf_to_slice_len64 F _ _ _
  have htake32_len : (kdfOut.take 32).length = 32 := by simp [hkdf_len]
  have hdrop32_len : (kdfOut.drop 32).length = 32 := by simp [hkdf_len]
  have hinfo_len : (Authenticator.updateLabel ++ toBEBytes 8 ep).length = 53 := by
    rw [List.length_append, show Authenticator.updateLabel.length = 45 by decide,
      show (toBEBytes 8 ep).length = 8 by simp [toBEBytes]]
  -- BLK 7: store `macKey` header (32, newMacPtr, 32), free `kdfOutPtr` (64B)
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToU64 (selfPtr + 24#64) .full (BitVec.ofNat 64 mkCap) ∗
    ptsToU64 (selfPtr + 32#64) .full mkPtr ∗
    ptsToU64 (selfPtr + 40#64) .full (BitVec.ofNat 64 auth.macKey.length) ∗ _) ?_
  wp_erased_enter_l2
  prog_steps_block
  simp only [ptsTo_encodeLE_w64]
  have hKdfBack : (ptsTo kdfOutPtr .full ((kdfOut.take 32).take 16) ∗
      ptsTo (kdfOutPtr + 16#64) .full ((kdfOut.take 32).drop 16) ∗
      ptsTo (kdfOutPtr + 32#64) .full ((kdfOut.drop 32).take 16) ∗
      ptsTo (kdfOutPtr + 48#64) .full ((kdfOut.drop 32).drop 16)) ⊢ |==> ptsToUninit kdfOutPtr 64 := by
    rw [← ptsTo_split_64_4x16 kdfOutPtr kdfOut hkdf_len]
    simpa [hkdf_len] using ptsTo_uninit_of_full kdfOutPtr kdfOut
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo kdfOutPtr .full ((kdfOut.take 32).take 16) ∗
      ptsTo (kdfOutPtr + 16#64) .full ((kdfOut.take 32).drop 16) ∗
      ptsTo (kdfOutPtr + 32#64) .full ((kdfOut.drop 32).take 16) ∗
      ptsTo (kdfOutPtr + 48#64) .full ((kdfOut.drop 32).drop 16)) ∗
    (m.Block kdfOutPtr 64 ∗ m.Heap pa5 sa5) ∗ _) ?_
  refine step_free_bupd rfl hkdf_ne hKdfBack ?_
  let pa6 := pa5 + freePhysRefund 64
  -- BLK 7 tail: load `infoCap = 53#64`, branch (53 ≠ 0) -> BLK 8 -> Call `free(infoPtr)`
  dsimp only [authUpdateStackFrame]
  refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 (ab 0 + 24#64) .full 53#64 ∗ _) ?_
  prog_steps_block
  wp_erased_enter_l2
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo infoPtr .full (Authenticator.updateLabel ++ toBEBytes 8 ep) ∗
    (m.Block infoPtr 53 ∗ m.Heap pa6 sa5) ∗ _) ?_
  refine step_free_bupd rfl hinfo_ne
    (by simpa [hinfo_len] using ptsTo_uninit_of_full infoPtr (Authenticator.updateLabel ++ toBEBytes 8 ep)) ?_
  let pa7 := pa6 + freePhysRefund 53
  prog_steps_block
  -- BLK 9: load `ikmCap`, branch to BLK 11 (if 0) or BLK 10 (if ≠ 0)
  refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 (ab 0) .full (BitVec.ofNat 64 ikmLen) ∗ _) ?_
  by_cases hikm0 : ikmLen = 0
  · -- `ikmLen = 0` -> BLK 11
    have hikm_nil : auth.rootKey ++ k = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_append]; omega)
    simp only [hikm0, hikm_nil, ↓reduceIte, ptsTo_nil]
    prog_branch_true
    have h11 := authUpdate_blk11_wp F m selfPtr kPtr dqK auth ep k
      physAvail slotsAvail physNeed slotsNeed ab ikmPtr infoPtr newRootPtr newMacPtr pa7 sa5
      hself48 hrk24 hmk24 hab0_80 hab1_8 hab_rel hnr_ne hnr_bnd hnm_ne hnm_bnd (by dsimp [pa7, pa6]; omega) hsa5
    dsimp only [authUpdateStackFrame] at h11
    simp only [show auth.rootKey.length + k.length = 0 from hikm0] at h11
    exact Entails.trans (by sep_perm) h11
  · -- `ikmLen ≠ 0` -> BLK 10 frees `ikmPtr` -> BLK 11
    have hikm_bv : BitVec.ofNat 64 ikmLen ≠ 0#64 := by
      intro h; have h2 := congrArg BitVec.toNat h; simp at h2; omega
    simp only [hikm0, ↓reduceIte]
    prog_branch_false
    wp_erased_enter_l2
    prog_steps_block
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo ikmPtr .full (auth.rootKey ++ k) ∗ (m.Block ikmPtr ikmLen ∗ m.Heap pa7 sa5) ∗ _) ?_
    refine step_free_bupd rfl hikm_ne
      (by simpa [List.length_append] using ptsTo_uninit_of_full ikmPtr (auth.rootKey ++ k)) ?_
    simp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList]
    have h11 := authUpdate_blk11_wp F m selfPtr kPtr dqK auth ep k
      physAvail slotsAvail physNeed slotsNeed ab ikmPtr infoPtr newRootPtr newMacPtr
      (pa7 + freePhysRefund ikmLen) sa5
      hself48 hrk24 hmk24 hab0_80 hab1_8 hab_rel hnr_ne hnr_bnd hnm_ne hnm_bnd (by dsimp [pa7, pa6]; omega) hsa5
    dsimp only [authUpdateStackFrame] at h11
    exact Entails.trans (by sep_perm) h11

private theorem authUpdate_blk4_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl)
    (selfPtr kPtr : BitVec 64) (dqK : Dfrac) (auth : Authenticator) (ep : Epoch)
    (k : List (BitVec 8)) (physAvail slotsAvail physNeed slotsNeed : Nat)
    (ab : ProofLib.V4.AllocaId → BitVec 64)
    (rkCap mkCap : Nat) (rkPtr mkPtr ikmPtr infoPtr kdfOutPtr newRootPtr : BitVec 64)
    (pa4 sa4 : Nat)
    (hself48 : selfPtr.toNat + 48 ≤ 2 ^ 64)
    (hrk24 : selfPtr.toNat + 24 ≤ 2 ^ 64) (hmk24 : (selfPtr + 24#64).toNat + 24 ≤ 2 ^ 64)
    (hmk_le : auth.macKey.length ≤ mkCap) (hmk_c63 : mkCap < 2 ^ 63) (hmk_ne : mkPtr ≠ 0#64)
    (hab0_80 : (ab 0).toNat + 80 ≤ 2 ^ 64) (hab1_8 : (ab 1).toNat + 8 ≤ 2 ^ 64)
    (hab_rel : ab 1 = (ab 0 + 80#64) + 24#64)
    (hikm63 : auth.rootKey.length + k.length < 2 ^ 63)
    (hikm_ne : ikmPtr ≠ 0#64) (hinfo_ne : infoPtr ≠ 0#64) (hkdf_ne : kdfOutPtr ≠ 0#64)
    (hnr_ne : newRootPtr ≠ 0#64) (hnr_bnd : newRootPtr.toNat + 32 ≤ 2 ^ 64)
    (hpa4_need : mallocPhysCost 32 ≤ pa4) (hsa4_need : mallocSlotsCost 32 ≤ sa4)
    (hpa4_rem : physAvail - physNeed ≤ pa4 - mallocPhysCost 32)
    (hsa4_rem : slotsAvail - slotsNeed ≤ sa4 - mallocSlotsCost 32) :
    let ikmLen := auth.rootKey.length + k.length
    let kdfOut := hkdfToSliceUnchecked F (List.replicate 32 0#8) (auth.rootKey ++ k)
      (Authenticator.updateLabel ++ toBEBytes 8 ep) 64
    (ptsTo newRootPtr .full (kdfOut.take 32) ∗ m.Block newRootPtr 32 ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 rkCap) ∗
      ptsToU64 (selfPtr + 8#64) .full rkPtr ∗
      ptsToU64 (selfPtr + 16#64) .full (BitVec.ofNat 64 auth.rootKey.length) ∗
      ptsToU64 (selfPtr + 24#64) .full (BitVec.ofNat 64 mkCap) ∗
      ptsToU64 (selfPtr + 32#64) .full mkPtr ∗
      ptsToU64 (selfPtr + 40#64) .full (BitVec.ofNat 64 auth.macKey.length) ∗
      ptsTo mkPtr .full auth.macKey ∗
      (if mkCap = 0 then emp
       else ptsToUninit (mkPtr + BitVec.ofNat 64 auth.macKey.length) (mkCap - auth.macKey.length) ∗
         m.Block mkPtr mkCap) ∗
      ptsTo kdfOutPtr .full ((kdfOut.take 32).take 16) ∗
      ptsTo (kdfOutPtr + 16#64) .full ((kdfOut.take 32).drop 16) ∗
      ptsTo (kdfOutPtr + 32#64) .full ((kdfOut.drop 32).take 16) ∗
      ptsTo (kdfOutPtr + 48#64) .full ((kdfOut.drop 32).drop 16) ∗
      m.Block kdfOutPtr 64 ∗
      ptsTo ikmPtr .full (auth.rootKey ++ k) ∗
      (if ikmLen = 0 then emp else m.Block ikmPtr ikmLen) ∗
      ptsTo infoPtr .full (Authenticator.updateLabel ++ toBEBytes 8 ep) ∗
      m.Block infoPtr 53 ∗
      authUpdateStackFrame pl ab ikmLen ikmPtr infoPtr ep ∗
      ptsTo kPtr dqK k ∗ m.Heap pa4 sa4) ⊢
    authUpdateBlk F m selfPtr kPtr dqK auth ep k physAvail slotsAvail physNeed slotsNeed ab 4
      [.int .w64 selfPtr, .int .w64 ikmPtr, .int .w64 infoPtr, .int .w64 newRootPtr, .int .w64 kdfOutPtr] := by
  intro ikmLen kdfOut
  have hkdf_len : kdfOut.length = 64 := hkdf_to_slice_len64 F _ _ _
  have hdrop32_len : (kdfOut.drop 32).length = 32 := by simp [hkdf_len]
  have hm0_len : ((kdfOut.drop 32).take 16).length = 16 := by simp [hkdf_len]
  have hm1_len : ((kdfOut.drop 32).drop 16).length = 16 := by simp [hkdf_len]
  -- BLK 4: store `rootKey` header (32, newRootPtr, 32), `noAllocShim`, `alloc(32, 1)` -> `newMacPtr`
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToU64 selfPtr .full (BitVec.ofNat 64 rkCap) ∗
    ptsToU64 (selfPtr + 8#64) .full rkPtr ∗
    ptsToU64 (selfPtr + 16#64) .full (BitVec.ofNat 64 auth.rootKey.length) ∗ _) ?_
  wp_erased_enter_l2
  prog_steps_block
  simp only [ptsTo_encodeLE_w64]
  refine step_noAllocShim ?_
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢ m.Heap pa4 sa4 ∗ _) ?_
  refine step_alloc32 rfl hpa4_need hsa4_need fun newMacPtr hnm_ne hnm_bnd => ?_
  let pa4' := pa4 - mallocPhysCost 32
  let sa5 := sa4 - mallocSlotsCost 32
  prog_steps_block
  prog_branch_false
  -- BLK 5: copy 32B `kdfOut.drop 32` -> `newMacPtr`, test `mkCap == 0`
  have hNmSplit : ptsToUninit newMacPtr 32 =
      (ptsToUninit newMacPtr 16 ∗ ptsToUninit (newMacPtr + 16#64) 16) :=
    ptsToUninit_add (addr := newMacPtr) (m := 16) (n := 16) (by decide)
  refine Entails.trans (by sep_rw [hNmSplit]; exact Entails.rfl) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo (kdfOutPtr + 32#64) .full ((kdfOut.drop 32).take 16) ∗
    ptsTo (kdfOutPtr + 48#64) .full ((kdfOut.drop 32).drop 16) ∗
    ptsToU64 (selfPtr + 24#64) .full (BitVec.ofNat 64 mkCap) ∗
    ptsToUninit newMacPtr 16 ∗ ptsToUninit (newMacPtr + 16#64) 16 ∗ _) ?_
  wp_erased_enter_l2
  prog_steps_block
  rw [encodeLE_decodeLE_w128 hm0_len, encodeLE_decodeLE_w128 hm1_len]
  have hNmJoin : (ptsTo newMacPtr .full ((kdfOut.drop 32).take 16) ∗
      ptsTo (newMacPtr + 16#64) .full ((kdfOut.drop 32).drop 16)) =
      ptsTo newMacPtr .full (kdfOut.drop 32) :=
    (ptsTo_split_16_16 newMacPtr (kdfOut.drop 32) hdrop32_len).symm
  by_cases hmk0 : mkCap = 0
  · -- `mkCap = 0` -> BLK 7
    have hmk_nil : auth.macKey = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [hmk0, ↓reduceIte]
    have hmk_emp : ptsTo mkPtr .full auth.macKey = emp := by rw [hmk_nil, ptsTo_nil]
    rw [hmk_emp]
    prog_branch_true
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo newMacPtr .full ((kdfOut.drop 32).take 16) ∗
        ptsTo (newMacPtr + 16#64) .full ((kdfOut.drop 32).drop 16)) ∗ _) ?_
    rw [hNmJoin]
    have h7 := authUpdate_blk7_wp F m selfPtr kPtr dqK auth ep k physAvail slotsAvail physNeed slotsNeed
      ab mkCap mkPtr ikmPtr infoPtr kdfOutPtr newRootPtr newMacPtr pa4' sa5
      hself48 hrk24 hmk24 hab0_80 hab1_8 hab_rel hikm63 hikm_ne hinfo_ne hkdf_ne hnr_ne hnr_bnd
      hnm_ne hnm_bnd hpa4_rem hsa4_rem
    simp only [hmk0] at h7
    exact Entails.trans (by sep_perm) h7
  · -- `mkCap ≠ 0` -> BLK 6 frees `mkPtr` -> BLK 7
    have hmk_bv : BitVec.ofNat 64 mkCap ≠ 0#64 := by
      intro h; have h2 := congrArg BitVec.toNat h; simp at h2; omega
    simp only [hmk0, ↓reduceIte]
    prog_branch_false
    refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 (selfPtr + 32#64) .full mkPtr ∗ _) ?_
    wp_erased_enter_l2
    prog_steps_block
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo mkPtr .full auth.macKey ∗
        ptsToUninit (mkPtr + BitVec.ofNat 64 auth.macKey.length) (mkCap - auth.macKey.length)) ∗
      (m.Block mkPtr mkCap ∗ m.Heap pa4' sa5) ∗ _) ?_
    refine step_free_bupd rfl hmk_ne (spqrByteVec_buf_to_uninit mkPtr auth.macKey mkCap hmk_le) ?_
    simp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo newMacPtr .full ((kdfOut.drop 32).take 16) ∗
        ptsTo (newMacPtr + 16#64) .full ((kdfOut.drop 32).drop 16)) ∗ _) ?_
    rw [hNmJoin]
    exact Entails.trans (by sep_perm) (authUpdate_blk7_wp F m selfPtr kPtr dqK auth ep k
      physAvail slotsAvail physNeed slotsNeed ab mkCap mkPtr ikmPtr infoPtr kdfOutPtr newRootPtr newMacPtr
      (pa4' + freePhysRefund mkCap) sa5
      hself48 hrk24 hmk24 hab0_80 hab1_8 hab_rel hikm63 hikm_ne hinfo_ne hkdf_ne hnr_ne hnr_bnd
      hnm_ne hnm_bnd (by dsimp [pa4']; omega) hsa4_rem)

set_option maxRecDepth 2048 in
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
  have hExtSound := authUpdateExtSound F m auth ep k
    allocStackNeed allocZeroedStackNeed compressStackNeed freeStackNeed
    hcode_cat hven_cat_shim hven_cat_alloc hven_cat_mc0 hven_cat_mc1
    hshim halloc hallocz hfree hmemcpy hslice
  have hLinked := authUpdateLinked F m auth ep k
    allocStackNeed allocZeroedStackNeed compressStackNeed freeStackNeed
    hcode hven_cat1 hven_cat2 hven_shim0 hven_allocz hven_hkdf hven_shim1 hven_alloc1
    hven_free_rk hven_shim2 hven_alloc2 hven_free_mk hven_free_kdf hven_free_info hven_free_ikm
    hExtSound
  refine ProofLib.Arm64.V5.abiCallOk_of_wpProgCall_gpr (sym := 9) (ccId := 0) (nArgs := 4) (nRets := 0)
    (tp := 0#64) hLinked rfl hsn
    (fun xs =>
      ⌜xs = [selfPtr, ep, kPtr, BitVec.ofNat 64 k.length] ∧
        selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
        kPtr.toNat + k.length ≤ 2 ^ 64 ∧
        auth.rootKey.length + k.length ≤ MAX_MALLOC_REQ ∧
        physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
      AuthenticatorOwn m.Block selfPtr .full auth ∗
      ptsTo kPtr dqK k ∗
      m.Heap physAvail slotsAvail)
    (fun _ _ =>
      ∃ₛ physAfter slotsAfter : Nat,
        ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
        AuthenticatorOwn m.Block selfPtr .full (auth.update F ep k) ∗
        ptsTo kPtr dqK k ∗
        m.Heap physAfter slotsAfter)
    (fun rb => by
      simp only [ProofLib.Arm64.V5.aapcs64GprVals, authUpdateSpec]
      refine AtomSep.pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ?_
      exact AtomSep.pure_sepConj_intro_left ⟨by simp [h0, h1, h2, h3], h4, h5, h6, h7, h8, h9⟩ Entails.rfl)
    (fun _ _ => Entails.rfl) ?_
  intro xs _hxsLen
  have hRo138 := rodata_extract hro_138 rfl (by decide)
  have hRo0 := rodata_extract hro_0 rfl (by decide)
  rw [LibsignalBinary.Proofs.Spqr.KdfPure.lanon_138_eq_updateLabel] at hRo138
  rw [LibsignalBinary.Proofs.Spqr.KdfPure.cst32_off0_eq_zeros32] at hRo0
  have hCtxRo : ctx ⊢
      (⌜(pl.atomAddr lanon138Atom.id).toNat + lanon138Atom.size ≤ 2 ^ 64⌝ ∗
        ptsTo (pl.atomAddr lanon138Atom.id) .discarded Authenticator.updateLabel) ∗
      (⌜(pl.atomAddr cst32_off0Atom.id).toNat + cst32_off0Atom.size ≤ 2 ^ 64⌝ ∗
        ptsTo (pl.atomAddr cst32_off0Atom.id) .discarded (List.replicate 32 0#8)) :=
    Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (AtomSep.sepConj_mono hRo138 hRo0)
  refine Entails.trans (AtomSep.sepConj_mono_left _ hCtxRo) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜(pl.atomAddr lanon138Atom.id).toNat + lanon138Atom.size ≤ 2 ^ 64⌝ ∗
    ⌜(pl.atomAddr cst32_off0Atom.id).toNat + cst32_off0Atom.size ≤ 2 ^ 64⌝ ∗
    ⌜xs = [selfPtr, ep, kPtr, BitVec.ofNat 64 k.length] ∧
      selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
      kPtr.toNat + k.length ≤ 2 ^ 64 ∧
      auth.rootKey.length + k.length ≤ MAX_MALLOC_REQ ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsTo (pl.atomAddr lanon138Atom.id) .discarded Authenticator.updateLabel ∗
    ptsTo (pl.atomAddr cst32_off0Atom.id) .discarded (List.replicate 32 0#8) ∗
    AuthenticatorOwn m.Block selfPtr .full auth ∗
    ptsTo kPtr dqK k ∗ m.Heap physAvail slotsAvail) ?_
  refine AtomSep.pure_sepConj_elim_left fun hRo138B =>
    AtomSep.pure_sepConj_elim_left fun hRo0B =>
    AtomSep.pure_sepConj_elim_left fun ⟨hxsEq, _hself_al, hself48, hk_bnd, hikm_max, hp_avail, hs_avail⟩ => ?_
  subst hxsEq
  dsimp only [List.map]
  dsimp only [authUpdatePhysNeed, authUpdateSlotsNeed] at hpn hsln
  -- Unpack `AuthenticatorOwn`
  refine Entails.trans (by
    unfold AuthenticatorOwn
    sep_rw [spqrByteVec_unpack_u64 m.Block selfPtr auth.rootKey]
    sep_rw [spqrByteVec_unpack_u64 m.Block (selfPtr + 24#64) auth.macKey]
    simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
    exact Entails.rfl) ?_
  refine AtomSep.sepExists_elim fun rkCap => AtomSep.sepExists_elim fun rkPtr =>
    AtomSep.sepExists_elim fun mkCap => AtomSep.sepExists_elim fun mkPtr => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜selfPtr.toNat + 24 ≤ 2 ^ 64 ∧ auth.rootKey.length ≤ rkCap ∧ rkCap < 2 ^ 63 ∧
      rkPtr ≠ 0#64 ∧ rkPtr.toNat + rkCap ≤ 2 ^ 64 ∧ rkPtr.toNat + auth.rootKey.length ≤ 2 ^ 64⌝ ∗
    ⌜(selfPtr + 24#64).toNat + 24 ≤ 2 ^ 64 ∧ auth.macKey.length ≤ mkCap ∧ mkCap < 2 ^ 63 ∧
      mkPtr ≠ 0#64 ∧ mkPtr.toNat + mkCap ≤ 2 ^ 64 ∧ mkPtr.toNat + auth.macKey.length ≤ 2 ^ 64⌝ ∗
    ⌜selfPtr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗
    ptsTo (pl.atomAddr lanon138Atom.id) .discarded Authenticator.updateLabel ∗
    ptsTo (pl.atomAddr cst32_off0Atom.id) .discarded (List.replicate 32 0#8) ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 rkCap) ∗
    ptsToU64 (selfPtr + 8#64) .full rkPtr ∗
    ptsToU64 (selfPtr + 16#64) .full (BitVec.ofNat 64 auth.rootKey.length) ∗
    ptsTo rkPtr .full auth.rootKey ∗
    (if rkCap = 0 then emp
     else ptsToUninit (rkPtr + BitVec.ofNat 64 auth.rootKey.length) (rkCap - auth.rootKey.length) ∗ m.Block rkPtr rkCap) ∗
    ptsToU64 (selfPtr + 24#64) .full (BitVec.ofNat 64 mkCap) ∗
    ptsToU64 (selfPtr + 32#64) .full mkPtr ∗
    ptsToU64 (selfPtr + 40#64) .full (BitVec.ofNat 64 auth.macKey.length) ∗
    ptsTo mkPtr .full auth.macKey ∗
    (if mkCap = 0 then emp
     else ptsToUninit (mkPtr + BitVec.ofNat 64 auth.macKey.length) (mkCap - auth.macKey.length) ∗ m.Block mkPtr mkCap) ∗
    ptsTo kPtr dqK k ∗ m.Heap physAvail slotsAvail) ?_
  refine AtomSep.pure_sepConj_elim_left fun ⟨hrk24, hrk_le, hrk_c63, hrk_ne, hrk_cap_bnd, hrk_bnd⟩ =>
    AtomSep.pure_sepConj_elim_left fun ⟨hmk24, hmk_le, hmk_c63, hmk_ne, hmk_cap_bnd, hmk_bnd⟩ =>
    AtomSep.pure_sepConj_elim_left fun _ => ?_
  -- Enter `authUpdateFnL2Live`
  prog_inline
  intro ab hab
  have hab_rel : ab 1 = (ab 0 + 80#64) + 24#64 := authUpdate_ab_rel hab
  have hAllocas : authUpdateFnL2Live.allocas = [{ size := 80, align := 16 }, { size := 8, align := 8 }] := by decide
  change _ ∗ ProofLib.Core.V5.midAllocaRes ProofLib.Arm64.V4.arm64V4Arch.logic authUpdateFnL2Live.allocas ab ⊢ _
  rw [hAllocas, ProofLib.Arm64.V5.midAllocaRes_arm64_eq]
  simp only [ProofLib.Arm64.V4.allocaRes, ProofLib.Arm64.V4.allocaResAux]
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗
    ⌜(ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗
    ptsTo (pl.atomAddr lanon138Atom.id) .discarded Authenticator.updateLabel ∗
    ptsTo (pl.atomAddr cst32_off0Atom.id) .discarded (List.replicate 32 0#8) ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 rkCap) ∗
    ptsToU64 (selfPtr + 8#64) .full rkPtr ∗
    ptsToU64 (selfPtr + 16#64) .full (BitVec.ofNat 64 auth.rootKey.length) ∗
    ptsTo rkPtr .full auth.rootKey ∗
    (if rkCap = 0 then emp
     else ptsToUninit (rkPtr + BitVec.ofNat 64 auth.rootKey.length) (rkCap - auth.rootKey.length) ∗ m.Block rkPtr rkCap) ∗
    ptsToU64 (selfPtr + 24#64) .full (BitVec.ofNat 64 mkCap) ∗
    ptsToU64 (selfPtr + 32#64) .full mkPtr ∗
    ptsToU64 (selfPtr + 40#64) .full (BitVec.ofNat 64 auth.macKey.length) ∗
    ptsTo mkPtr .full auth.macKey ∗
    (if mkCap = 0 then emp
     else ptsToUninit (mkPtr + BitVec.ofNat 64 auth.macKey.length) (mkCap - auth.macKey.length) ∗ m.Block mkPtr mkCap) ∗
    ptsTo kPtr dqK k ∗ m.Heap physAvail slotsAvail ∗
    ptsToUninit (ab 0) 80 ∗ ptsToUninit (ab 1) 8) ?_
  refine AtomSep.pure_sepConj_elim_left fun hab0_80 =>
    AtomSep.pure_sepConj_elim_left fun hab1_8 => ?_
  have hab0_24 : (ab 0 + 24#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hab0_48 : (ab 0 + 48#64).toNat + 32 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (48#64 : BitVec 64).toNat = 48 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  prog_alloca_split (ab 0) into [24, 24, 8, 8, 8, 8]
  rw [hab_rel]
  wp_erased_enter_l2
  prog_steps_block
  -- BLK 0 Call 1: `sliceConcat` (`ikm = auth.rootKey ++ k`)
  let ikmLen := auth.rootKey.length + k.length
  simp only [ptsTo_encodeLE_w64]
  have hCat1Ext : (authUpdateExt F m auth ep k).calls 0 1
      (sliceConcatV4Spec m.Heap m.Block (ab 0) (ab 0 + 48#64) rkPtr kPtr .full .full dqK
        auth.rootKey k physAvail slotsAvail) :=
    ⟨ab 0, ab 0 + 48#64, rkPtr, kPtr, .full, .full, dqK, auth.rootKey, k, physAvail, slotsAvail, rfl⟩
  simp only [sliceConcatV4Spec, BitVec.add_assoc, BitVec.reduceAdd] at hCat1Ext
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToUninit (ab 0) 24 ∗
      ptsToU64 (ab 0 + 48#64) .full rkPtr ∗
      ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 auth.rootKey.length) ∗
      ptsToU64 (ab 0 + 64#64) .full kPtr ∗
      ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 k.length) ∗
      ptsTo rkPtr .full auth.rootKey ∗ ptsTo kPtr dqK k ∗ m.Heap physAvail slotsAvail) ∗ _) ?_
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 (by decide) hCat1Ext rfl rfl
    (AtomSep.sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left
      ⟨rfl, by omega, hab0_48, hrk_bnd, hk_bnd, hikm_max, by omega, by omega⟩ Entails.rfl)) fun _r1 => ?_
  -- Continue BLK 0 up to Call 2 (`sliceConcat` #2: `info = updateLabel ++ toBEBytes 8 ep`)
  prog_steps_block
  let pa1 := physAvail - optAllocPhysCost ikmLen
  let sa1 := slotsAvail - optAllocSlotsCost ikmLen
  let info := Authenticator.updateLabel ++ toBEBytes 8 ep
  have hul_len : Authenticator.updateLabel.length = 45 := by decide
  have hep_len : (toBEBytes 8 ep).length = 8 := by simp [toBEBytes]
  have hinfo_len : info.length = 53 := by dsimp [info]; rw [List.length_append, hul_len, hep_len]
  have hro138_bnd' : (pl.atomAddr lanon138Atom.id).toNat + Authenticator.updateLabel.length ≤ 2 ^ 64 := by
    rw [hul_len]; exact hRo138B
  have hab1_bnd' : (ab 0 + 104#64).toNat + (toBEBytes 8 ep).length ≤ 2 ^ 64 := by
    have h104 : ab 0 + 104#64 = ab 1 := by rw [hab_rel, BitVec.add_assoc]; rfl
    rw [h104, hep_len]; exact hab1_8
  have hSym1 : (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased authUpdateMidProg
      (authUpdateExt F m auth ep k) {} (fun o _ => onExit o)).symAddr (authUpdateExt F m auth ep k) 1 =
      pl.atomAddr lanon138Atom.id := rfl
  have hBswapEp : leBytes64 (ProofLib.V4.bvBswap .w64 ep) = toBEBytes 8 ep :=
    LibsignalBinary.Proofs.Spqr.KdfPure.leBytes64_rev64_eq_toBEBytes8 ep
  simp only [ptsTo_encodeLE_w64, hSym1, hBswapEp, BitVec.add_assoc, BitVec.reduceAdd]
  have hCat2Ext : (authUpdateExt F m auth ep k).calls 0 1
      (sliceConcatV4Spec m.Heap m.Block (ab 0 + 24#64) (ab 0 + 48#64)
        (pl.atomAddr lanon138Atom.id) (ab 0 + 104#64)
        .full .discarded .full Authenticator.updateLabel (toBEBytes 8 ep) pa1 sa1) :=
    ⟨ab 0 + 24#64, ab 0 + 48#64, pl.atomAddr lanon138Atom.id, ab 0 + 104#64,
      .full, .discarded, .full, Authenticator.updateLabel, toBEBytes 8 ep, pa1, sa1, rfl⟩
  simp only [sliceConcatV4Spec, BitVec.add_assoc, BitVec.reduceAdd, hul_len, hep_len] at hCat2Ext
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToUninit (ab 0 + 24#64) 24 ∗
      ptsToU64 (ab 0 + 48#64) .full (pl.atomAddr lanon138Atom.id) ∗
      ptsToU64 (ab 0 + 56#64) .full 45#64 ∗
      ptsToU64 (ab 0 + 64#64) .full (ab 0 + 104#64) ∗
      ptsToU64 (ab 0 + 72#64) .full 8#64 ∗
      ptsTo (pl.atomAddr lanon138Atom.id) .discarded Authenticator.updateLabel ∗
      ptsTo (ab 0 + 104#64) .full (toBEBytes 8 ep) ∗ m.Heap pa1 sa1) ∗ _) ?_
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 (by decide) hCat2Ext rfl rfl
    (AtomSep.sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left
      ⟨rfl, hab0_24, hab0_48, hro138_bnd', hab1_bnd', by decide,
        by change mallocPhysCost 53 ≤ pa1; dsimp [pa1, ikmLen]; omega,
        by change mallocSlotsCost 53 ≤ sa1; dsimp [sa1, ikmLen]; omega⟩ Entails.rfl)) fun _r2 => ?_
  -- Unpack both `SpqrExactByteVecOwn` (`ikm` at `ab 0`, `info` at `ab 0 + 24#64`)
  simp only [show optAllocPhysCost (45 + 8) = mallocPhysCost 53 from rfl,
    show optAllocSlotsCost (45 + 8) = mallocSlotsCost 53 from rfl]
  refine Entails.trans (by sep_perm : _ ⊢
    SpqrExactByteVecOwn m.Block (ab 0) .full (auth.rootKey ++ k) ∗
    SpqrExactByteVecOwn m.Block (ab 0 + 24#64) .full (Authenticator.updateLabel ++ toBEBytes 8 ep) ∗ _) ?_
  refine Entails.trans (AtomSep.sepConj_mono_left _ (spqrExactByteVec_unpack_u64 m.Block (ab 0) (auth.rootKey ++ k))) ?_
  rw [AtomSep.sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun ikmPtr => ?_
  rw [AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨_, hikm63, hikm_ne, hikm_bnd⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    SpqrExactByteVecOwn m.Block (ab 0 + 24#64) .full (Authenticator.updateLabel ++ toBEBytes 8 ep) ∗ _) ?_
  refine Entails.trans (AtomSep.sepConj_mono_left _
    (spqrExactByteVec_unpack_u64 m.Block (ab 0 + 24#64) (Authenticator.updateLabel ++ toBEBytes 8 ep))) ?_
  rw [AtomSep.sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun infoPtr => ?_
  rw [AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨_, _, hinfo_ne, hinfo_bnd⟩ => ?_
  simp only [show (auth.rootKey ++ k).length = ikmLen from List.length_append,
    show (Authenticator.updateLabel ++ toBEBytes 8 ep).length = 53 from hinfo_len,
    show ¬ (53 : Nat) = 0 by decide, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd] at hikm63 hikm_bnd hinfo_bnd ⊢
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToU64 (ab 0 + 8#64) .full ikmPtr ∗ ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 ikmLen) ∗
    ptsToU64 (ab 0 + 32#64) .full infoPtr ∗ ptsToU64 (ab 0 + 40#64) .full 53#64 ∗ _) ?_
  prog_steps_block
  -- BLK 0 Call 3: `rustNoAllocShim`
  refine step_noAllocShim ?_
  prog_steps_block
  -- BLK 0 Call 4: `rustAllocZeroed(64, 1)` -> `kdfOutPtr`
  let pa2 := pa1 - mallocPhysCost 53
  let sa2 := sa1 - mallocSlotsCost 53
  have hAzExt : (authUpdateExt F m auth ep k).calls 3 3 (allocZeroedV4Spec m.Heap m.Block pa2 sa2) :=
    ⟨pa2, sa2, rfl⟩
  unfold allocZeroedV4Spec at hAzExt
  refine Entails.trans (by sep_perm : _ ⊢ m.Heap pa2 sa2 ∗ _) ?_
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 (xs := [64#64, 1#64]) (hExt := hAzExt)
  · rfl
  · rfl
  · rfl
  · exact AtomSep.sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left
      ⟨by decide, by decide, by decide, by decide,
        by change mallocPhysCost 64 ≤ pa2; dsimp [pa2, pa1, ikmLen]; omega,
        by change mallocSlotsCost 64 ≤ sa2; dsimp [sa2, sa1, ikmLen]; omega⟩ Entails.rfl)
  intro kdfOutPtr
  rw [AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨hkdf_ne, _hkdf_al, hkdf_bnd⟩ => ?_
  change kdfOutPtr.toNat + 64 ≤ 2 ^ 64 at hkdf_bnd
  prog_steps_block
  prog_branch_false
  -- BLK 1: `hkdfToSlice` + `noAllocShim` + `alloc(32, 1)` -> `newRootPtr`
  let pa3 := pa2 - mallocPhysCost 64
  let sa3 := sa2 - mallocSlotsCost 64
  change ((ptsTo kdfOutPtr .full (List.replicate 64 0#8) ∗ m.Block kdfOutPtr 64 ∗ m.Heap pa3 sa3) ∗ _) ⊢ _
  wp_erased_enter_l2
  prog_steps_block
  have hSym4 : (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased authUpdateMidProg
      (authUpdateExt F m auth ep k) {} (fun o _ => onExit o)).symAddr (authUpdateExt F m auth ep k) 4 =
      pl.atomAddr cst32_off0Atom.id := rfl
  rw [hSym4]
  have hHkdfExt : (authUpdateExt F m auth ep k).calls 5 4
      (hkdfToSliceV4Spec F (m.Heap pa3 sa3) (pl.atomAddr cst32_off0Atom.id)
        ikmPtr infoPtr kdfOutPtr (auth.rootKey ++ k) (Authenticator.updateLabel ++ toBEBytes 8 ep)) :=
    ⟨pa3, sa3, ikmPtr, infoPtr, kdfOutPtr, rfl⟩
  unfold hkdfToSliceV4Spec at hHkdfExt
  have hKdfUninit : ptsTo kdfOutPtr .full (List.replicate 64 0#8) ⊢ |==> ptsToUninit kdfOutPtr 64 := by
    simpa [List.length_replicate] using ptsTo_uninit_of_full kdfOutPtr (List.replicate 64 0#8)
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo kdfOutPtr .full (List.replicate 64 0#8) ∗
    (m.Heap pa3 sa3 ∗ ptsTo (pl.atomAddr cst32_off0Atom.id) .discarded (List.replicate 32 0#8) ∗
      ptsTo ikmPtr .full (auth.rootKey ++ k) ∗
      ptsTo infoPtr .full (Authenticator.updateLabel ++ toBEBytes 8 ep)) ∗ _) ?_
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1_bupd
    (xs := [pl.atomAddr cst32_off0Atom.id, 32#64, ikmPtr, BitVec.ofNat 64 ikmLen, infoPtr, 53#64, kdfOutPtr, 64#64])
    (hExt := hHkdfExt)
  · rfl
  · rfl
  · rfl
  · refine Entails.trans (AtomSep.sepConj_mono_left _ hKdfUninit) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
    refine AtomSep.bupd_mono ?_
    refine Entails.trans (by sep_perm : _ ⊢
      (m.Heap pa3 sa3 ∗ ptsTo (pl.atomAddr cst32_off0Atom.id) .discarded (List.replicate 32 0#8) ∗
        ptsTo ikmPtr .full (auth.rootKey ++ k) ∗
        ptsTo infoPtr .full (Authenticator.updateLabel ++ toBEBytes 8 ep) ∗
        ptsToUninit kdfOutPtr 64) ∗ _) ?_
    refine AtomSep.sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left ?_ Entails.rfl)
    refine ⟨?_, hRo0B, ?_, ?_, hkdf_bnd, ?_, ?_⟩
    · simp only [show (auth.rootKey ++ k).length = ikmLen from List.length_append,
        show (Authenticator.updateLabel ++ toBEBytes 8 ep).length = 53 from hinfo_len]
    · simpa [List.length_append] using hikm_bnd
    · simpa [show (Authenticator.updateLabel ++ toBEBytes 8 ep).length = 53 from hinfo_len] using hinfo_bnd
    · rw [List.length_append]; exact Nat.lt_of_le_of_lt hikm_max max_malloc_req_lt_pow60
    · rw [show (Authenticator.updateLabel ++ toBEBytes 8 ep).length = 53 from hinfo_len]; decide
  intro _rHkdf
  let kdfOut := hkdfToSliceUnchecked F (List.replicate 32 0#8) (auth.rootKey ++ k)
    (Authenticator.updateLabel ++ toBEBytes 8 ep) 64
  have hkdf_len : kdfOut.length = 64 := hkdf_to_slice_len64 F _ _ _
  have htake32_len : (kdfOut.take 32).length = 32 := by simp [hkdf_len]
  have hr0_len : ((kdfOut.take 32).take 16).length = 16 := by simp [hkdf_len]
  have hr1_len : ((kdfOut.take 32).drop 16).length = 16 := by simp [hkdf_len]
  -- BLK 1 Call 2: `rustNoAllocShim`
  refine step_noAllocShim ?_
  prog_steps_block
  -- BLK 1 Call 3: `rustAlloc(32, 1)` -> `newRootPtr`
  refine Entails.trans (by sep_perm : _ ⊢ m.Heap pa3 sa3 ∗ _) ?_
  refine step_alloc32 rfl
    (by dsimp [pa3, pa2, pa1, ikmLen]; omega) (by dsimp [sa3, sa2, sa1, ikmLen]; omega)
    fun newRootPtr hnr_ne hnr_bnd => ?_
  let pa3' := pa3 - mallocPhysCost 32
  let sa4 := sa3 - mallocSlotsCost 32
  prog_steps_block
  prog_branch_false
  -- BLK 2: copy 32B `kdfOut.take 32` -> `newRootPtr`, test `rkCap == 0`
  have hNrSplit : ptsToUninit newRootPtr 32 =
      (ptsToUninit newRootPtr 16 ∗ ptsToUninit (newRootPtr + 16#64) 16) :=
    ptsToUninit_add (addr := newRootPtr) (m := 16) (n := 16) (by decide)
  change _ ⊢ _
  refine Entails.trans (by sep_rw [ptsTo_split_64_4x16 kdfOutPtr kdfOut hkdf_len]; sep_rw [hNrSplit]; exact Entails.rfl) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo kdfOutPtr .full ((kdfOut.take 32).take 16) ∗
    ptsTo (kdfOutPtr + 16#64) .full ((kdfOut.take 32).drop 16) ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 rkCap) ∗
    ptsToUninit newRootPtr 16 ∗ ptsToUninit (newRootPtr + 16#64) 16 ∗ _) ?_
  wp_erased_enter_l2
  prog_steps_block
  rw [encodeLE_decodeLE_w128 hr0_len, encodeLE_decodeLE_w128 hr1_len]
  have hNrJoin : (ptsTo newRootPtr .full ((kdfOut.take 32).take 16) ∗
      ptsTo (newRootPtr + 16#64) .full ((kdfOut.take 32).drop 16)) =
      ptsTo newRootPtr .full (kdfOut.take 32) :=
    (ptsTo_split_16_16 newRootPtr (kdfOut.take 32) htake32_len).symm
  -- Dispatch `rkCap == 0` branch from BLK 2 -> BLK 4 (or BLK 3 -> BLK 4)
  by_cases hrk0 : rkCap = 0
  · -- `rkCap = 0` -> BLK 4
    have hrk_nil : auth.rootKey = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [hrk0, ↓reduceIte]
    have hrk_emp : ptsTo rkPtr .full auth.rootKey = emp := by rw [hrk_nil, ptsTo_nil]
    rw [hrk_emp]
    prog_branch_true
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo newRootPtr .full ((kdfOut.take 32).take 16) ∗
        ptsTo (newRootPtr + 16#64) .full ((kdfOut.take 32).drop 16)) ∗ _) ?_
    rw [hNrJoin]
    have h4 := authUpdate_blk4_wp F m selfPtr kPtr dqK auth ep k physAvail slotsAvail physNeed slotsNeed
      ab rkCap mkCap rkPtr mkPtr ikmPtr infoPtr kdfOutPtr newRootPtr pa3' sa4
      hself48 hrk24 hmk24 hmk_le hmk_c63 hmk_ne hab0_80 hab1_8 hab_rel
      hikm63 hikm_ne hinfo_ne hkdf_ne hnr_ne hnr_bnd
      (by dsimp [pa3', pa3, pa2, pa1, ikmLen]; omega)
      (by dsimp [sa4, sa3, sa2, sa1, ikmLen]; omega)
      (by dsimp [pa3', pa3, pa2, pa1, ikmLen]; omega)
      (by dsimp [sa4, sa3, sa2, sa1, ikmLen]; omega)
    dsimp only [authUpdateStackFrame] at h4
    simp only [hrk0] at h4
    refine Entails.trans ?_ h4
    sep_cancel
  · -- `rkCap ≠ 0` -> BLK 3 frees `rkPtr` -> BLK 4
    have hrk_bv : BitVec.ofNat 64 rkCap ≠ 0#64 := by
      intro h; have h2 := congrArg BitVec.toNat h; simp at h2; omega
    simp only [hrk0, ↓reduceIte]
    prog_branch_false
    wp_erased_enter_l2
    prog_steps_block
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo rkPtr .full auth.rootKey ∗
        ptsToUninit (rkPtr + BitVec.ofNat 64 auth.rootKey.length) (rkCap - auth.rootKey.length)) ∗
      (m.Block rkPtr rkCap ∗ m.Heap pa3' sa4) ∗ _) ?_
    refine step_free_bupd rfl hrk_ne (spqrByteVec_buf_to_uninit rkPtr auth.rootKey rkCap hrk_le) ?_
    simp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo newRootPtr .full ((kdfOut.take 32).take 16) ∗
        ptsTo (newRootPtr + 16#64) .full ((kdfOut.take 32).drop 16)) ∗ _) ?_
    rw [hNrJoin]
    have h4 := authUpdate_blk4_wp F m selfPtr kPtr dqK auth ep k physAvail slotsAvail physNeed slotsNeed
      ab rkCap mkCap rkPtr mkPtr ikmPtr infoPtr kdfOutPtr newRootPtr (pa3' + freePhysRefund rkCap) sa4
      hself48 hrk24 hmk24 hmk_le hmk_c63 hmk_ne hab0_80 hab1_8 hab_rel
      hikm63 hikm_ne hinfo_ne hkdf_ne hnr_ne hnr_bnd
      (by dsimp [pa3', pa3, pa2, pa1, ikmLen]; omega)
      (by dsimp [sa4, sa3, sa2, sa1, ikmLen]; omega)
      (by dsimp [pa3', pa3, pa2, pa1, ikmLen]; omega)
      (by dsimp [sa4, sa3, sa2, sa1, ikmLen]; omega)
    dsimp only [authUpdateStackFrame] at h4
    refine Entails.trans ?_ h4
    sep_cancel

end LibsignalBinary.Proofs.Spqr.KdfAuthUpdate
