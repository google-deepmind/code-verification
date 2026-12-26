/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KdfConcat -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5KdfSlice1Decomp
import GeneratedLean.VDec.SpqrV5KdfSlice2Decomp

/-!
# SPQR v1.6.0 `util::is_non_zero` & `Authenticator::from_pb` (`KdfSlice`)

ProofLib V5 `AbiCallOk` contracts for:
- `spqr::util::is_non_zero` (`isNonZero`), and
- `spqr::authenticator::Authenticator::from_pb` (`Authenticator.fromPb`)
in `LibsignalBinary`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.KdfSlice

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU64 ptsToUninit ptsTo_nil
  sepExists_intro pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (
  rustAllocSym rustNoAllocShimSym rustNoAllocShimSpec rdlAllocSpec
)
open LibsignalBinary.Proofs.Spqr.Defs (
  extMemcpySym SpqrByteVecOwn AuthenticatorOwn ProtoAuthenticatorOwn
)
open LibsignalBinary.Proofs.Spqr.KdfConcat (
  optAllocPhysCost optAllocSlotsCost SpqrExactByteVecOwn spqrExactByteVecOwn_to_vec
  max_malloc_req_lt_pow63 ofNat64_ne_zero
)
open LibsignalBinary.Generated.Spqr (
  rNvNtCs9vWyNfiRYgx_4spqr4util11is_non_zeroAtom
  rNvMNtNtCs9vWyNfiRYgx_4spqr13authenticator9serializeNtB4_13Authenticator7from_pbAtom
)
open CryptoVerification.LibsignalSpqrV1 (isNonZero Authenticator ProtoAuthenticator)
open ProofLib.V4
open ProofLib.Arm64.V4
open ProofLib.Arm64.V5
open ProofLib.Core.V5
open GeneratedLean.VDec.SpqrV5KdfSlice1Decomp (
  spqrKdfSlice1_cc spqrKdfSlice1_ccTable spqrKdfSlice1_hints spqrKdfSlice1_l1
)
open GeneratedLean.VDec.SpqrV5KdfSlice2Decomp (
  spqrKdfSlice2_ccTable spqrKdfSlice2_l2 spqrKdfSlice2_lowerSound
)

public abbrev isNonZeroAtom := rNvNtCs9vWyNfiRYgx_4spqr4util11is_non_zeroAtom
public abbrev authFromPbAtom :=
  rNvMNtNtCs9vWyNfiRYgx_4spqr13authenticator9serializeNtB4_13Authenticator7from_pbAtom

/-! ## 1. `spqr::util::is_non_zero` (`isNonZeroAtom`, 9 Instructions) -/

/-- `AbiSpec` for `spqr::util::is_non_zero(value: u8) -> u8` (`isNonZero`). -/
@[expose] public def isNonZeroSpec : AbiSpec where
  stackNeed := 16
  pre := fun _ => emp
  post := fun rb rb' =>
    ⌜rb'.x0 = (isNonZero (rb.x0.truncate 8)).zeroExtend 64⌝

private def isNonZeroProg : MidProg :=
  MidProg.add MidProg.empty 0 { fn := spqrKdfSlice2_l2, cc := 0 }

private theorem isNonZero_bv_eq (x0 : BitVec 64) :
    BitVec.zeroExtend 64
      (BitVec.truncate 8 ((0#32 - BitVec.zeroExtend 32 (BitVec.truncate 8 x0)) >>> 31#32)) =
    (isNonZero (x0.truncate 8)).zeroExtend 64 := by
  generalize BitVec.truncate 8 x0 = v; revert v; decide

public theorem is_non_zero_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded isNonZeroAtom pl) :
    AbiCallOk onExit (pl.atomAddr isNonZeroAtom.id) ctx isNonZeroSpec := by
  let ext : Arm64EnvCtx :=
    Arm64EnvCtx.empty (fun _ => pl.atomAddr isNonZeroAtom.id) spqrKdfSlice2_ccTable
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded isNonZeroAtom pl :=
    Entails.trans (by sep_cancel) (AtomSep.ABI.V2.atomVeneersLoaded_of_noRelocs rfl)
  have hLinked : Arm64ProgLinked onExit ctx isNonZeroProg ext (fun _ => 16) .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty (arm64ExtSound_empty _ _ _)) rfl
      fun envCtx _ _ _ _ =>
        arm64NoTpidr_to_with (spqrKdfSlice2_lowerSound onExit pl ctx envCtx hcode hven)
  refine abiCallOk_of_wpProgCall_gpr (sym := 0) (ccId := 0) (tp := 0#64) (nArgs := 1) (nRets := 1)
    hLinked rfl (le_refl 16) (fun _ => emp)
    (fun xs rs => ⌜rs.getD 0 0#64 = (isNonZero ((xs.getD 0 0#64).truncate 8)).zeroExtend 64⌝)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hlen
  rcases List.length_eq_one_iff.mp hlen with ⟨x0, rfl⟩
  prog_inline; intro ab _; dsimp only [List.map]
  wp_erased_enter_l2
  prog_alloca_split (ab 0) into [12, 1, 3]
  prog_steps; prog_reclaim
  dsimp only [Bridges.matchGprList, List.getD, List.getElem?_cons_zero, Option.getD_some]
  exact AtomSep.pure_intro (isNonZero_bv_eq x0)

/-! ## 2. `Authenticator::from_pb` (`authFromPbAtom`) -/

/-- `AbiSpec` for `Authenticator::from_pb(sret @ x0, pb @ x1)` cloning `pb.rootKey` and
`pb.macKey` into a fresh `AuthenticatorOwn` at `sret`. -/
@[expose] public def authFromPbSpec (heap : Nat → Nat → SepProp)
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

/-! ### Dead-block refinement, external specs, and V5 linking -/

-- Block 8 (`0xb0..0xbc`) is the unreachable first-alloc OOM `handle_error` path; mark it dead
-- alongside block 9 (`0xbc`) so only the 6 live call-site veneers are required.
private def authFromPbHints : Arm64AtomHints :=
  { spqrKdfSlice1_hints with
    blocks := spqrKdfSlice1_hints.blocks.mapIdx fun i b =>
      if i == 8 then { b with insnsLen := 0, dead := true } else b }

private def authFromPbL1 : V4Fn :=
  { spqrKdfSlice1_l1 with
    blocks := spqrKdfSlice1_l1.blocks.mapIdx fun i b =>
      if i == 8 then { b with ops := [], term := .unreachable } else b }

private theorem authFromPb_atom_ok :
    checkArm64Atom authFromPbAtom spqrKdfSlice1_ccTable authFromPbHints authFromPbL1 = true := by
  decide +kernel

private theorem authFromPb_no_tls : fnUsesTlsBase authFromPbL1 = false := by decide +kernel

private def authFromPbProg : MidProg :=
  MidProg.add MidProg.empty 4 { fn := authFromPbL1, cc := 0 }

private def authShimPre : List (BitVec 64) → SepProp := fun _ => emp
private def authShimPost : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ => emp

private def authAllocPre (heap : Nat → Nat → SepProp) (pa sa : Nat) : List (BitVec 64) → SepProp
  | [req, align] =>
    ⌜1 ≤ req.toNat ∧ req.toNat ≤ MAX_MALLOC_REQ ∧ align.toNat ≤ 16 ∧ align.toNat ≤ req.toNat ∧
      mallocPhysCost req.toNat ≤ pa ∧ mallocSlotsCost req.toNat ≤ sa⌝ ∗ heap pa sa
  | _ => ⌜False⌝

private def authAllocPost (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pa sa : Nat) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [req, _], [ptr] =>
    ⌜ptr ≠ 0#64 ∧ ptr.toNat + req.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit ptr req.toNat ∗
    block ptr req.toNat ∗ heap (pa - mallocPhysCost req.toNat) (sa - mallocSlotsCost req.toNat)
  | _, _ => ⌜False⌝

private def authMemcpyPre (dq : Dfrac) (src : List (BitVec 8)) : List (BitVec 64) → SepProp
  | [dst, srcPtr, n] =>
    ⌜src.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ srcPtr.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
    ptsToUninit dst n.toNat ∗ ptsTo srcPtr dq src
  | _ => ⌜False⌝

private def authMemcpyPost (dq : Dfrac) (src : List (BitVec 8)) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | [dst, srcPtr, _], [rv] => ⌜rv = dst⌝ ∗ ptsTo dst .full src ∗ ptsTo srcPtr dq src
  | _, _ => ⌜False⌝

private def authSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr rustNoAllocShimSym
  | 1 => pl.symAddr rustAllocSym
  | 2 => pl.symAddr extMemcpySym
  | 3 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
  | _ => pl.atomAddr authFromPbAtom.id

private def authStackOf (allocStackNeed : Nat) : SymId → Nat
  | 0 | 2 | 3 => 0
  | 1 => allocStackNeed
  | _ => 64 + allocStackNeed

private def authFromPbExt (pl : LinkPlacement) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (dqPb : Dfrac) (pb : ProtoAuthenticator)
    (physAvail slotsAvail : Nat) : Arm64EnvCtx :=
  let pa2 := physAvail - mallocPhysCost pb.rootKey.length
  let sa2 := slotsAvail - mallocSlotsCost pb.rootKey.length
  ((((Arm64EnvCtx.empty (authSymAddr pl) spqrKdfSlice1_ccTable
    |>.withCall 0 1 (Bridges.mkV4GprSpec 1 0 0 authShimPre authShimPost))
    |>.withCall 1 2 (Bridges.mkV4GprSpec 2 2 1
      (authAllocPre heap physAvail slotsAvail) (authAllocPost heap block physAvail slotsAvail)))
    |>.withCall 1 2 (Bridges.mkV4GprSpec 2 2 1
      (authAllocPre heap pa2 sa2) (authAllocPost heap block pa2 sa2)))
    |>.withCall 2 3 (Bridges.mkV4GprSpec 3 3 1
      (authMemcpyPre dqPb pb.rootKey) (authMemcpyPost dqPb pb.rootKey)))
    |>.withCall 2 3 (Bridges.mkV4GprSpec 3 3 1
      (authMemcpyPre dqPb pb.macKey) (authMemcpyPost dqPb pb.macKey))

private theorem auth_from_pb_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (dqPb : Dfrac) (pb : ProtoAuthenticator)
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
    Arm64ProgLinked onExit ctx authFromPbProg
      (authFromPbExt pl m.Heap m.Block dqPb pb physAvail slotsAvail)
      (authStackOf allocStackNeed) .sysv := by
  have h0 : Arm64ExtSound onExit ctx (Arm64EnvCtx.empty (authSymAddr pl) spqrKdfSlice1_ccTable)
      (authStackOf allocStackNeed) .sysv := arm64ExtSound_empty _ _ _
  have h1 := arm64ExtSound_withCall_abiCallOk_gpr (sym := 0) (ccId := 1) (nArgs := 0) (nRets := 0)
    (preFn := authShimPre) (postFn := authShimPost) h0 rfl (le_refl 0)
    (fun _ => by dsimp only [authShimPre, rustNoAllocShimSpec]; exact Entails.rfl)
    (fun _ _ => by dsimp only [authShimPost, rustNoAllocShimSpec]; exact Entails.rfl) hshim
  have hAllocStep : ∀ {e : Arm64EnvCtx} (pa sa : Nat),
      e.symAddr = authSymAddr pl → e.callConvs = spqrKdfSlice1_ccTable →
      Arm64ExtSound onExit ctx e (authStackOf allocStackNeed) .sysv →
      Arm64ExtSound onExit ctx (e.withCall 1 2 (Bridges.mkV4GprSpec 2 2 1
        (authAllocPre m.Heap pa sa) (authAllocPost m.Heap m.Block pa sa)))
        (authStackOf allocStackNeed) .sysv := by
    intro e pa sa hsym hcc he
    refine arm64ExtSound_withCall_abiCallOk_gpr (sym := 1) (ccId := 2) (nArgs := 2) (nRets := 1) he
      (by rw [hcc]; rfl) (le_refl _) ?_ ?_ (by rw [hsym]; exact halloc pa sa)
    · intro rb; dsimp only [aapcs64GprVals, authAllocPre, rdlAllocSpec]; exact Entails.rfl
    · intro rb rb'; dsimp only [aapcs64GprVals, authAllocPost, rdlAllocSpec]
      apply AtomSep.pure_sepConj_elim_left; intro ⟨hne, _, _, hbnd⟩
      exact pure_sepConj_intro_left ⟨hne, hbnd⟩ Entails.rfl
  have hMemcpyStep : ∀ {e : Arm64EnvCtx} (src : List (BitVec 8)),
      e.symAddr = authSymAddr pl → e.callConvs = spqrKdfSlice1_ccTable →
      Arm64ExtSound onExit ctx e (authStackOf allocStackNeed) .sysv →
      Arm64ExtSound onExit ctx (e.withCall 2 3 (Bridges.mkV4GprSpec 3 3 1
        (authMemcpyPre dqPb src) (authMemcpyPost dqPb src)))
        (authStackOf allocStackNeed) .sysv := by
    intro e src hsym hcc he
    refine arm64ExtSound_withCall_abiCallOk_gpr (sym := 2) (ccId := 3) (nArgs := 3) (nRets := 1) he
      (by rw [hcc]; rfl) (le_refl 0) ?_ ?_ (by rw [hsym]; exact hmemcpy dqPb src)
    · intro rb; dsimp only [aapcs64GprVals, authMemcpyPre, memcpyUninitSpec]; exact Entails.rfl
    · intro rb rb'
      change (ptsTo rb.x0 .full src ∗ ptsTo rb.x1 dqPb src ∗ ⌜rb'.x0 = rb.x0⌝) ⊢
        (⌜rb'.x0 = rb.x0⌝ ∗ ptsTo rb.x0 .full src ∗ ptsTo rb.x1 dqPb src)
      sep_perm
  have hExt := hMemcpyStep pb.macKey rfl rfl (hMemcpyStep pb.rootKey rfl rfl
    (hAllocStep (physAvail - mallocPhysCost pb.rootKey.length)
      (slotsAvail - mallocSlotsCost pb.rootKey.length) rfl rfl
      (hAllocStep physAvail slotsAvail rfl rfl h1)))
  have hVen : ctx ⊢ AtomLiveVeneersLoaded authFromPbAtom authFromPbHints pl := by
    refine Entails.trans (by sep_cancel) (atomLiveVeneersLoaded_of_relocs fun r hr _ hlive => ?_)
    have hall : authFromPbAtom.relocs.all (fun r =>
        if authFromPbHints.blocks.any (fun b =>
          !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))
        then r.offset == 0x28 || r.offset == 0x34 || r.offset == 0x48 ||
             r.offset == 0x58 || r.offset == 0x64 || r.offset == 0x78
        else true) = true := by decide +kernel
    have h1 := (List.all_eq_true.mp hall) r hr
    rcases hlive with ⟨b, hb, hnd, hlo, hhi⟩
    have hany : authFromPbHints.blocks.any (fun b =>
        !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true :=
      List.any_eq_true.mpr ⟨b, hb, by simp [hnd, hlo, hhi]⟩
    simp only [hany, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at h1
    rcases h1 with (((((h | h) | h) | h) | h) | h) <;> rw [h] <;> assumption
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl ?_
  intro envCtx _ _ _ hCalls
  have hBridge := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
    onExit authFromPbAtom pl ctx spqrKdfSlice1_ccTable spqrKdfSlice1_cc
    authFromPbHints authFromPbL1 envCtx allocStackNeed (fun d => authStackOf allocStackNeed d.sym)
    rfl (fun _ hl => hl) authFromPb_no_tls hcode hVen authFromPb_atom_ok
    (by
      intro d hd
      simp only [authFromPbHints, spqrKdfSlice1_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> simp only [authStackOf] <;> omega)
    (by
      intro desc calleeCc sig spec hmem hccD hsigD hcallD
      have h0 : BitVec.ofInt 64 0 = 0#64 := rfl
      simp only [authFromPbHints, spqrKdfSlice1_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl <;>
        exact ⟨rfl, by
          simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
            AtomSep.ObjLink.LinkPlacement.targetBase, h0, BitVec.add_zero]
          exact hCalls _ _ calleeCc sig spec hccD hsigD hcallD⟩)
  exact arm64NoTpidr_to_with hBridge.forget

/-! ### SL ownership packing helpers -/

private def spqrVecTail (block : BitVec 64 → Nat → SepProp)
    (bufPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (cap : Nat) : SepProp :=
  if cap = 0 then emp
  else if dq = .full then
    ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
  else emp

private def protoAuthFields (block : BitVec 64 → Nat → SepProp)
    (pbPtr buf0 buf1 : BitVec 64) (dq : Dfrac) (pb : ProtoAuthenticator)
    (cap0 cap1 : Nat) : SepProp :=
  ptsToU64 pbPtr dq (BitVec.ofNat 64 cap0) ∗
  ptsToU64 (pbPtr + 8#64) dq buf0 ∗
  ptsToU64 (pbPtr + 16#64) dq (BitVec.ofNat 64 pb.rootKey.length) ∗
  ptsToU64 (pbPtr + 24#64) dq (BitVec.ofNat 64 cap1) ∗
  ptsToU64 (pbPtr + 32#64) dq buf1 ∗
  ptsToU64 (pbPtr + 40#64) dq (BitVec.ofNat 64 pb.macKey.length) ∗
  ptsTo buf0 dq pb.rootKey ∗
  ptsTo buf1 dq pb.macKey ∗
  spqrVecTail block buf0 dq pb.rootKey cap0 ∗
  spqrVecTail block buf1 dq pb.macKey cap1

private theorem spqrByteVec_expose_ptsTo {block : BitVec 64 → Nat → SepProp}
    {hdrPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} :
    SpqrByteVecOwn block hdrPtr dq bs ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗
        ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
        ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
        ptsTo bufPtr dq bs ∗ spqrVecTail block bufPtr dq bs cap := by
  unfold SpqrByteVecOwn spqrVecTail
  apply AtomSep.sepExists_elim; intro cap; apply AtomSep.sepExists_elim; intro bufPtr
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  apply AtomSep.pure_sepConj_elim_left; intro hpure
  refine pure_sepConj_intro_left hpure ?_
  by_cases hcap : cap = 0
  · have hbs0 : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hcap hbs0; simp only [↓reduceIte, ptsTo_nil]; sep_cancel
  · simp only [hcap, ↓reduceIte]; sep_cancel

private theorem spqrByteVec_restore_ptsTo {block : BitVec 64 → Nat → SepProp}
    {hdrPtr bufPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {cap : Nat}
    (hpure : hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr dq bs ∗ spqrVecTail block bufPtr dq bs cap) ⊢
    SpqrByteVecOwn block hdrPtr dq bs := by
  unfold SpqrByteVecOwn spqrVecTail
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left hpure ?_
  by_cases hcap : cap = 0
  · have hbs0 : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hcap hbs0; simp only [↓reduceIte, ptsTo_nil]; sep_cancel
  · simp only [hcap, ↓reduceIte]; sep_cancel

private theorem spqrByteVec_mk_cloned {block : BitVec 64 → Nat → SepProp}
    {hdrPtr bufPtr : BitVec 64} {bs : List (BitVec 8)}
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hlen63 : bs.length < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + bs.length ≤ 2 ^ 64) :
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

private theorem protoAuth_expose_ptsTo {block : BitVec 64 → Nat → SepProp}
    {pbPtr : BitVec 64} {dq : Dfrac} {pb : ProtoAuthenticator} :
    ProtoAuthenticatorOwn block pbPtr dq pb ⊢
      ∃ₛ cap0 : Nat, ∃ₛ buf0 : BitVec 64, ∃ₛ cap1 : Nat, ∃ₛ buf1 : BitVec 64,
        ⌜pbPtr.toNat + 48 ≤ 2 ^ 64 ∧
          (pbPtr.toNat + 24 ≤ 2 ^ 64 ∧ pb.rootKey.length ≤ cap0 ∧ cap0 < 2 ^ 63 ∧
            buf0 ≠ 0#64 ∧ buf0.toNat + cap0 ≤ 2 ^ 64) ∧
          ((pbPtr + 24#64).toNat + 24 ≤ 2 ^ 64 ∧ pb.macKey.length ≤ cap1 ∧ cap1 < 2 ^ 63 ∧
            buf1 ≠ 0#64 ∧ buf1.toNat + cap1 ≤ 2 ^ 64)⌝ ∗
        protoAuthFields block pbPtr buf0 buf1 dq pb cap0 cap1 := by
  unfold ProtoAuthenticatorOwn protoAuthFields
  apply AtomSep.pure_sepConj_elim_left; intro hpb48
  have h0 := spqrByteVec_expose_ptsTo (block := block) (hdrPtr := pbPtr) (dq := dq) (bs := pb.rootKey)
  have h1 := spqrByteVec_expose_ptsTo (block := block) (hdrPtr := pbPtr + 24#64) (dq := dq) (bs := pb.macKey)
  have ha32 : (pbPtr + 24#64) + 8#64 = pbPtr + 32#64 := by rw [BitVec.add_assoc]; rfl
  have ha40 : (pbPtr + 24#64) + 16#64 = pbPtr + 40#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha32, ha40] at h1
  refine Entails.trans (AtomSep.sepConj_mono h0 h1) ?_
  simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
  apply AtomSep.sepExists_elim; intro cap1; apply AtomSep.sepExists_elim; intro buf1
  apply AtomSep.sepExists_elim; intro cap0; apply AtomSep.sepExists_elim; intro buf0
  refine Entails.trans ?_ (sepExists_intro _ cap0); refine Entails.trans ?_ (sepExists_intro _ buf0)
  refine Entails.trans ?_ (sepExists_intro _ cap1); refine Entails.trans ?_ (sepExists_intro _ buf1)
  rw [AtomSep.sepConj_assoc]; apply AtomSep.pure_sepConj_elim_left; intro hp0
  rw [AtomSep.sepConj_left_comm]; apply AtomSep.pure_sepConj_elim_left; intro hp1
  exact pure_sepConj_intro_left ⟨hpb48, hp0, hp1⟩ (by sep_perm)

private theorem protoAuth_pack_ptsTo {block : BitVec 64 → Nat → SepProp}
    {pbPtr buf0 buf1 : BitVec 64} {dq : Dfrac} {pb : ProtoAuthenticator} {cap0 cap1 : Nat}
    (hpb48 : pbPtr.toNat + 48 ≤ 2 ^ 64)
    (hp0 : pbPtr.toNat + 24 ≤ 2 ^ 64 ∧ pb.rootKey.length ≤ cap0 ∧ cap0 < 2 ^ 63 ∧
      buf0 ≠ 0#64 ∧ buf0.toNat + cap0 ≤ 2 ^ 64)
    (hp1 : (pbPtr + 24#64).toNat + 24 ≤ 2 ^ 64 ∧ pb.macKey.length ≤ cap1 ∧ cap1 < 2 ^ 63 ∧
      buf1 ≠ 0#64 ∧ buf1.toNat + cap1 ≤ 2 ^ 64) :
    protoAuthFields block pbPtr buf0 buf1 dq pb cap0 cap1 ⊢
    ProtoAuthenticatorOwn block pbPtr dq pb := by
  unfold ProtoAuthenticatorOwn protoAuthFields
  have hrest0 := spqrByteVec_restore_ptsTo (block := block) (hdrPtr := pbPtr)
    (bufPtr := buf0) (dq := dq) (bs := pb.rootKey) (cap := cap0) hp0
  have hrest1 := spqrByteVec_restore_ptsTo (block := block) (hdrPtr := pbPtr + 24#64)
    (bufPtr := buf1) (dq := dq) (bs := pb.macKey) (cap := cap1) hp1
  have ha32 : (pbPtr + 24#64) + 8#64 = pbPtr + 32#64 := by rw [BitVec.add_assoc]; rfl
  have ha40 : (pbPtr + 24#64) + 16#64 = pbPtr + 40#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha32, ha40] at hrest1
  sep_rw [hrest0]; sep_rw [hrest1]
  exact pure_sepConj_intro_left hpb48 (by sep_cancel)

private theorem auth_from_pb_pack_sret {block : BitVec 64 → Nat → SepProp}
    {sret out0 out1 : BitVec 64} {pb : ProtoAuthenticator}
    (hsret48 : sret.toNat + 48 ≤ 2 ^ 64)
    (hlt0 : pb.rootKey.length < 2 ^ 63) (hlt1 : pb.macKey.length < 2 ^ 63)
    (hne0 : out0 ≠ 0#64) (hbnd0 : out0.toNat + pb.rootKey.length ≤ 2 ^ 64)
    (hne1 : out1 ≠ 0#64) (hbnd1 : out1.toNat + pb.macKey.length ≤ 2 ^ 64) :
    (ptsToU64 sret .full (BitVec.ofNat 64 pb.rootKey.length) ∗
      ptsToU64 (sret + 8#64) .full out0 ∗
      ptsToU64 (sret + 16#64) .full (BitVec.ofNat 64 pb.rootKey.length) ∗
      ptsToU64 (sret + 24#64) .full (BitVec.ofNat 64 pb.macKey.length) ∗
      ptsToU64 (sret + 32#64) .full out1 ∗
      ptsToU64 (sret + 40#64) .full (BitVec.ofNat 64 pb.macKey.length) ∗
      (if pb.rootKey.length = 0 then emp else ptsTo out0 .full pb.rootKey ∗ block out0 pb.rootKey.length) ∗
      (if pb.macKey.length = 0 then emp else ptsTo out1 .full pb.macKey ∗ block out1 pb.macKey.length)) ⊢
    AuthenticatorOwn block sret .full (Authenticator.fromPb pb) := by
  dsimp only [AuthenticatorOwn, Authenticator.fromPb]
  have hs1 : (sret + 24#64).toNat + 24 ≤ 2 ^ 64 := by
    have h24 : (24#64 : BitVec 64).toNat = 24 := rfl
    rw [BitVec.toNat_add, h24, Nat.mod_eq_of_lt (b := 2 ^ 64)] <;> omega
  have hmk0 := spqrByteVec_mk_cloned (block := block) (hdrPtr := sret) (bufPtr := out0)
    (bs := pb.rootKey) (by omega) hlt0 hne0 hbnd0
  have hmk1 := spqrByteVec_mk_cloned (block := block) (hdrPtr := sret + 24#64) (bufPtr := out1)
    (bs := pb.macKey) hs1 hlt1 hne1 hbnd1
  have ha32 : (sret + 24#64) + 8#64 = sret + 32#64 := by rw [BitVec.add_assoc]; rfl
  have ha40 : (sret + 24#64) + 16#64 = sret + 40#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha32, ha40] at hmk1
  sep_rw [hmk0]; sep_rw [hmk1]
  exact pure_sepConj_intro_left hsret48 (by sep_cancel)

/-! ### Main V5 proof of `Authenticator::from_pb` -/

public theorem auth_from_pb_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
  have hLinked := auth_from_pb_linked m dqPb pb physAvail slotsAvail allocStackNeed
    hcode hven_shim1 hven_alloc1 hven_memcpy1 hven_shim2 hven_alloc2 hven_memcpy2
    hshim halloc hmemcpy
  let costP := optAllocPhysCost pb.rootKey.length + optAllocPhysCost pb.macKey.length
  let costS := optAllocSlotsCost pb.rootKey.length + optAllocSlotsCost pb.macKey.length
  refine abiCallOk_of_wpProgCall_gpr (sym := 4) (ccId := 0) (tp := 0#64) (nArgs := 2) (nRets := 1)
    hLinked rfl (le_refl _)
    (fun xs =>
      ⌜xs.getD 0 0#64 = sret ∧ xs.getD 1 0#64 = pbPtr ∧ sret.toNat + 48 ≤ 2 ^ 64 ∧
        pb.rootKey.length ≤ MAX_MALLOC_REQ ∧ pb.macKey.length ≤ MAX_MALLOC_REQ ∧
        costP ≤ physAvail ∧ costS ≤ slotsAvail⌝ ∗
      ptsToUninit sret 48 ∗ ProtoAuthenticatorOwn m.Block pbPtr dqPb pb ∗ m.Heap physAvail slotsAvail)
    (fun _ _ =>
      AuthenticatorOwn m.Block sret .full (Authenticator.fromPb pb) ∗
      ProtoAuthenticatorOwn m.Block pbPtr dqPb pb ∗ m.Heap (physAvail - costP) (slotsAvail - costS))
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hlen
  rcases List.length_eq_two.mp hlen with ⟨a0, a1, rfl⟩
  dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  rw [AtomSep.sepConj_left_comm]
  apply AtomSep.pure_sepConj_elim_left
  intro ⟨rfl, rfl, hsret48, hmax0, hmax1, hphys, hslots⟩
  sep_rw [protoAuth_expose_ptsTo]
  simp only [AtomSep.sepExists_sepConj_left]
  apply AtomSep.sepExists_elim; intro cap0; apply AtomSep.sepExists_elim; intro buf0
  apply AtomSep.sepExists_elim; intro cap1; apply AtomSep.sepExists_elim; intro buf1
  rw [AtomSep.sepConj_assoc]
  apply AtomSep.pure_sepConj_elim_left; intro ⟨hpb48, hp0, hp1⟩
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
  have hPureCall : ∀ {P Q F : SepProp} {φ : Prop}, φ → (P ⊢ Q ∗ F) → P ⊢ (⌜φ⌝ ∗ Q) ∗ F :=
    fun hφ h => Entails.trans h (AtomSep.sepConj_mono_left _ (pure_sepConj_intro_left hφ Entails.rfl))
  let ext := authFromPbExt pl m.Heap m.Block dqPb pb physAvail slotsAvail
  let pa2 := physAvail - mallocPhysCost pb.rootKey.length
  let sa2 := slotsAvail - mallocSlotsCost pb.rootKey.length
  have hExtMemcpyMac : ext.calls 2 3 (Bridges.mkV4GprSpec 3 3 1
      (authMemcpyPre dqPb pb.macKey) (authMemcpyPost dqPb pb.macKey)) :=
    ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _
  have hExtMemcpyRoot : ext.calls 2 3 (Bridges.mkV4GprSpec 3 3 1
      (authMemcpyPre dqPb pb.rootKey) (authMemcpyPost dqPb pb.rootKey)) :=
    ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _)
  have hExtAlloc2 : ext.calls 1 2 (Bridges.mkV4GprSpec 2 2 1
      (authAllocPre m.Heap pa2 sa2) (authAllocPost m.Heap m.Block pa2 sa2)) :=
    ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev
      (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _))
  have hExtAlloc1 : ext.calls 1 2 (Bridges.mkV4GprSpec 2 2 1
      (authAllocPre m.Heap physAvail slotsAvail) (authAllocPost m.Heap m.Block physAvail slotsAvail)) :=
    ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev
      (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _)))
  have hExtShim : ext.calls 0 1 (Bridges.mkV4GprSpec 1 0 0 authShimPre authShimPost) :=
    ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev
      (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev
        (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _))))
  prog_alloca_split a0 into [8, 8, 8, 8, 8, 8]
  prog_inline; intro ab _; dsimp only [List.map]
  let post : List Val → SepProp := fun rets =>
    Bridges.matchGprList 1 rets fun _ =>
      AuthenticatorOwn m.Block a0 .full (Authenticator.fromPb pb) ∗
      ProtoAuthenticatorOwn m.Block a1 dqPb pb ∗
      m.Heap (physAvail - costP) (slotsAvail - costS)
  let wpBlk : BlockId → List Val → SepProp :=
    wpBlockTerm (progArch arm64V4Arch .erased authFromPbProg ext {} (fun o _ => onExit o))
      .erased ext {} authFromPbL1 ab post post (fun o _ => onExit o)
  let pbHdr : SepProp :=
    ptsToU64 a1 dqPb (BitVec.ofNat 64 cap0) ∗ ptsToU64 (a1 + 8#64) dqPb buf0 ∗
    ptsToU64 (a1 + 16#64) dqPb (BitVec.ofNat 64 pb.rootKey.length) ∗
    ptsToU64 (a1 + 24#64) dqPb (BitVec.ofNat 64 cap1) ∗ ptsToU64 (a1 + 32#64) dqPb buf1 ∗
    ptsToU64 (a1 + 40#64) dqPb (BitVec.ofNat 64 pb.macKey.length)
  let pbTails : SepProp :=
    spqrVecTail m.Block buf0 dqPb pb.rootKey cap0 ∗ spqrVecTail m.Block buf1 dqPb pb.macKey cap1
  let pbRes : SepProp := pbHdr ∗ ptsTo buf0 dqPb pb.rootKey ∗ ptsTo buf1 dqPb pb.macKey ∗ pbTails
  let sretUninit : SepProp :=
    ptsToUninit a0 8 ∗ ptsToUninit (a0 + 8#64) 8 ∗ ptsToUninit (a0 + 16#64) 8 ∗
    ptsToUninit (a0 + 24#64) 8 ∗ ptsToUninit (a0 + 32#64) 8 ∗ ptsToUninit (a0 + 40#64) 8
  let rootRes : BitVec 64 → SepProp := fun out0 =>
    if pb.rootKey.length = 0 then emp else ptsTo out0 .full pb.rootKey ∗ m.Block out0 pb.rootKey.length
  let macRes : BitVec 64 → SepProp := fun out1 =>
    if pb.macKey.length = 0 then emp else ptsTo out1 .full pb.macKey ∗ m.Block out1 pb.macKey.length
  -- Shared join block 7: writes all 6 `Authenticator` fields into `sret` and returns.
  have hBlk7 : ∀ (retVal out0 out1 : BitVec 64),
      out0 ≠ 0#64 → out0.toNat + pb.rootKey.length ≤ 2 ^ 64 →
      out1 ≠ 0#64 → out1.toNat + pb.macKey.length ≤ 2 ^ 64 →
      (pbRes ∗ ctx ∗ sretUninit ∗ rootRes out0 ∗ macRes out1 ∗
        m.Heap (physAvail - costP) (slotsAvail - costS)) ⊢
      wpBlk 7 [.int .w64 retVal, .int .w64 (BitVec.ofNat 64 pb.rootKey.length), .int .w64 a0,
        .int .w64 out1, .int .w64 out0, .int .w64 (BitVec.ofNat 64 pb.macKey.length)] := by
    intro retVal out0 out1 hne0 hbnd0 hne1 hbnd1
    dsimp only [wpBlk, sretUninit]; prog_enter; prog_steps_block
    dsimp only [post, Bridges.matchGprList, pbRes, pbHdr, pbTails, rootRes, macRes]
    have hpack0 := auth_from_pb_pack_sret (block := m.Block) (sret := a0)
      (out0 := out0) (out1 := out1) hsret48 hlt0_63 hlt1_63 hne0 hbnd0 hne1 hbnd1
    have hpackPb := protoAuth_pack_ptsTo (block := m.Block) (dq := dqPb) hpb48 hp0 hp1
    unfold protoAuthFields at hpackPb
    change (ptsToU64 (a0 + 40#64) .full (BitVec.ofNat 64 pb.macKey.length) ∗
      ptsToU64 (a0 + 32#64) .full out1 ∗ ptsToU64 (a0 + 24#64) .full (BitVec.ofNat 64 pb.macKey.length) ∗
      ptsToU64 (a0 + 16#64) .full (BitVec.ofNat 64 pb.rootKey.length) ∗
      ptsToU64 (a0 + 8#64) .full out0 ∗ ptsToU64 a0 .full (BitVec.ofNat 64 pb.rootKey.length) ∗ _) ⊢ _
    sep_rw [hpack0]; sep_rw [hpackPb]; sep_cancel
  -- Shared block 6: empty `macKey` (`out1 = 1#64`) -> block 7.
  have hBlk6 : ∀ (retVal out0 : BitVec 64),
      pb.macKey.length = 0 → out0 ≠ 0#64 → out0.toNat + pb.rootKey.length ≤ 2 ^ 64 →
      (pbRes ∗ ctx ∗ sretUninit ∗ rootRes out0 ∗
        m.Heap (physAvail - costP) (slotsAvail - costS)) ⊢
      wpBlk 6 [.int .w64 retVal, .int .w64 (BitVec.ofNat 64 pb.rootKey.length), .int .w64 a0,
        .int .w64 out0, .int .w64 (BitVec.ofNat 64 pb.macKey.length)] := by
    intro retVal out0 hz1 hne0 hbnd0
    dsimp only [wpBlk]; prog_enter; prog_pure_n 1; dsimp only [wpOps, wpTerm]
    have h1_bnd : (1#64 : BitVec 64).toNat + pb.macKey.length ≤ 2 ^ 64 := by rw [hz1]; decide
    refine Entails.trans ?_ (hBlk7 retVal out0 1#64 hne0 hbnd0 (by decide) h1_bnd)
    simp only [macRes, hz1, ↓reduceIte]; sep_cancel
  -- Shared block 3 (+ block 4): non-empty `macKey` alloc + memcpy -> block 7.
  have hBlk3 : ∀ (out0 : BitVec 64) (paRem saRem : Nat),
      pb.macKey.length ≠ 0 → out0 ≠ 0#64 → out0.toNat + pb.rootKey.length ≤ 2 ^ 64 →
      mallocPhysCost pb.macKey.length ≤ paRem → mallocSlotsCost pb.macKey.length ≤ saRem →
      paRem - mallocPhysCost pb.macKey.length = physAvail - costP →
      saRem - mallocSlotsCost pb.macKey.length = slotsAvail - costS →
      ext.calls 1 2 (Bridges.mkV4GprSpec 2 2 1
        (authAllocPre m.Heap paRem saRem) (authAllocPost m.Heap m.Block paRem saRem)) →
      (pbRes ∗ ctx ∗ sretUninit ∗ rootRes out0 ∗ m.Heap paRem saRem) ⊢
      wpBlk 3 [.int .w64 (BitVec.ofNat 64 pb.rootKey.length), .int .w64 a0, .int .w64 a1,
        .int .w64 out0, .int .w64 (BitVec.ofNat 64 pb.macKey.length)] := by
    intro out0 paRem saRem hz1 hne0 hbnd0 hpaRem hsaRem hpaEq hsaEq hExtAlloc
    dsimp only [wpBlk, pbRes, pbHdr]; prog_enter; prog_steps_block
    refine wpProgOps_call_ext_gpr0 (xs := []) rfl hExtShim rfl rfl
      (by dsimp only [authShimPre]; rw [AtomSep.emp_sepConj]; exact Entails.rfl) ?_
    dsimp only [authShimPost]; rw [AtomSep.emp_sepConj]; prog_steps_block
    refine wpProgOps_call_ext_gpr1 (xs := [BitVec.ofNat 64 pb.macKey.length, 1#64])
      (F := pbHdr ∗ ptsTo buf0 dqPb pb.rootKey ∗ ptsTo buf1 dqPb pb.macKey ∗
        pbTails ∗ ctx ∗ sretUninit ∗ rootRes out0) rfl hExtAlloc rfl rfl ?_ ?_
    · dsimp only [authAllocPre, pbHdr]
      exact hPureCall (by rw [htoNat1]; exact ⟨by omega, hmax1, by decide, by change 1 ≤ _; omega, hpaRem, hsaRem⟩)
        (by sep_cancel)
    · intro out1
      dsimp only [authAllocPost]; rw [AtomSep.sepConj_assoc]
      apply AtomSep.pure_sepConj_elim_left; intro ⟨hne1, hbnd1⟩
      prog_steps_block
      simp only [beq_false_of_ne hne1, Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block
      refine wpProgOps_call_ext_gpr1 (xs := [out1, buf1, BitVec.ofNat 64 pb.macKey.length])
        (F := m.Block out1 (BitVec.ofNat 64 pb.macKey.length).toNat ∗
          m.Heap (paRem - mallocPhysCost (BitVec.ofNat 64 pb.macKey.length).toNat)
            (saRem - mallocSlotsCost (BitVec.ofNat 64 pb.macKey.length).toNat) ∗
          pbHdr ∗ ptsTo buf0 dqPb pb.rootKey ∗ pbTails ∗ ctx ∗ sretUninit ∗ rootRes out0)
        rfl hExtMemcpyMac rfl rfl ?_ ?_
      · dsimp only [authMemcpyPre]
        exact hPureCall ⟨htoNat1.symm, hbnd1, by rw [htoNat1]; exact hb1_bnd⟩ (by sep_cancel)
      · intro rv1
        dsimp only [authMemcpyPost]; rw [AtomSep.sepConj_assoc]
        apply AtomSep.pure_sepConj_elim_left; intro _
        dsimp only [wpOps, wpTerm]; rw [htoNat1] at hbnd1 ⊢; rw [hpaEq, hsaEq]
        refine Entails.trans ?_ (hBlk7 rv1 out0 out1 hne0 hbnd0 hne1 hbnd1)
        dsimp only [pbRes, macRes]; simp only [hz1, ↓reduceIte]; sep_cancel
  -- Entry block 0: branch on `pb.rootKey.length = 0`.
  dsimp only [protoAuthFields]; prog_enter; prog_steps_block
  by_cases hz0 : pb.rootKey.length = 0
  · have hbv0 : BitVec.ofNat 64 pb.rootKey.length = 0#64 := by rw [hz0]
    simp only [hbv0, beq_self_eq_true, ↓reduceIte]; prog_enter; prog_steps_block
    have h1_bnd0 : (1#64 : BitVec 64).toNat + pb.rootKey.length ≤ 2 ^ 64 := by rw [hz0]; decide
    by_cases hz1 : pb.macKey.length = 0
    · have hbv1 : BitVec.ofNat 64 pb.macKey.length = 0#64 := by rw [hz1]
      simp only [hbv1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hcp : costP = 0 := by simp [costP, optAllocPhysCost, hz0, hz1]
      have hcs : costS = 0 := by simp [costS, optAllocSlotsCost, hz0, hz1]
      have h6 := hBlk6 a0 1#64 hz1 (by decide) h1_bnd0
      rw [hbv0, hbv1] at h6
      refine Entails.trans ?_ h6
      dsimp only [pbRes, pbHdr, pbTails, sretUninit, rootRes]
      simp only [hbv1, hz0, hcp, hcs, Nat.sub_zero, ↓reduceIte]; sep_cancel
    · have hbne1 : (BitVec.ofNat 64 pb.macKey.length != 0#64) = true :=
        bne_iff_ne.mpr (ofNat64_ne_zero hz1 hlt1_64)
      simp only [hbne1, ↓reduceIte]
      have hcp : costP = mallocPhysCost pb.macKey.length := by simp [costP, optAllocPhysCost, hz0, hz1]
      have hcs : costS = mallocSlotsCost pb.macKey.length := by simp [costS, optAllocSlotsCost, hz0, hz1]
      have h3 := hBlk3 1#64 physAvail slotsAvail hz1 (by decide) h1_bnd0
        (by omega) (by omega) (by rw [hcp]) (by rw [hcs]) hExtAlloc1
      rw [hbv0] at h3
      refine Entails.trans ?_ h3
      dsimp only [pbRes, pbHdr, pbTails, sretUninit, rootRes]
      simp only [hz0, ↓reduceIte]; sep_cancel
  · simp only [beq_false_of_ne (ofNat64_ne_zero hz0 hlt0_64), Bool.false_eq_true, ↓reduceIte]
    have hcp0 : optAllocPhysCost pb.rootKey.length = mallocPhysCost pb.rootKey.length := by
      simp [optAllocPhysCost, hz0]
    have hcs0 : optAllocSlotsCost pb.rootKey.length = mallocSlotsCost pb.rootKey.length := by
      simp [optAllocSlotsCost, hz0]
    prog_enter; prog_steps_block
    refine wpProgOps_call_ext_gpr0 (xs := []) rfl hExtShim rfl rfl
      (by dsimp only [authShimPre]; rw [AtomSep.emp_sepConj]; exact Entails.rfl) ?_
    dsimp only [authShimPost]; rw [AtomSep.emp_sepConj]; prog_steps_block
    refine wpProgOps_call_ext_gpr1 (xs := [BitVec.ofNat 64 pb.rootKey.length, 1#64])
      (F := pbHdr ∗ ptsTo buf0 dqPb pb.rootKey ∗ ptsTo buf1 dqPb pb.macKey ∗
        pbTails ∗ ctx ∗ sretUninit) rfl hExtAlloc1 rfl rfl ?_ ?_
    · dsimp only [authAllocPre, pbHdr, pbTails, sretUninit]
      exact hPureCall (by rw [htoNat0]; exact ⟨by omega, hmax0, by decide, by change 1 ≤ _; omega, by omega, by omega⟩)
        (by sep_cancel)
    · intro out0
      dsimp only [authAllocPost]; rw [AtomSep.sepConj_assoc]
      apply AtomSep.pure_sepConj_elim_left; intro ⟨hne0, hbnd0⟩
      prog_steps_block
      simp only [beq_false_of_ne hne0, Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block
      refine wpProgOps_call_ext_gpr1 (xs := [out0, buf0, BitVec.ofNat 64 pb.rootKey.length])
        (F := m.Block out0 (BitVec.ofNat 64 pb.rootKey.length).toNat ∗
          m.Heap (physAvail - mallocPhysCost (BitVec.ofNat 64 pb.rootKey.length).toNat)
            (slotsAvail - mallocSlotsCost (BitVec.ofNat 64 pb.rootKey.length).toNat) ∗
          pbHdr ∗ ptsTo buf1 dqPb pb.macKey ∗ pbTails ∗ ctx ∗ sretUninit)
        rfl hExtMemcpyRoot rfl rfl ?_ ?_
      · dsimp only [authMemcpyPre]
        exact hPureCall ⟨htoNat0.symm, hbnd0, by rw [htoNat0]; exact hb0_bnd⟩ (by sep_cancel)
      · intro rv0
        dsimp only [authMemcpyPost]; rw [AtomSep.sepConj_assoc]
        apply AtomSep.pure_sepConj_elim_left; intro _
        dsimp only [pbHdr]; prog_steps_block
        rw [htoNat0] at hbnd0 ⊢
        by_cases hz1 : pb.macKey.length = 0
        · have hbv1 : BitVec.ofNat 64 pb.macKey.length = 0#64 := by rw [hz1]
          simp only [hbv1, beq_self_eq_true, ↓reduceIte]
          have hcp : costP = mallocPhysCost pb.rootKey.length := by simp [costP, optAllocPhysCost, hz0, hz1]
          have hcs : costS = mallocSlotsCost pb.rootKey.length := by simp [costS, optAllocSlotsCost, hz0, hz1]
          have h6 := hBlk6 rv0 out0 hz1 hne0 hbnd0
          rw [hbv1] at h6
          refine Entails.trans ?_ h6
          dsimp only [pbRes, pbHdr, rootRes]
          simp only [hbv1, hz0, hcp, hcs, ↓reduceIte]; sep_cancel
        · simp only [beq_false_of_ne (ofNat64_ne_zero hz1 hlt1_64), Bool.false_eq_true, ↓reduceIte]
          have hcp1 : optAllocPhysCost pb.macKey.length = mallocPhysCost pb.macKey.length := by
            simp [optAllocPhysCost, hz1]
          have hcs1 : optAllocSlotsCost pb.macKey.length = mallocSlotsCost pb.macKey.length := by
            simp [optAllocSlotsCost, hz1]
          refine Entails.trans ?_ (hBlk3 out0 pa2 sa2 hz1 hne0 hbnd0
            (by dsimp only [pa2]; omega) (by dsimp only [sa2]; omega)
            (by dsimp only [pa2, costP]; rw [hcp0, hcp1, Nat.sub_sub])
            (by dsimp only [sa2, costS]; rw [hcs0, hcs1, Nat.sub_sub]) hExtAlloc2)
          dsimp only [pbRes, pbHdr, rootRes, pa2, sa2]
          simp only [hz0, ↓reduceIte]; sep_cancel

end LibsignalBinary.Proofs.Spqr.KdfSlice
