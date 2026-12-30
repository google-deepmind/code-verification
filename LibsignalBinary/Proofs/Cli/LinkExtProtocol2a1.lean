/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
public import GeneratedLean.RuntimeAtoms -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd.Generated.Alloc.DoReserveAllocV4
import VerifiedLibraries.RustStd.Proofs.Alloc.DoReserveAllocV4
import LibsignalBinary.Proofs.Common.RflKernel

/-!
# `StringBufAt`, `Cli` `finish_grow`, & Specialized `do_reserve_and_handle` (`Cli.LinkExtProtocol2a1`)

Verifies `StringBufAt` ownership bridges, `Cli`'s two `RawVecInner::finish_grow` atoms, and the
three specialized 3-argument `RawVecInner::do_reserve_and_handle` atoms (`Runtime`, `Ratchet`,
`Handshake`) on ProofLib V5 for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtProtocol2a1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac MachineRegs AbiSpec AbiCallOk Reaches Entails
  StackBelow ptsTo ptsToUninit ptsToU64 emp sepConj_emp
  ptsTo_nil ptsTo_append pure_sepConj_elim_left pure_sepConj_intro_left sepExists_intro
  sepExists_elim sepConj_assoc
)
open AtomSep.ObjLink (CodeAtom AtomId LinkPlacement CodeAtomLoaded pullPlacement0)
open AtomSep.ABI.V2 (AtomVeneersLoaded CallSig atomVeneersLoaded_of_noVeneers)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSym rustAllocSym rustReallocSym
  rustNoAllocShimSpec rdlAllocSpec rdlReallocGrowSpec
  rustAllocPoolSpec rustReallocPoolSpec
  allocFinishGrowFreshPoolSpec allocFinishGrowReallocPoolSpec
  alloc_finish_grow_fresh_pool_atom_ok alloc_finish_grow_realloc_pool_atom_ok
  rustStdCallConvTable cc3_0 ccId_gpr
)
open VerifiedLibraries.RustStd.Pure (
  rawVecGrowCap rawVecGrowCap_ge_eight rawVecGrowCap_ge_double rawVecGrowCap_ge_req
)
open VerifiedLibraries.RustStd.AllocV4 (
  finishGrowB7Atom doReserveBaAtom doReserveBa_hints doReserveBa_l1 doReserveBa_l2
  doReserveBa_cert1 doReserveBa_cert2
)
open LibsignalBinary.Proofs.Runtime.Defs (finishGrowU8FreshSpec finishGrowU8ReallocSpec)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  ratchetFinishGrowAtom ratchetDoReserveAtom ratchetStringWriteStrAtom
)
open scoped LibsignalBinary.Proofs.Common.RflKernel
open ProofLib.V4 (SymId V4CallSpec)
open ProofLib.Arm64.V4 (
  Arm64EnvCtx Arm64Loc aapcs64CallConv arm64V4Arch
  FrameChunksAbLayout arm64AtomBridge_abiLowerSoundTermNoTpidrWith_noTls
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec matchGprList)
open ProofLib.Core.V5 (MidProg)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked aapcs64GprVals
  abiCallOk_of_wpProgCall_gpr
  arm64ExtSound_empty arm64ProgLinked_add arm64ProgLinked_empty
  fnSpecAt_of_abiCallOk_gpr wpProgOps_call_ext_gpr1
)

abbrev handshakeFinishGrowAtom : CodeAtom :=
  LibsignalBinary.Generated.Cli.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev handshakeDoReserveAtom : CodeAtom :=
  LibsignalBinary.Generated.Cli.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev handshakeStringWriteStrAtom : CodeAtom :=
  LibsignalBinary.Generated.Cli.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom

abbrev runtimeStringWriteStrAtom : CodeAtom :=
  LibsignalBinary.Generated.Runtime.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom

abbrev runtimeDoReserveAtom : CodeAtom :=
  LibsignalBinary.Generated.Runtime.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom

abbrev runtimeFinishGrowAtom : CodeAtom :=
  LibsignalBinary.Generated.Runtime.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom

/-! ## 1. Concrete `String` Buffer Invariant & Growth Cost Functions -/

/-- Concrete `String` / `Vec<u8>` ownership at `hdrPtr` with known capacity `cap` and `bufPtr`. -/
@[expose] def StringBufAt (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (cap : Nat) (bufPtr : BitVec 64) (curBs : List (BitVec 8)) : SepProp :=
  ⌜hdrPtr.toNat % 8 = 0 ∧ hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧
    curBs.length ≤ cap ∧ cap ≤ MAX_MALLOC_REQ ∧
    bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
  ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
  ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
  ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 curBs.length) ∗
  (if cap = 0 then emp
   else ptsTo bufPtr .full curBs ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 curBs.length) (cap - curBs.length) ∗
     block bufPtr cap)

theorem stringBufAt_empty_intro (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64)
    (halign : hdrPtr.toNat % 8 = 0) (hbnd : hdrPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full 0#64 ∗ ptsToU64 (hdrPtr + 8#64) .full 1#64 ∗
      ptsToU64 (hdrPtr + 16#64) .full 0#64) ⊢
    StringBufAt block hdrPtr 0 1#64 [] := by
  unfold StringBufAt
  simp only [List.length_nil, ↓reduceIte, sepConj_emp]
  refine pure_sepConj_intro_left ⟨halign, hbnd, Nat.zero_le _, by decide, by decide, by decide⟩ ?_
  sep_perm

theorem stringBufAt_alloc_intro (block : BitVec 64 → Nat → SepProp) (hdrPtr bufPtr : BitVec 64)
    (cap : Nat) (halign : hdrPtr.toNat % 8 = 0) (hbnd : hdrPtr.toNat + 24 ≤ 2 ^ 64)
    (hpos : 1 ≤ cap) (hmax : cap ≤ MAX_MALLOC_REQ)
    (hbuf_nz : bufPtr ≠ 0#64) (hbuf_bnd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full 0#64 ∗ ptsToUninit bufPtr cap ∗ block bufPtr cap) ⊢
    StringBufAt block hdrPtr cap bufPtr [] := by
  unfold StringBufAt
  have hne : cap ≠ 0 := by omega
  simp only [List.length_nil, hne, ↓reduceIte, Nat.sub_zero, BitVec.add_zero, ptsTo_nil]
  refine pure_sepConj_intro_left ⟨halign, hbnd, Nat.zero_le _, hmax, hbuf_nz, hbuf_bnd⟩ ?_
  sep_perm

theorem stringBufAt_to_rustVecU8Own (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (cap : Nat) (curBs : List (BitVec 8)) :
    StringBufAt block hdrPtr cap bufPtr curBs ⊢ RustVecU8Own block hdrPtr .full curBs := by
  unfold StringBufAt RustVecU8Own
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_elim_left fun ⟨_, hbnd, hlen, hmax, hnz, hbuf_bnd⟩ => ?_
  have hlt63 : cap < 2 ^ 63 := by dsimp [MAX_MALLOC_REQ] at hmax; omega
  simp only [↓reduceIte]
  exact pure_sepConj_intro_left ⟨hbnd, hlen, hlt63, hnz, hbuf_bnd⟩ Entails.rfl

@[expose] def stringWriteNewCap (oldCap curLen addLen : Nat) : Nat :=
  if addLen ≤ oldCap - curLen then oldCap
  else rawVecGrowCap oldCap (curLen + addLen)

@[expose] def stringWritePhysNeed (oldCap curLen addLen : Nat) : Nat :=
  if addLen ≤ oldCap - curLen then 0
  else if oldCap = 0 then mallocPhysCost (rawVecGrowCap 0 (curLen + addLen))
  else reallocPhysCost (rawVecGrowCap oldCap (curLen + addLen))

@[expose] def stringWriteSlotsNeed (oldCap curLen addLen : Nat) : Nat :=
  if addLen ≤ oldCap - curLen then 0
  else if oldCap = 0 then mallocSlotsCost (rawVecGrowCap 0 (curLen + addLen))
  else reallocSlotsCost (rawVecGrowCap oldCap (curLen + addLen))

/-- Specialized 3-argument `RawVecInner::do_reserve_and_handle(selfPtr, len, additional)` (`oldCap = 0`). -/
@[expose] def specDoReserveFreshU8Spec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64)
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 96 + allocStackNeed
  pre := fun rb =>
    let newCap := rawVecGrowCap 0 (rb.x1.toNat + rb.x2.toNat)
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      newCap ≤ MAX_MALLOC_REQ ∧
      mallocPhysCost newCap ≤ physAvail ∧ mallocSlotsCost newCap ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    heap physAvail slotsAvail
  post := fun rb _ =>
    let newCap := rawVecGrowCap 0 (rb.x1.toNat + rb.x2.toNat)
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr newCap ∗ block newPtr newCap ∗
      heap (physAvail - mallocPhysCost newCap) (slotsAvail - mallocSlotsCost newCap)

#derive_abi_frames specDoReserveFreshU8Spec

/-- Specialized 3-argument `RawVecInner::do_reserve_and_handle(selfPtr, len, additional)` (`1 ≤ oldCap`). -/
@[expose] def specDoReserveGrowU8Spec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 96 + reallocStackNeed
  pre := fun rb =>
    let newCap := rawVecGrowCap oldCap (rb.x1.toNat + rb.x2.toNat)
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ oldCap ∧
      newCap ≤ MAX_MALLOC_REQ ∧
      reallocPhysCost newCap ≤ physAvail ∧ reallocSlotsCost newCap ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldCap - bs.length) ∗
    block oldPtr oldCap ∗ heap physAvail slotsAvail
  post := fun rb _ =>
    let newCap := rawVecGrowCap oldCap (rb.x1.toNat + rb.x2.toNat)
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
      block newPtr newCap ∗
      heap (physAvail - reallocPhysCost newCap + freePhysRefund oldCap)
        (slotsAvail - reallocSlotsCost newCap)

#derive_abi_frames specDoReserveGrowU8Spec

/-! ## 2. Arithmetic, Spatial Framing, & Shared ProofLib V5 Helpers -/

theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (P' := ⌜P⌝ ∗ (A ∗ B ∗ C ∗ rest)) (by sep_perm) (Reaches.pure_left hk)

theorem reaches_contradict_false {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp} (hf : R ⊢ ⌜False⌝) :
    Reaches onExit pc R post := by
  refine Reaches.mono_pre (P' := ⌜False⌝ ∗ emp) ?_ (Reaches.pure_left False.elim)
  rw [AtomSep.sepConj_emp]; exact hf

theorem ptsToU64_pair_eq (addr a b : BitVec 64) :
    (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b) =
      ptsTo addr .full (leBytes64 a ++ leBytes64 b) := by
  have hlen1 : (leBytes64 a).length = 8 := by simp [leBytes64]
  have hlen2 : (leBytes64 b).length = 8 := by simp [leBytes64]
  have happ := ptsTo_append (addr := addr) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b)
    (by rw [hlen1, hlen2]; decide)
  rw [hlen1] at happ; exact happ.symm

private theorem max_malloc_req_le_pow62 : MAX_MALLOC_REQ ≤ 2 ^ 62 := by
  dsimp [MAX_MALLOC_REQ]; decide

private abbrev regsOfGpr : List (BitVec 64) → MachineRegs
  | [] => default
  | [x0] => { (default : MachineRegs) with x0 }
  | [x0, x1] => { (default : MachineRegs) with x0, x1 }
  | [x0, x1, x2] => { (default : MachineRegs) with x0, x1, x2 }
  | [x0, x1, x2, x3] => { (default : MachineRegs) with x0, x1, x2, x3 }
  | _ => default

private abbrev gprPre (spec : AbiSpec) (xs : List (BitVec 64)) : SepProp :=
  spec.pre (regsOfGpr xs)

private abbrev gprPost (spec : AbiSpec) (xs rs : List (BitVec 64)) : SepProp :=
  spec.post (regsOfGpr xs) (regsOfGpr rs)

private theorem entails_pure_left_pair {φ : Prop} {A B Q : SepProp}
    (h : φ → (A ∗ B) ⊢ Q) :
    ((⌜φ⌝ ∗ A) ∗ B) ⊢ Q := by
  refine Entails.trans (by sep_cancel : ((⌜φ⌝ ∗ A) ∗ B) ⊢ ⌜φ⌝ ∗ (A ∗ B)) ?_
  exact pure_sepConj_elim_left h

/-! ## 3. `Cli` `finish_grow` Proofs (`Ratchet` & `Handshake`) via `VerifiedLibraries.RustStd` + `retag0` -/

private def fgTwinIdMap (dstId : AtomId) (id : AtomId) : AtomId :=
  if id == finishGrowB7Atom.id then dstId else id

private abbrev fgTwinPl (dstId : AtomId) (pl : LinkPlacement) : LinkPlacement :=
  pullPlacement0 pl (fgTwinIdMap dstId) id

private theorem fgTwinPl_addr (dstId : AtomId) (pl : LinkPlacement) :
    (fgTwinPl dstId pl).atomAddr finishGrowB7Atom.id = pl.atomAddr dstId := by
  simp [fgTwinPl, pullPlacement0, fgTwinIdMap]

private theorem fgTwinPl_ven (dstId : AtomId) (pl : LinkPlacement) (off : Nat) :
    (fgTwinPl dstId pl).veneerAt finishGrowB7Atom.id off = pl.veneerAt dstId off := by
  simp [fgTwinPl, pullPlacement0, fgTwinIdMap]

private theorem halloc_to_pool {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {pa sa asn : Nat}
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec heap block pa sa asn)) :
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rustAllocPoolSpec (heap pa sa)
        (fun req => heap (pa - mallocPhysCost req) (sa - mallocSlotsCost req))
        block
        (fun req _ => req ≤ MAX_MALLOC_REQ ∧ mallocPhysCost req ≤ pa ∧ mallocSlotsCost req ≤ sa)
        asn) :=
  AbiCallOk.conseq (spec := rdlAllocSpec heap block pa sa asn) (Nat.le_refl _)
    (fun rb => by
      dsimp only [rustAllocPoolSpec, rdlAllocSpec]
      refine pure_sepConj_elim_left fun ⟨h1, _, ha16, hareq, hmax, hphys, hslots⟩ => ?_
      exact pure_sepConj_intro_left ⟨h1, hmax, ha16, hareq, hphys, hslots⟩ Entails.rfl)
    (fun _ _ => Entails.rfl) halloc

private theorem hrealloc_to_pool {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {oldPtr : BitVec 64} {bs : List (BitVec 8)} {pa sa rsn : Nat}
    (hrealloc : ∀ oldReq, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec heap block oldPtr bs oldReq pa sa rsn)) :
    ∀ oldReq, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rustReallocPoolSpec (heap pa sa)
        (fun newReq => heap (pa - reallocPhysCost newReq + freePhysRefund oldReq)
          (sa - reallocSlotsCost newReq))
        block oldPtr bs oldReq
        (fun newReq _ => newReq ≤ MAX_MALLOC_REQ ∧ reallocPhysCost newReq ≤ pa ∧
          reallocSlotsCost newReq ≤ sa)
        rsn) := fun oldReq =>
  AbiCallOk.conseq (spec := rdlReallocGrowSpec heap block oldPtr bs oldReq pa sa rsn) (Nat.le_refl _)
    (fun rb => by
      dsimp only [rustReallocPoolSpec, rdlReallocGrowSpec]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hold_ne, ha16, hanew, hbs, hold1, hle, _,
          hmax, hphys, hslots⟩ => ?_
      rw [← hx1] at hbs hold1 hle ⊢
      exact pure_sepConj_intro_left
        ⟨hx0, hold_ne, ha16, hanew, hbs, hle, by omega, hmax, hphys, hslots⟩ Entails.rfl)
    (fun _ _ => Entails.rfl) (hrealloc oldReq)

private theorem fg_fresh_of_retag {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hretag : CodeAtomLoaded atom pl ⊢ CodeAtomLoaded finishGrowB7Atom (fgTwinPl atom.id pl))
    (m : MallocngIface onExit pl) (outPtr : BitVec 64) (pa sa asn : Nat)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block pa sa asn)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (finishGrowU8FreshSpec m.Heap m.Block outPtr pa sa asn) := by
  let poolSpec := allocFinishGrowFreshPoolSpec (m.Heap pa sa)
    (fun req => m.Heap (pa - mallocPhysCost req) (sa - mallocSlotsCost req))
    m.Block
    (fun req _ => req ≤ MAX_MALLOC_REQ ∧ mallocPhysCost req ≤ pa ∧ mallocSlotsCost req ≤ sa)
    outPtr asn
  have hbase : AbiCallOk onExit (pl.atomAddr atom.id) ctx poolSpec := by
    have h0 := alloc_finish_grow_fresh_pool_atom_ok (pl := fgTwinPl atom.id pl)
      (m.Heap pa sa)
      (fun req => m.Heap (pa - mallocPhysCost req) (sa - mallocSlotsCost req))
      m.Block
      (fun req _ => req ≤ MAX_MALLOC_REQ ∧ mallocPhysCost req ≤ pa ∧ mallocSlotsCost req ≤ sa)
      outPtr asn
      (Entails.trans hcode hretag)
      (by rw [fgTwinPl_ven]; exact hno_ven _ _)
      (by rw [fgTwinPl_ven]; exact hno_ven _ _)
      hshim
      (halloc_to_pool halloc)
    rwa [fgTwinPl_addr] at h0
  refine AbiCallOk.conseq (spec := poolSpec) (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_) hbase
  · dsimp only [finishGrowU8FreshSpec, poolSpec, allocFinishGrowFreshPoolSpec]
    refine pure_sepConj_elim_left fun ⟨hx0, _, _, hbnd, hx1, hpos, hmax, hphys, hslots⟩ => ?_
    exact pure_sepConj_intro_left
      ⟨hx0, hbnd, hx1, hpos, Nat.le_trans hmax max_malloc_req_le_pow62, hmax, hphys, hslots⟩
      Entails.rfl
  · dsimp only [finishGrowU8FreshSpec, poolSpec, allocFinishGrowFreshPoolSpec]
    refine Entails.trans ?_ (sepExists_intro _ rb'.x0)
    exact Entails.rfl

private theorem fg_realloc_of_retag {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hretag : CodeAtomLoaded atom pl ⊢ CodeAtomLoaded finishGrowB7Atom (fgTwinPl atom.id pl))
    (m : MallocngIface onExit pl) (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (pa sa rsn : Nat)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hrealloc : ∀ oldReq, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq pa sa rsn)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (finishGrowU8ReallocSpec m.Heap m.Block outPtr oldPtr bs pa sa rsn) := by
  let poolSpec := allocFinishGrowReallocPoolSpec (m.Heap pa sa)
    (fun oldReq newReq => m.Heap (pa - reallocPhysCost newReq + freePhysRefund oldReq)
      (sa - reallocSlotsCost newReq))
    m.Block
    (fun _ newReq _ => newReq ≤ MAX_MALLOC_REQ ∧ reallocPhysCost newReq ≤ pa ∧
      reallocSlotsCost newReq ≤ sa)
    outPtr oldPtr bs rsn
  have hbase : AbiCallOk onExit (pl.atomAddr atom.id) ctx poolSpec := by
    have h0 := alloc_finish_grow_realloc_pool_atom_ok (pl := fgTwinPl atom.id pl)
      (m.Heap pa sa)
      (fun oldReq newReq => m.Heap (pa - reallocPhysCost newReq + freePhysRefund oldReq)
        (sa - reallocSlotsCost newReq))
      m.Block
      (fun _ newReq _ => newReq ≤ MAX_MALLOC_REQ ∧ reallocPhysCost newReq ≤ pa ∧
        reallocSlotsCost newReq ≤ sa)
      outPtr oldPtr bs rsn
      (Entails.trans hcode hretag)
      (by rw [fgTwinPl_ven]; exact hno_ven _ _)
      (hrealloc_to_pool hrealloc)
    rwa [fgTwinPl_addr] at h0
  refine AbiCallOk.conseq (spec := poolSpec) (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_) hbase
  · dsimp only [finishGrowU8ReallocSpec, poolSpec, allocFinishGrowReallocPoolSpec]
    refine pure_sepConj_elim_left fun ⟨hx0, _, _, hbnd, hx1_ne, hx2, hold_ne, hbs, hle, _,
        hmax, hphys, hslots⟩ => ?_
    have hold1 : 1 ≤ rb.x1.toNat := by
      by_contra h0
      have htn : rb.x1.toNat = 0 := by omega
      exact hx1_ne (BitVec.eq_of_toNat_eq htn)
    exact pure_sepConj_intro_left
      ⟨hx0, hbnd, hx1_ne, hx2, hold_ne, hbs, hold1, hle,
        Nat.le_trans hmax max_malloc_req_le_pow62, hmax, hphys, hslots⟩
      Entails.rfl
  · dsimp only [finishGrowU8ReallocSpec, poolSpec, allocFinishGrowReallocPoolSpec]
    refine Entails.trans ?_ (sepExists_intro _ rb'.x0)
    exact Entails.rfl

private theorem ratchet_fg_retag (pl : LinkPlacement) :
    CodeAtomLoaded ratchetFinishGrowAtom pl ⊢
      CodeAtomLoaded finishGrowB7Atom (fgTwinPl ratchetFinishGrowAtom.id pl) :=
  CodeAtomLoaded.retag0 (idMap := fgTwinIdMap ratchetFinishGrowAtom.id) (symMap := id)
    (by rfl_kernel) (by rfl_kernel) (by rfl_kernel) (by rfl_kernel) (by rfl_kernel)

private theorem handshake_fg_retag (pl : LinkPlacement) :
    CodeAtomLoaded handshakeFinishGrowAtom pl ⊢
      CodeAtomLoaded finishGrowB7Atom (fgTwinPl handshakeFinishGrowAtom.id pl) :=
  CodeAtomLoaded.retag0 (idMap := fgTwinIdMap handshakeFinishGrowAtom.id) (symMap := id)
    (by rfl_kernel) (by rfl_kernel) (by rfl_kernel) (by rfl_kernel) (by rfl_kernel)

theorem ratchet_fg_fresh_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (outPtr : BitVec 64)
    (pa sa asn : Nat) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded ratchetFinishGrowAtom pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block pa sa asn)) :
    AbiCallOk onExit (pl.atomAddr ratchetFinishGrowAtom.id) ctx
      (finishGrowU8FreshSpec m.Heap m.Block outPtr pa sa asn) :=
  fg_fresh_of_retag (ratchet_fg_retag pl) m outPtr pa sa asn hno_ven hcode hshim halloc

theorem ratchet_fg_realloc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (outPtr oldPtr : BitVec 64)
    (bs : List (BitVec 8)) (pa sa rsn : Nat) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded ratchetFinishGrowAtom pl)
    (hrealloc : ∀ oldReq, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq pa sa rsn)) :
    AbiCallOk onExit (pl.atomAddr ratchetFinishGrowAtom.id) ctx
      (finishGrowU8ReallocSpec m.Heap m.Block outPtr oldPtr bs pa sa rsn) :=
  fg_realloc_of_retag (ratchet_fg_retag pl) m outPtr oldPtr bs pa sa rsn hno_ven hcode hrealloc

theorem handshake_fg_fresh_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (outPtr : BitVec 64)
    (pa sa asn : Nat) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded handshakeFinishGrowAtom pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block pa sa asn)) :
    AbiCallOk onExit (pl.atomAddr handshakeFinishGrowAtom.id) ctx
      (finishGrowU8FreshSpec m.Heap m.Block outPtr pa sa asn) :=
  fg_fresh_of_retag (handshake_fg_retag pl) m outPtr pa sa asn hno_ven hcode hshim halloc

theorem handshake_fg_realloc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (outPtr oldPtr : BitVec 64)
    (bs : List (BitVec 8)) (pa sa rsn : Nat) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded handshakeFinishGrowAtom pl)
    (hrealloc : ∀ oldReq, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq pa sa rsn)) :
    AbiCallOk onExit (pl.atomAddr handshakeFinishGrowAtom.id) ctx
      (finishGrowU8ReallocSpec m.Heap m.Block outPtr oldPtr bs pa sa rsn) :=
  fg_realloc_of_retag (handshake_fg_retag pl) m outPtr oldPtr bs pa sa rsn hno_ven hcode hrealloc

/-! ## 4. Specialized `do_reserve_and_handle` Proofs (`Ratchet`, `Runtime`, `Handshake`) via `DoReserveAllocV4` + `retag0` -/

private theorem ab_out_props {ab : ProofLib.V4.AllocaId → BitVec 64}
    (hLay : FrameChunksAbLayout doReserveBa_hints.frameSize doReserveBa_hints.chunks ab) :
    ab 0 ≠ 0#64 ∧ (ab 0).toNat % 8 = 0 := by
  obtain ⟨sp0, hspAl, rfl⟩ := hLay
  have habEq : ProofLib.Arm64.V4.frameChunksAb sp0 doReserveBa_hints.frameSize
      doReserveBa_hints.chunks 0 = sp0 + (-56#64) := rfl
  rw [habEq]
  have hMod16 : (sp0 + (-56#64)).toNat % 16 = 8 := by
    rw [BitVec.toNat_add]
    have hm : ((-56#64 : BitVec 64)).toNat = 2 ^ 64 - 56 := by decide
    rw [hm]; omega
  refine ⟨fun h => ?_, by omega⟩
  have hz := congrArg BitVec.toNat h
  change (sp0 + (-56#64)).toNat = 0 at hz
  omega

private theorem alloca24_extract {P Q : SepProp} {ab : ProofLib.V4.AllocaId → BitVec 64}
    (h : (ab 0).toNat + 24 ≤ 2 ^ 64 → (P ∗ ptsToUninit (ab 0) 24) ⊢ Q) :
    (P ∗ ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep [{ size := 24, align := 8 }] ab) ⊢ Q := by
  change (P ∗ (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 24 ∗ emp)) ⊢ Q
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ (P ∗ ptsToUninit (ab 0) 24))
    (pure_sepConj_elim_left h)

private theorem entails_exists_left {α : Type} {F : α → SepProp} {R Q : SepProp}
    (h : ∀ a, (F a ∗ R) ⊢ Q) : ((∃ₛ a, F a) ∗ R) ⊢ Q := by
  rw [AtomSep.sepExists_sepConj_left]; exact sepExists_elim h

private theorem bv_max_ugt_if {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (if (BitVec.ofNat 64 y).ult (BitVec.ofNat 64 x) then BitVec.ofNat 64 x else BitVec.ofNat 64 y) =
      BitVec.ofNat 64 (Nat.max x y) := by
  have hiff : (BitVec.ofNat 64 y).ult (BitVec.ofNat 64 x) = true ↔ y < x := by
    simp only [BitVec.ult, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, decide_eq_true_eq]
  by_cases h : y < x
  · rw [hiff.mpr h]; simp [Nat.max_eq_left (Nat.le_of_lt h)]
  · have hf : (BitVec.ofNat 64 y).ult (BitVec.ofNat 64 x) = false :=
      Bool.eq_false_iff.mpr (fun ht => h (hiff.mp ht))
    rw [hf]; simp [Nat.max_eq_right (Nat.le_of_not_lt h)]

private theorem grow_cap_ba_v5 {oldCap : Nat} {x1 x2 : BitVec 64}
    (hmax : rawVecGrowCap oldCap (x1.toNat + x2.toNat) ≤ MAX_MALLOC_REQ) :
    let sum := x2 + x1
    let dbl := BitVec.ofNat 64 oldCap <<< 1
    let m1 := if dbl.ult sum then sum else dbl
    (if (8#64 : BitVec 64).ult m1 then m1 else 8#64) =
      BitVec.ofNat 64 (rawVecGrowCap oldCap (x1.toNat + x2.toNat)) := by
  have hmax64 : MAX_MALLOC_REQ < 2 ^ 64 := by dsimp [MAX_MALLOC_REQ]; decide
  have hreq : x1.toNat + x2.toNat ≤ rawVecGrowCap oldCap (x1.toNat + x2.toNat) :=
    rawVecGrowCap_ge_req oldCap (x1.toNat + x2.toNat)
  have hdbl : 2 * oldCap ≤ rawVecGrowCap oldCap (x1.toNat + x2.toNat) :=
    rawVecGrowCap_ge_double oldCap (x1.toNat + x2.toNat)
  have hsum_lt : x1.toNat + x2.toNat < 2 ^ 64 := by omega
  have hdbl_lt : 2 * oldCap < 2 ^ 64 := by omega
  have hsum_eq : x2 + x1 = BitVec.ofNat 64 (x1.toNat + x2.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_comm x2.toNat x1.toNat, Nat.mod_eq_of_lt hsum_lt]
  have hdbl_eq : BitVec.ofNat 64 oldCap <<< 1 = BitVec.ofNat 64 (2 * oldCap) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  dsimp only
  rw [hsum_eq, hdbl_eq, bv_max_ugt_if hsum_lt hdbl_lt]
  have hm1_lt : Nat.max (x1.toNat + x2.toNat) (2 * oldCap) < 2 ^ 64 := by unfold Nat.max; omega
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv_max_ugt_if hm1_lt (by decide)]
  rfl

private abbrev drSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr finishGrowB7Atom.id
  | _ => pl.atomAddr doReserveBaAtom.id

private def drFgExt (pl : LinkPlacement) (fgAbi : BitVec 64 → AbiSpec) : Arm64EnvCtx :=
  { (Arm64EnvCtx.empty (drSymAddr pl) rustStdCallConvTable) with
    calls := fun s cId sp =>
      s = 0 ∧ cId = ccId_gpr 4 1 ∧ ∃ outPtr : BitVec 64,
        sp = mkV4GprSpec (ccId_gpr 4 1) 4 1 (gprPre (fgAbi outPtr)) (gprPost (fgAbi outPtr)) }

private theorem drFgExt_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {stackOf : SymId → Nat} {fgAbi : BitVec 64 → AbiSpec}
    (hStack : ∀ outPtr, (fgAbi outPtr).stackNeed ≤ stackOf 0)
    (hPre : ∀ outPtr rb, (fgAbi outPtr).pre (regsOfGpr (aapcs64GprVals 4 rb)) ⊢ (fgAbi outPtr).pre rb)
    (hPost : ∀ outPtr rb rb', (fgAbi outPtr).post rb rb' ⊢
      (fgAbi outPtr).post (regsOfGpr (aapcs64GprVals 4 rb)) (regsOfGpr (aapcs64GprVals 1 rb')))
    (hCall : ∀ outPtr, AbiCallOk onExit (pl.atomAddr finishGrowB7Atom.id) ctx (fgAbi outPtr)) :
    Arm64ExtSound onExit ctx (drFgExt pl fgAbi) stackOf .sysv := by
  intro s cId cc sig sp hC hLook hSig
  rcases hC with ⟨rfl, rfl, outPtr, rfl⟩
  dsimp only [drFgExt, Arm64EnvCtx.empty] at hLook ⊢
  have hcc : cc = aapcs64CallConv 4 1 0 0 false := Option.some.inj hLook.symm
  subst hcc
  have hsig : sig = CallSig.c 4 1 (stackOf 0) .sysv := Option.some.inj hSig.symm
  subst hsig
  exact fnSpecAt_of_abiCallOk_gpr (ccId := ccId_gpr 4 1) (nArgs := 4) (nRets := 1)
    (hStack outPtr) (hPre outPtr) (hPost outPtr) (hCall outPtr)

private theorem dr_prog_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [hPers : SepPersistent ctx] {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    (fgStack : Nat) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hCode : ctx ⊢ CodeAtomLoaded doReserveBaAtom pl)
    (hSymEq : ext.symAddr = drSymAddr pl) (hCcEq : ext.callConvs = rustStdCallConvTable)
    (hExt : Arm64ExtSound onExit ctx ext stackOf .sysv)
    (hS0 : stackOf 0 ≤ fgStack)
    (hS2 : stackOf 2 = 64 + fgStack) :
    Arm64ProgLinked onExit ctx
      (MidProg.add MidProg.empty 2
        { fn := doReserveBa_l2, cc := ccId_gpr 3 0,
          abPred := FrameChunksAbLayout doReserveBa_hints.frameSize doReserveBa_hints.chunks })
      ext stackOf .sysv := by
  have hVen : ctx ⊢ AtomVeneersLoaded doReserveBaAtom pl :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers (hno_ven _))
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) (by rw [hCcEq]; rfl) ?_
  intro envCtx _ _ _ hCalls
  rw [hSymEq, hS2]
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_noTls onExit doReserveBaAtom pl ctx
    rustStdCallConvTable cc3_0 doReserveBa_hints doReserveBa_l1 envCtx fgStack
    (fun d => stackOf d.sym) rfl (fun _ hl => hl) (by rfl_kernel) hCode hVen doReserveBa_cert1
    (fun d hd => by
      simp only [doReserveBa_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl; exact hS0)
    (fun desc calleeCc sig spec hmem hLook hSig hCall => by
      simp only [doReserveBa_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl
      rw [← hCcEq] at hLook
      dsimp only at hLook hSig hCall ⊢
      have hFn := hCalls 0 (ccId_gpr 4 1) calleeCc sig spec hLook hSig hCall
      rw [hSymEq] at hFn
      refine ⟨rfl, ?_⟩
      convert hFn using 2
      simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
        AtomSep.ObjLink.LinkPlacement.targetBase, drSymAddr]
      rw [show (BitVec.ofInt 64 0) = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero]
      rfl)
    (fun _ hd => nomatch hd) (hIndCalls := fun _ _ _ _ hmem => nomatch hmem)
  have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased ctx
      hPers doReserveBa_l2 doReserveBa_l1 :=
    ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased ctx hPers
      doReserveBa_l1 doReserveBa_l2 (ProofLib.V4.L2.L2Hints.canonical .erased)
      (fun _ _ h => False.elim (List.not_mem_nil h))
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch) doReserveBa_cert2
  exact ProofLib.Arm64.V4.Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnLo := doReserveBa_l1)
    rfl Entails.rfl hRef hL1

private theorem dr_ba_fresh_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64)
    (pa sa asn : Nat) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded doReserveBaAtom pl)
    (hfg : ∀ outPtr, AbiCallOk onExit (pl.atomAddr finishGrowB7Atom.id) ctx
      (finishGrowU8FreshSpec heap block outPtr pa sa asn)) :
    AbiCallOk onExit (pl.atomAddr doReserveBaAtom.id) ctx
      (specDoReserveFreshU8Spec heap block selfPtr oldPtr pa sa asn) := by
  let fgAbi (outPtr : BitVec 64) := finishGrowU8FreshSpec heap block outPtr pa sa asn
  let targetSpec := specDoReserveFreshU8Spec heap block selfPtr oldPtr pa sa asn
  let stackOf : SymId → Nat
    | 0 => 32 + asn | _ => 96 + asn
  have hExt : Arm64ExtSound onExit ctx (drFgExt pl fgAbi) stackOf .sysv :=
    drFgExt_sound (fun _ => Nat.le_refl _) (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _) hfg
  have hLinked := dr_prog_linked (32 + asn) hno_ven hcode rfl rfl hExt
    (Nat.le_refl _) (show 96 + asn = 64 + (32 + asn) by omega)
  refine abiCallOk_of_wpProgCall_gpr (sym := 2) (ccId := ccId_gpr 3 0) (nArgs := 3) (nRets := 0) (tp := 0#64)
    hLinked rfl (Nat.le_refl _) (gprPre targetSpec) (gprPost targetSpec)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hlen
  dsimp only [gprPre, gprPost, targetSpec, specDoReserveFreshU8Spec, regsOfGpr]
  refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
  refine pure_sepConj_elim_left fun ⟨hx0, _hself16, hcapMax, hphys, hslots⟩ => ?_
  subst x0
  let newCap := rawVecGrowCap 0 (x1.toNat + x2.toNat)
  have hmax64 : MAX_MALLOC_REQ < 2 ^ 64 := by dsimp [MAX_MALLOC_REQ]; decide
  have hreq_le : x1.toNat + x2.toNat ≤ newCap := rawVecGrowCap_ge_req 0 (x1.toNat + x2.toNat)
  have hcap_ge8 : 8 ≤ newCap := rawVecGrowCap_ge_eight 0 (x1.toNat + x2.toNat)
  have hcap_lt64 : newCap < 2 ^ 64 := by omega
  have hcap_tn : (BitVec.ofNat 64 newCap).toNat = newCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt64]
  have hgrow := grow_cap_ba_v5 (oldCap := 0) (x1 := x1) (x2 := x2) hcapMax
  have hgrow0 : (if (8#64 : BitVec 64).ult (if (0#64 : BitVec 64).ult (x2 + x1) = true then x2 + x1 else 0#64) = true then
      if (0#64 : BitVec 64).ult (x2 + x1) = true then x2 + x1 else 0#64 else 8#64) =
    BitVec.ofNat 64 newCap := by
    simpa only [show (0#64 : BitVec 64) <<< 1 = 0#64 from rfl] using hgrow
  prog_inline; intro ab hab
  dsimp only [List.map]
  refine alloca24_extract fun hout_bnd => ?_
  obtain ⟨hout_nz, hout_al⟩ := ab_out_props hab
  prog_enter; prog_steps_block
  prog_branch_false by
    simp only [ProofLib.V4.evalOvfPred, ProofLib.V4.W.bits, decide_eq_false_iff_not]; omega
  prog_enter; prog_steps_block
  refine wpProgOps_call_ext_gpr1
    (xs := [ab 0, 0#64, oldPtr, BitVec.ofNat 64 newCap])
    (F := ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr)
    rfl ⟨rfl, rfl, ab 0, rfl⟩
    (by
      simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map]
      simpa using congrArg (fun v => [ProofLib.V4.Val.int .w64 (ab 0),
        ProofLib.V4.Val.int .w64 0#64, ProofLib.V4.Val.int .w64 oldPtr,
        ProofLib.V4.Val.int .w64 v]) hgrow0)
    rfl
    (by
      dsimp only [gprPre, fgAbi, finishGrowU8FreshSpec, regsOfGpr]
      sep_cancel
      rw [hcap_tn]
      exact ⟨rfl, hout_nz, hout_al, hout_bnd, rfl, by omega, hcapMax, hphys, hslots⟩)
    ?_
  intro _fgRet
  dsimp only [gprPost, fgAbi, finishGrowU8FreshSpec, regsOfGpr]
  refine entails_exists_left fun newPtr => ?_
  refine entails_pure_left_pair fun ⟨hnp_ne, hnp_al, hnp_va, hnp_bnd⟩ => ?_
  rw [hcap_tn] at hnp_va hnp_bnd ⊢
  prog_steps_block
  rw [show (if (8#64 : BitVec 64).ult (if (0#64 <<< 1).ult (x2 + x1) = true then x2 + x1 else 0#64 <<< 1) = true then
      if (0#64 <<< 1).ult (x2 + x1) = true then x2 + x1 else 0#64 <<< 1 else 8#64) =
    BitVec.ofNat 64 newCap from hgrow]
  prog_enter; prog_steps_block
  dsimp only [matchGprList]
  prog_reclaim
  refine Entails.trans ?_ (sepExists_intro _ newPtr)
  refine pure_sepConj_intro_left ⟨hnp_ne, hnp_al, hnp_va, hnp_bnd⟩ ?_
  simp only [ProofLib.V4.Val.encodeLE, ptsToU64]
  sep_frame

private theorem dr_ba_grow_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (pa sa rsn : Nat)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded doReserveBaAtom pl)
    (hfg : ∀ outPtr, AbiCallOk onExit (pl.atomAddr finishGrowB7Atom.id) ctx
      (finishGrowU8ReallocSpec heap block outPtr oldPtr bs pa sa rsn)) :
    AbiCallOk onExit (pl.atomAddr doReserveBaAtom.id) ctx
      (specDoReserveGrowU8Spec heap block selfPtr oldPtr oldCap bs pa sa rsn) := by
  let fgAbi (outPtr : BitVec 64) := finishGrowU8ReallocSpec heap block outPtr oldPtr bs pa sa rsn
  let targetSpec := specDoReserveGrowU8Spec heap block selfPtr oldPtr oldCap bs pa sa rsn
  let stackOf : SymId → Nat
    | 0 => 32 + rsn | _ => 96 + rsn
  have hExt : Arm64ExtSound onExit ctx (drFgExt pl fgAbi) stackOf .sysv :=
    drFgExt_sound (fun _ => Nat.le_refl _) (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _) hfg
  have hLinked := dr_prog_linked (32 + rsn) hno_ven hcode rfl rfl hExt
    (Nat.le_refl _) (show 96 + rsn = 64 + (32 + rsn) by omega)
  refine abiCallOk_of_wpProgCall_gpr (sym := 2) (ccId := ccId_gpr 3 0) (nArgs := 3) (nRets := 0) (tp := 0#64)
    hLinked rfl (Nat.le_refl _) (gprPre targetSpec) (gprPost targetSpec)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hlen
  dsimp only [gprPre, gprPost, targetSpec, specDoReserveGrowU8Spec, regsOfGpr]
  refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
  refine pure_sepConj_elim_left fun ⟨hx0, _hself16, hold1, hold_ne, hbsOld, hcapMax, hphys, hslots⟩ => ?_
  subst x0
  let newCap := rawVecGrowCap oldCap (x1.toNat + x2.toNat)
  have hmax64 : MAX_MALLOC_REQ < 2 ^ 64 := by dsimp [MAX_MALLOC_REQ]; decide
  have hreq_le : x1.toNat + x2.toNat ≤ newCap := rawVecGrowCap_ge_req oldCap (x1.toNat + x2.toNat)
  have hdbl_le : 2 * oldCap ≤ newCap := rawVecGrowCap_ge_double oldCap (x1.toNat + x2.toNat)
  have hcap_ge8 : 8 ≤ newCap := rawVecGrowCap_ge_eight oldCap (x1.toNat + x2.toNat)
  have hold_lt64 : oldCap < 2 ^ 64 := by omega
  have hcap_lt64 : newCap < 2 ^ 64 := by omega
  have hold_tn : (BitVec.ofNat 64 oldCap).toNat = oldCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt64]
  have hcap_tn : (BitVec.ofNat 64 newCap).toNat = newCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt64]
  have hold_bv_ne : BitVec.ofNat 64 oldCap ≠ 0#64 := by
    intro h; have ht := congrArg BitVec.toNat h; rw [hold_tn] at ht; change oldCap = 0 at ht; omega
  have hgrow := grow_cap_ba_v5 (oldCap := oldCap) (x1 := x1) (x2 := x2) hcapMax
  prog_inline; intro ab hab
  dsimp only [List.map]
  refine alloca24_extract fun hout_bnd => ?_
  obtain ⟨hout_nz, hout_al⟩ := ab_out_props hab
  prog_enter; prog_steps_block
  prog_branch_false by
    simp only [ProofLib.V4.evalOvfPred, ProofLib.V4.W.bits, decide_eq_false_iff_not]; omega
  prog_enter; prog_steps_block
  refine wpProgOps_call_ext_gpr1
    (xs := [ab 0, BitVec.ofNat 64 oldCap, oldPtr, BitVec.ofNat 64 newCap])
    (F := ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr)
    rfl ⟨rfl, rfl, ab 0, rfl⟩
    (by
      simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map]
      simpa using congrArg (fun v => [ProofLib.V4.Val.int .w64 (ab 0),
        ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 oldCap), ProofLib.V4.Val.int .w64 oldPtr,
        ProofLib.V4.Val.int .w64 v]) hgrow)
    rfl
    (by
      dsimp only [gprPre, fgAbi, finishGrowU8ReallocSpec, regsOfGpr]
      rw [hold_tn, hcap_tn]
      sep_cancel
      exact ⟨rfl, hout_nz, hout_al, hout_bnd, hold_bv_ne, rfl, hold_ne, hbsOld,
        by omega, by omega, hcapMax, hphys, hslots⟩)
    ?_
  intro _fgRet
  dsimp only [gprPost, fgAbi, finishGrowU8ReallocSpec, regsOfGpr]
  refine entails_exists_left fun newPtr => ?_
  refine entails_pure_left_pair fun ⟨hnp_ne, hnp_al, hnp_va, hnp_bnd⟩ => ?_
  rw [hcap_tn] at hnp_va hnp_bnd ⊢
  rw [hold_tn]
  prog_steps_block
  rw [show (if (8#64 : BitVec 64).ult (if (BitVec.ofNat 64 oldCap <<< 1).ult (x2 + x1) = true then x2 + x1
        else BitVec.ofNat 64 oldCap <<< 1) = true then
      if (BitVec.ofNat 64 oldCap <<< 1).ult (x2 + x1) = true then x2 + x1
        else BitVec.ofNat 64 oldCap <<< 1 else 8#64) =
    BitVec.ofNat 64 newCap from hgrow]
  prog_enter; prog_steps_block
  dsimp only [matchGprList]
  prog_reclaim
  refine Entails.trans ?_ (sepExists_intro _ newPtr)
  refine pure_sepConj_intro_left ⟨hnp_ne, hnp_al, hnp_va, hnp_bnd⟩ ?_
  simp only [ProofLib.V4.Val.encodeLE, ptsToU64]
  sep_frame

private def drTwinIdMap (drId fgId : AtomId) (id : AtomId) : AtomId :=
  if id == doReserveBaAtom.id then drId
  else if id == finishGrowB7Atom.id then fgId
  else id

private abbrev drTwinPl (drId fgId : AtomId) (pl : LinkPlacement) : LinkPlacement :=
  pullPlacement0 pl (drTwinIdMap drId fgId) id

private theorem drTwinPl_addr_dr (drId fgId : AtomId) (pl : LinkPlacement) :
    (drTwinPl drId fgId pl).atomAddr doReserveBaAtom.id = pl.atomAddr drId := by
  simp [drTwinPl, pullPlacement0, drTwinIdMap]

private theorem drTwinPl_addr_fg (drId fgId : AtomId) (pl : LinkPlacement) :
    (drTwinPl drId fgId pl).atomAddr finishGrowB7Atom.id = pl.atomAddr fgId := by
  have hne : finishGrowB7Atom.id ≠ doReserveBaAtom.id := by decide
  simp [drTwinPl, pullPlacement0, drTwinIdMap, hne]

private theorem dr_fresh_of_retag {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {drAtom fgAtom : CodeAtom}
    (hretag : CodeAtomLoaded drAtom pl ⊢
      CodeAtomLoaded doReserveBaAtom (drTwinPl drAtom.id fgAtom.id pl))
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (pa sa asn : Nat)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded drAtom pl)
    (hfg : ∀ outPtr, AbiCallOk onExit (pl.atomAddr fgAtom.id) ctx
      (finishGrowU8FreshSpec m.Heap m.Block outPtr pa sa asn)) :
    AbiCallOk onExit (pl.atomAddr drAtom.id) ctx
      (specDoReserveFreshU8Spec m.Heap m.Block selfPtr oldPtr pa sa asn) := by
  have hbase := dr_ba_fresh_ok (pl := drTwinPl drAtom.id fgAtom.id pl)
    m.Heap m.Block selfPtr oldPtr pa sa asn
    (fun id off => hno_ven _ off) (Entails.trans hcode hretag)
    (fun outPtr => by rw [drTwinPl_addr_fg]; exact hfg outPtr)
  rwa [drTwinPl_addr_dr] at hbase

private theorem dr_grow_of_retag {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {drAtom fgAtom : CodeAtom}
    (hretag : CodeAtomLoaded drAtom pl ⊢
      CodeAtomLoaded doReserveBaAtom (drTwinPl drAtom.id fgAtom.id pl))
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (pa sa rsn : Nat)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded drAtom pl)
    (hfg : ∀ outPtr, AbiCallOk onExit (pl.atomAddr fgAtom.id) ctx
      (finishGrowU8ReallocSpec m.Heap m.Block outPtr oldPtr bs pa sa rsn)) :
    AbiCallOk onExit (pl.atomAddr drAtom.id) ctx
      (specDoReserveGrowU8Spec m.Heap m.Block selfPtr oldPtr oldCap bs pa sa rsn) := by
  have hbase := dr_ba_grow_ok (pl := drTwinPl drAtom.id fgAtom.id pl)
    m.Heap m.Block selfPtr oldPtr oldCap bs pa sa rsn
    (fun id off => hno_ven _ off) (Entails.trans hcode hretag)
    (fun outPtr => by rw [drTwinPl_addr_fg]; exact hfg outPtr)
  rwa [drTwinPl_addr_dr] at hbase

private theorem ratchet_dr_retag (pl : LinkPlacement) :
    CodeAtomLoaded ratchetDoReserveAtom pl ⊢
      CodeAtomLoaded doReserveBaAtom (drTwinPl ratchetDoReserveAtom.id ratchetFinishGrowAtom.id pl) :=
  CodeAtomLoaded.retag0 (idMap := drTwinIdMap ratchetDoReserveAtom.id ratchetFinishGrowAtom.id)
    (symMap := id) (by rfl_kernel) (by rfl_kernel) (by rfl_kernel) (by rfl_kernel) (by rfl_kernel)

private theorem runtime_dr_retag (pl : LinkPlacement) :
    CodeAtomLoaded runtimeDoReserveAtom pl ⊢
      CodeAtomLoaded doReserveBaAtom (drTwinPl runtimeDoReserveAtom.id runtimeFinishGrowAtom.id pl) :=
  CodeAtomLoaded.retag0 (idMap := drTwinIdMap runtimeDoReserveAtom.id runtimeFinishGrowAtom.id)
    (symMap := id) (by rfl_kernel) (by rfl_kernel) (by rfl_kernel) (by rfl_kernel) (by rfl_kernel)

private theorem handshake_dr_retag (pl : LinkPlacement) :
    CodeAtomLoaded handshakeDoReserveAtom pl ⊢
      CodeAtomLoaded doReserveBaAtom (drTwinPl handshakeDoReserveAtom.id handshakeFinishGrowAtom.id pl) :=
  CodeAtomLoaded.retag0 (idMap := drTwinIdMap handshakeDoReserveAtom.id handshakeFinishGrowAtom.id)
    (symMap := id) (by rfl_kernel) (by rfl_kernel) (by rfl_kernel) (by rfl_kernel) (by rfl_kernel)

theorem ratchet_dr_fresh_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (pa sa asn : Nat) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded ratchetDoReserveAtom pl)
    (hfg : ∀ outPtr, AbiCallOk onExit (pl.atomAddr ratchetFinishGrowAtom.id) ctx
      (finishGrowU8FreshSpec m.Heap m.Block outPtr pa sa asn)) :
    AbiCallOk onExit (pl.atomAddr ratchetDoReserveAtom.id) ctx
      (specDoReserveFreshU8Spec m.Heap m.Block selfPtr oldPtr pa sa asn) :=
  dr_fresh_of_retag (ratchet_dr_retag pl) m selfPtr oldPtr pa sa asn hno_ven hcode hfg

theorem ratchet_dr_grow_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (pa sa rsn : Nat)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded ratchetDoReserveAtom pl)
    (hfg : ∀ outPtr, AbiCallOk onExit (pl.atomAddr ratchetFinishGrowAtom.id) ctx
      (finishGrowU8ReallocSpec m.Heap m.Block outPtr oldPtr bs pa sa rsn)) :
    AbiCallOk onExit (pl.atomAddr ratchetDoReserveAtom.id) ctx
      (specDoReserveGrowU8Spec m.Heap m.Block selfPtr oldPtr oldCap bs pa sa rsn) :=
  dr_grow_of_retag (ratchet_dr_retag pl) m selfPtr oldPtr oldCap bs pa sa rsn hno_ven hcode hfg

theorem runtime_dr_fresh_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (pa sa asn : Nat) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded runtimeDoReserveAtom pl)
    (hfg : ∀ outPtr, AbiCallOk onExit (pl.atomAddr runtimeFinishGrowAtom.id) ctx
      (finishGrowU8FreshSpec m.Heap m.Block outPtr pa sa asn)) :
    AbiCallOk onExit (pl.atomAddr runtimeDoReserveAtom.id) ctx
      (specDoReserveFreshU8Spec m.Heap m.Block selfPtr oldPtr pa sa asn) :=
  dr_fresh_of_retag (runtime_dr_retag pl) m selfPtr oldPtr pa sa asn hno_ven hcode hfg

theorem runtime_dr_grow_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (pa sa rsn : Nat)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded runtimeDoReserveAtom pl)
    (hfg : ∀ outPtr, AbiCallOk onExit (pl.atomAddr runtimeFinishGrowAtom.id) ctx
      (finishGrowU8ReallocSpec m.Heap m.Block outPtr oldPtr bs pa sa rsn)) :
    AbiCallOk onExit (pl.atomAddr runtimeDoReserveAtom.id) ctx
      (specDoReserveGrowU8Spec m.Heap m.Block selfPtr oldPtr oldCap bs pa sa rsn) :=
  dr_grow_of_retag (runtime_dr_retag pl) m selfPtr oldPtr oldCap bs pa sa rsn hno_ven hcode hfg

theorem handshake_dr_fresh_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (pa sa asn : Nat) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded handshakeDoReserveAtom pl)
    (hfg : ∀ outPtr, AbiCallOk onExit (pl.atomAddr handshakeFinishGrowAtom.id) ctx
      (finishGrowU8FreshSpec m.Heap m.Block outPtr pa sa asn)) :
    AbiCallOk onExit (pl.atomAddr handshakeDoReserveAtom.id) ctx
      (specDoReserveFreshU8Spec m.Heap m.Block selfPtr oldPtr pa sa asn) :=
  dr_fresh_of_retag (handshake_dr_retag pl) m selfPtr oldPtr pa sa asn hno_ven hcode hfg

theorem handshake_dr_grow_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (pa sa rsn : Nat)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded handshakeDoReserveAtom pl)
    (hfg : ∀ outPtr, AbiCallOk onExit (pl.atomAddr handshakeFinishGrowAtom.id) ctx
      (finishGrowU8ReallocSpec m.Heap m.Block outPtr oldPtr bs pa sa rsn)) :
    AbiCallOk onExit (pl.atomAddr handshakeDoReserveAtom.id) ctx
      (specDoReserveGrowU8Spec m.Heap m.Block selfPtr oldPtr oldCap bs pa sa rsn) :=
  dr_grow_of_retag (handshake_dr_retag pl) m selfPtr oldPtr oldCap bs pa sa rsn hno_ven hcode hfg

end LibsignalBinary.Proofs.Cli.LinkExtProtocol2a1
