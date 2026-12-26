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
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord2 -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.ProtoV5RecPromoteStateDecomp
import GeneratedLean.VDec.ProtoV5RecPromoteOldDecomp
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Protocol.SessionRecord2c

/-!
# `SessionRecord::promote_state` (`P090`) & `SessionRecord::promote_old_session` (`P075`) (`Protocol.SessionRecord3`)

Proves reusable `Vec<Vec<u8>>` element-erasure helpers (`slice_open_for_erase`,
`slice_close_after_erase`) and `0-sorry` ProofLib V5 (`MidProg` Tier 0) `AbiCallOk` contracts
(`_atom_ok` and `_sym_ok`) for `P090` `SessionRecord::promote_state` and `P075`
`SessionRecord::promote_old_session`, with `AbiSpec`s `rfl`-identical to `Cli.ExtDepsProtocol2`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionRecord3

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk AbiFlavor MachineRegs Dfrac SepProp SepPersistent Entails
  emp ptsTo ptsToU64 ptsToUninit CodeAtomLoaded affine_elim
  ptsTo_append ptsToUninit_add ptsTo_uninit_of_full sepConj_assoc
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (
  AtomVeneersLoaded atomVeneersLoaded_of_noVeneers
)
open ProofLib.V4 (Val CallConvId SymId AllocaId BlockId VarId CallConvTable envGetList wpTerm wpBlockTerm wpFnTerm)
open ProofLib.Arm64.V4 (
  arm64V4Arch Arm64Loc Arm64CallCfg Arm64EnvCtx Arm64AtomCalleeDesc FrameChunksAbLayout aapcs64CallConv
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec matchGprList)
open ProofLib.Core.V5 (
  MidProg progArch wpProgCall_enter midAllocaRes midAllocaResAux
)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked arm64ExtSound_empty arm64ExtSound_withCall_abiCallOk_gpr
  arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall_gpr aapcs64GprVals
  wpProgOps_call_ext_gpr0_bupd wpProgOps_call_ext_gpr1 wpProgOps_call_ext_gpr1_bupd
  wpProgTerm_tailCall_ext_gpr1_bupd
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memmoveInBufSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolSessionCoreCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own
  ProtoSessionData SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  ofNat64_toNat ofNat64_eq_zero_iff ofNat64_add_one_ne_zero reloc_sessionStructure memcpy_in_rt
)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (
  dealloc_no_refund_in_runtime_ctx ofNat64_sub_one
)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (
  sessionRecordPromoteStateSym sessionRecordPromoteOldSessionSym
  promoteStateAtom promoteOldSessionAtom promotePrev promoteOldPrev
  ProtocolSessionRecordCodecs
  reloc_vecU8Slice rustVecU8SliceOwn_append rustVecU8SliceOwn_split_at writeSlice_erase_24
)
open LibsignalBinary.Proofs.Protocol.SessionRecord2 (
  ArchiveCurrBounded archiveCurrPhys archiveCurrSlots archiveStackNeed
  archiveCurrentStateInnerSpec mul24_shl_eq
)
open LibsignalBinary.Proofs.Protocol.SessionRecord2c (archive_current_state_inner_atom_ok)
open LibsignalBinary.Generated.Protocol (
  rNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord27archive_current_state_innerAtomId
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureEBGAtomId
)
open GeneratedLean.VDec.ProtoV5RecPromoteStateDecomp (
  protoRecPromoteState_ccTable protoRecPromoteState_hints
  protoRecPromoteState_l2 protoRecPromoteState_lowerSoundWith
)
open GeneratedLean.VDec.ProtoV5RecPromoteOldDecomp (
  protoRecPromoteOld_ccTable protoRecPromoteOld_hints
  protoRecPromoteOld_l2 protoRecPromoteOld_lowerSoundWith
)

private theorem forget_ptsTo {addr : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (h : bs.length = n) : ptsTo addr .full bs ⊢ |==> ptsToUninit addr n := by
  subst h; exact ptsTo_uninit_of_full addr bs

/-! ## 1. Shared `Vec<Vec<u8>>` Element-Erasure Helpers (Reused by `P075` & `P062`) -/

theorem add_mvn_eq_sub {len idx : Nat} (_hlen63 : len < 2 ^ 63) (hidx : idx < len) :
    BitVec.ofNat 64 len + ~~~(BitVec.ofNat 64 idx) = BitVec.ofNat 64 (len - 1 - idx) := by
  have heq : BitVec.ofNat 64 idx + BitVec.ofNat 64 (len - 1 - idx) + 1#64 = BitVec.ofNat 64 len := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  generalize BitVec.ofNat 64 len = x, BitVec.ofNat 64 idx = y,
    BitVec.ofNat 64 (len - 1 - idx) = z at heq ⊢
  bv_omega

/-- Splits `RustVecU8SliceOwn block bufPtr .full vs` at `idx < vs.length` for `Vec::remove(idx)`. -/
theorem slice_open_for_erase (block : BitVec 64 → Nat → SepProp)
    (vs : List (List (BitVec 8))) {idx : Nat} (hidx : idx < vs.length)
    (bufPtr : BitVec 64) (h24_lt : 24 * vs.length < 2 ^ 63)
    (hbnd : bufPtr.toNat + 24 * vs.length ≤ 2 ^ 64) :
    let elemPtr := bufPtr + BitVec.ofNat 64 (24 * idx)
    RustVecU8SliceOwn block bufPtr .full vs ⊢
      ∃ₛ eCap : Nat, ∃ₛ eBuf : BitVec 64, ∃ₛ tailRaw : List (BitVec 8),
        ⌜elemPtr.toNat + 24 ≤ 2 ^ 64 ∧
          vs[idx].length ≤ eCap ∧ eCap < 2 ^ 63 ∧
          eBuf ≠ 0#64 ∧ eBuf.toNat + eCap ≤ 2 ^ 64 ∧
          tailRaw.length = 24 * (vs.length - 1 - idx)⌝ ∗
        ptsToU64 elemPtr .full (BitVec.ofNat 64 eCap) ∗
        ptsToU64 (elemPtr + 8#64) .full eBuf ∗
        ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 vs[idx].length) ∗
        ptsTo (elemPtr + 24#64) .full tailRaw ∗
        (if eCap = 0 then emp
         else ptsTo eBuf .full vs[idx] ∗
           ptsToUninit (eBuf + BitVec.ofNat 64 vs[idx].length) (eCap - vs[idx].length) ∗
           block eBuf eCap) ∗
        (ptsTo elemPtr .full tailRaw -∗
          RustVecU8SliceOwn block bufPtr .full (vs.eraseIdx idx)) := by
  intro elemPtr
  rw [rustVecU8SliceOwn_split_at block .full vs hidx bufPtr (by omega)]
  have hdrop_len : (vs.drop (idx + 1)).length = vs.length - 1 - idx := by rw [List.length_drop]; omega
  have hdst_tail : elemPtr.toNat + 24 * (vs.drop (idx + 1)).length ≤ 2 ^ 64 := by
    dsimp only [elemPtr]
    rw [hdrop_len, BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hp24_eq : bufPtr + BitVec.ofNat 64 (24 * (idx + 1)) = elemPtr + 24#64 := by
    dsimp only [elemPtr]; rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have herase_eq : RustVecU8SliceOwn block bufPtr .full (vs.eraseIdx idx) =
      (RustVecU8SliceOwn block bufPtr .full (vs.take idx) ∗
        RustVecU8SliceOwn block elemPtr .full (vs.drop (idx + 1))) := by
    have htl : (vs.take idx).length = idx := List.length_take_of_le (Nat.le_of_lt hidx)
    rw [List.eraseIdx_eq_take_drop_succ,
      rustVecU8SliceOwn_append block .full (vs.take idx) (vs.drop (idx + 1)) bufPtr (by rw [htl]; omega), htl]
  have hrel := reloc_vecU8Slice block .full (vs.drop (idx + 1))
    (bufPtr + BitVec.ofNat 64 (24 * (idx + 1))) elemPtr hdst_tail
  dsimp only at hrel; rw [hp24_eq, hdrop_len] at hrel; rw [hp24_eq]
  dsimp only [RustVecU8Own]; simp only [↓reduceIte]
  ipm enter as [htake, [helem, hdrop]]
  ipm have exists tailRaw, [pure htailLen, htailMem, htailBack] consuming hdrop by hrel
  ipm have exists eCap, exists eBuf, [pure hePure, heCap, heBuf, heLen, heRest] from hyp helem
  ipm goal exists eCap, eBuf, tailRaw
  ipm goal split
  · exact ⟨hePure.1, hePure.2.1, hePure.2.2.1, hePure.2.2.2.1, hePure.2.2.2.2, htailLen⟩
  ipm goal split left [heCap]; · ipm goal exact heCap
  ipm goal split left [heBuf]; · ipm goal exact heBuf
  ipm goal split left [heLen]; · ipm goal exact heLen
  ipm goal split left [htailMem]; · ipm goal exact htailMem
  ipm goal split left [heRest]; · ipm goal exact heRest
  ipm intro hnewTail; rw [herase_eq]
  ipm goal split left [htake]; · ipm goal exact htake
  ipm goal apply hyp htailBack; ipm goal exact hnewTail

/-- Joins the `24`-byte header at `elemPtr` with `tailRaw` into a single `ptsTo` buffer. -/
theorem hdr24_join_tail (elemPtr w0 w1 w2 : BitVec 64) (tailRaw : List (BitVec 8))
    (hbnd : 24 + tailRaw.length ≤ 2 ^ 64) :
    (ptsToU64 elemPtr .full w0 ∗ ptsToU64 (elemPtr + 8#64) .full w1 ∗
      ptsToU64 (elemPtr + 16#64) .full w2 ∗ ptsTo (elemPtr + 24#64) .full tailRaw) =
    ptsTo elemPtr .full ((leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2) ++ tailRaw) := by
  dsimp only [ptsToU64]
  rw [ptsTo_append (by simp; omega), ptsTo_append (by simp), ptsTo_append (by simp)]
  simp only [AtomSep.length_leBytes64, List.length_append, Nat.reduceAdd, sepConj_assoc]

/-- Reassembles `RustVecU8SliceOwn` + updated trailing `ptsToUninit` after `memmove`. -/
theorem slice_close_after_erase (block : BitVec 64 → Nat → SepProp)
    (vs : List (List (BitVec 8))) {idx cap : Nat} (hidx : idx < vs.length) (hle : vs.length ≤ cap)
    (bufPtr : BitVec 64) (h24c : 24 * cap < 2 ^ 63) (hbnd : bufPtr.toNat + 24 * cap ≤ 2 ^ 64)
    (hdr24 tailRaw : List (BitVec 8)) (hhdr : hdr24.length = 24)
    (htail : tailRaw.length = 24 * (vs.length - 1 - idx)) :
    let elemPtr := bufPtr + BitVec.ofNat 64 (24 * idx)
    (ptsTo elemPtr .full
        (AtomSep.Pure.writeSlice (hdr24 ++ tailRaw) 0
          (AtomSep.Pure.readSlice (hdr24 ++ tailRaw) 24 tailRaw.length)) ∗
      (ptsTo elemPtr .full tailRaw -∗
        RustVecU8SliceOwn block bufPtr .full (vs.eraseIdx idx)) ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * vs.length)) (24 * (cap - vs.length))) ⊢
    |==> (RustVecU8SliceOwn block bufPtr .full (vs.eraseIdx idx) ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * (vs.eraseIdx idx).length))
        (24 * (cap - (vs.eraseIdx idx).length))) := by
  intro elemPtr
  obtain ⟨rem24, hrem24, hws⟩ := writeSlice_erase_24 (tailRaw := tailRaw) hhdr
  rw [hws, ptsTo_append (addr := elemPtr) (dq := .full) (bs1 := tailRaw) (bs2 := rem24) (by omega)]
  have herase_len : (vs.eraseIdx idx).length = vs.length - 1 := List.length_eraseIdx_of_lt hidx
  have hp_rem : elemPtr + BitVec.ofNat 64 tailRaw.length =
      bufPtr + BitVec.ofNat 64 (24 * (vs.eraseIdx idx).length) := by
    dsimp only [elemPtr]; rw [htail, herase_len, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hp_end : (bufPtr + BitVec.ofNat 64 (24 * (vs.eraseIdx idx).length)) + BitVec.ofNat 64 24 =
      bufPtr + BitVec.ofNat 64 (24 * vs.length) := by
    rw [herase_len, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hp_rem]
  ipm enter as [[htail, hrem], [hwand, huninitTail]]
  ipm have hslice from hyp hwand with [hyp htail]
  ipm update hremU consuming hrem by forget_ptsTo hrem24
  ipm update intro
  ipm goal split left [hslice]; · ipm goal exact hslice
  rw [← hp_end, show 24 * (cap - (vs.eraseIdx idx).length) = 24 + 24 * (cap - vs.length) by rw [herase_len]; omega,
    ptsToUninit_add (m := 24) (n := 24 * (cap - vs.length)) (by omega)]
  ipm frame

/-! ## 2. Shared V5 Helpers & `P090` `SessionRecord::promote_state` (`17` Instructions) -/

private def withCallFamily {α : Type} (env : Arm64EnvCtx) (sym : SymId) (cc : CallConvId)
    (mkSpec : α → ProofLib.V4.V4CallSpec SepProp) : Arm64EnvCtx :=
  { env with calls := fun s c sp => env.calls s c sp ∨ (s = sym ∧ c = cc ∧ ∃ x, sp = mkSpec x) }

private theorem extSound_withCallFamily_abiCallOk_gpr
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {flavor : AbiFlavor}
    {α : Type} {sym : SymId} {ccId : CallConvId} {nArgs nRets : Nat} {abiSpec : α → AbiSpec}
    {preFn : α → List (BitVec 64) → SepProp} {postFn : α → List (BitVec 64) → List (BitVec 64) → SepProp}
    (hPrev : Arm64ExtSound onExit ctx ext stackOf flavor)
    (hCc : ext.callConvs.lookup ccId = some (aapcs64CallConv nArgs nRets 0 0 false))
    (hStack : ∀ x, (abiSpec x).stackNeed ≤ stackOf sym)
    (hPre : ∀ x (rb : MachineRegs), preFn x (aapcs64GprVals nArgs rb) ⊢ (abiSpec x).pre rb)
    (hPost : ∀ x (rb rb' : MachineRegs), (abiSpec x).post rb rb' ⊢
      postFn x (aapcs64GprVals nArgs rb) (aapcs64GprVals nRets rb'))
    (hOk : ∀ x, AbiCallOk onExit (ext.symAddr sym) ctx (abiSpec x) flavor)
    (hA : nArgs ≤ 8 := by decide) (hR : nRets ≤ 8 := by decide) :
    Arm64ExtSound onExit ctx
      (withCallFamily ext sym ccId fun x => mkV4GprSpec ccId nArgs nRets (preFn x) (postFn x))
      stackOf flavor := by
  intro s cId c sig sp hCall hLookup hSig
  rcases hCall with hOld | ⟨rfl, rfl, x, rfl⟩
  · exact hPrev s cId c sig sp hOld hLookup hSig
  · exact arm64ExtSound_withCall_abiCallOk_gpr (arm64ExtSound_empty ext.symAddr ext.callConvs stackOf)
      hCc (hStack x) (hPre x) (hPost x) (hOk x) hA hR s cId c sig _
      (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _) hLookup hSig

private def archivePreFn (block : BitVec 64 → Nat → SepProp) (heap : Nat → Nat → SepProp)
    (recPtr : BitVec 64) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (pa sa : Nat) : List (BitVec 64) → SepProp
  | [x0] => ⌜x0 = recPtr ∧ ArchiveCurrBounded curr ∧ archiveCurrPhys curr ≤ pa ∧ archiveCurrSlots curr ≤ sa⌝ ∗
      SessionRecordRawOwn block recPtr .full prev curr ∗ heap pa sa
  | _ => ⌜False⌝

private def archivePostFn (block : BitVec 64 → Nat → SepProp) (heap : Nat → Nat → SepProp)
    (recPtr : BitVec 64) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (pa sa : Nat) : List (BitVec 64) → List (BitVec 64) → SepProp
  | _, [_] => ∃ₛ pa1 sa1 : Nat, ⌜pa - archiveCurrPhys curr ≤ pa1 ∧ sa - archiveCurrSlots curr ≤ sa1⌝ ∗
      SessionRecordRawOwn block recPtr .full (promotePrev prev curr) none ∗ heap pa1 sa1
  | _, _ => ⌜False⌝

private def memcpyPreFn (raw : List (BitVec 8)) : List (BitVec 64) → SepProp
  | [dst, src, n] => ⌜raw.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst n.toNat ∗ ptsTo src .full raw
  | _ => ⌜False⌝

private def memcpyPostFn (raw : List (BitVec 8)) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [dst, src, _], [r0] => ptsTo dst .full raw ∗ ptsTo src .full raw ∗ ⌜r0 = dst⌝
  | _, _ => ⌜False⌝

private def memmovePreFn (p : BitVec 64 × List (BitVec 8) × Nat × Nat) : List (BitVec 64) → SepProp
  | [x0, x1, x2] => ⌜x0 = p.1 + BitVec.ofNat 64 p.2.2.1 ∧ x1 = p.1 + BitVec.ofNat 64 p.2.2.2 ∧
      p.2.2.1 + x2.toNat ≤ p.2.1.length ∧ p.2.2.2 + x2.toNat ≤ p.2.1.length ∧
      x2.toNat < 2 ^ 63 ∧ p.1.toNat + p.2.1.length ≤ 2 ^ 64⌝ ∗ ptsTo p.1 .full p.2.1
  | _ => ⌜False⌝

private def memmovePostFn (p : BitVec 64 × List (BitVec 8) × Nat × Nat) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | [x0, _, x2], [r0] => ptsTo p.1 .full (AtomSep.Pure.writeSlice p.2.1 p.2.2.1
      (AtomSep.Pure.readSlice p.2.1 p.2.2.2 x2.toNat)) ∗ ⌜r0 = x0⌝
  | _, _ => ⌜False⌝

private def deallocPreFn (block : BitVec 64 → Nat → SepProp) (heap : Nat → Nat → SepProp)
    (pa sa : Nat) (p : BitVec 64 × Nat) : List (BitVec 64) → SepProp
  | [x0, _, _] => ⌜x0 = p.1 ∧ p.1 ≠ 0#64⌝ ∗ ptsToUninit p.1 p.2 ∗ block p.1 p.2 ∗ heap pa sa
  | _ => ⌜False⌝

private def deallocPostFn (heap : Nat → Nat → SepProp) (pa sa : Nat) (_ : BitVec 64 × Nat) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | _, _ => heap pa sa

private def promotePostFn (block : BitVec 64 → Nat → SepProp) (heap : Nat → Nat → SepProp)
    (recPtr srcStatePtr : BitVec 64) (prevOut : List (List (BitVec 8)))
    (newSd : ProtoSessionData) (pa sa pn sn : Nat) : List (BitVec 64) → List (BitVec 64) → SepProp
  | _, _ => ∃ₛ pa' sa' : Nat, ⌜pa - pn ≤ pa' ∧ sa - sn ≤ sa'⌝ ∗
      SessionRecordRawOwn block recPtr .full prevOut (some newSd) ∗
      ptsToUninit srcStatePtr 344 ∗ heap pa' sa'

/-- Shared `Arm64ExtSound` builder for `archive_current_state_inner` + `memcpy` family. -/
private theorem extSound_archive_memcpy {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (codecs : ProtocolSessionRecordCodecs onExit pl ctx m)
    (hmemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (recPtr : BitVec 64) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (pa sa : Nat) (hrec_nz : recPtr ≠ 0#64) (hrec_al : recPtr.toNat % 8 = 0)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (symAddr : SymId → BitVec 64) (ccTable : CallConvTable Arm64Loc)
    (stackOf : SymId → Nat) (symArch ccArch symMc ccMc : Nat)
    (hAddrArch : symAddr symArch = pl.atomAddr rNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord27archive_current_state_innerAtomId)
    (hAddrMc : symAddr symMc = pl.symAddr "memcpy")
    (hCcArch : ccTable.lookup ccArch = some (aapcs64CallConv 1 1 0 0 false))
    (hCcMc : ccTable.lookup ccMc = some (aapcs64CallConv 3 1 0 0 false))
    (hStArch : archiveStackNeed m ≤ stackOf symArch) :
    Arm64ExtSound onExit ctx
      (withCallFamily
        (ProofLib.Arm64.V5.Arm64EnvCtx.withCall (Arm64EnvCtx.empty symAddr ccTable) symArch ccArch
          (mkV4GprSpec ccArch 1 1 (archivePreFn m.Block m.Heap recPtr prev curr pa sa)
            (archivePostFn m.Block m.Heap recPtr prev curr pa sa)))
        symMc ccMc fun raw => mkV4GprSpec ccMc 3 1 (memcpyPreFn raw) (memcpyPostFn raw))
      stackOf .sysv := by
  have h0 := arm64ExtSound_withCall_abiCallOk_gpr (nArgs := 1) (nRets := 1)
    (abiSpec := archiveCurrentStateInnerSpec m recPtr prev curr pa sa)
    (preFn := archivePreFn m.Block m.Heap recPtr prev curr pa sa)
    (postFn := archivePostFn m.Block m.Heap recPtr prev curr pa sa)
    (arm64ExtSound_empty symAddr ccTable stackOf) hCcArch hStArch
    (fun rb => by simp only [aapcs64GprVals, archivePreFn, archiveCurrentStateInnerSpec]; exact Entails.rfl)
    (fun rb rb' => by
      simp only [aapcs64GprVals, archivePostFn, archiveCurrentStateInnerSpec]
      ipm enter as exists pa1, exists sa1, [pure h, hr, hh]
      ipm goal exists pa1, sa1; ipm goal split; · exact ⟨h.2.1, h.2.2⟩
      ipm frame)
    (by dsimp only [Arm64EnvCtx.empty]; rw [hAddrArch]
        exact archive_current_state_inner_atom_ok m codecs hmemmove recPtr prev curr pa sa
          hrec_nz hrec_al hpl halloc hsess hrt hm)
  exact extSound_withCallFamily_abiCallOk_gpr (nArgs := 3) (nRets := 1)
    (abiSpec := fun raw => memcpyUninitSpec .full raw) h0 hCcMc (fun _ => Nat.zero_le _)
    (fun _ rb => by simp only [aapcs64GprVals, memcpyPreFn, memcpyUninitSpec]; exact Entails.rfl)
    (fun _ rb rb' => by simp only [aapcs64GprVals, memcpyPostFn, memcpyUninitSpec]; exact Entails.rfl)
    (fun raw => by
      rw [Arm64EnvCtx.withCall_symAddr]; dsimp only [Arm64EnvCtx.empty]; rw [hAddrMc]
      exact memcpy_in_rt .full raw hpl hrt)

/-- Shared `memcpy` tail-call step for both `promote_state` (B2) and `promote_old_session` (B6). -/
private theorem promote_tail_memcpy {onExit : ProcessOutcome → Prop}
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {blkId : BlockId} {jump : BlockId → List Val → SepProp}
    {post : List Val → SepProp} {symMc : SymId} {ccMc : CallConvId}
    {argVars : List VarId} {env : List Val}
    (block : BitVec 64 → Nat → SepProp) (heap : Nat → Nat → SepProp)
    (recPtr srcStatePtr : BitVec 64) (prevOut : List (List (BitVec 8)))
    (newSd : ProtoSessionData) (tail336 : List (BitVec 8))
    (pa1 sa1 physAvail slotsAvail physNeed slotsNeed : Nat)
    (hrec368 : recPtr.toNat + 368 ≤ 2 ^ 64) (hrec24_344 : (recPtr + 24#64).toNat + 344 ≤ 2 ^ 64)
    (htail336 : tail336.length = 336) (hpa : physAvail - physNeed ≤ pa1) (hsa : slotsAvail - slotsNeed ≤ sa1)
    (hNoMc : P.fns symMc = none)
    (hExtMc : ∀ raw, ext.calls symMc ccMc (mkV4GprSpec ccMc 3 1 (memcpyPreFn raw) (memcpyPostFn raw)))
    (hArgs : envGetList env argVars =
      [Val.int .w64 (recPtr + 24#64), Val.int .w64 srcStatePtr, Val.int .w64 344#64])
    {xs : List (BitVec 64)} :
    (□ emp ∗ (((heap pa1 sa1 ∗ SessionStructureOwn block srcStatePtr .full newSd) ∗
        RustVecVecU8Own block recPtr .full prevOut) ∗
        ptsTo (recPtr + 24#64) .full (leBytes64 vecNoneNicheWord)) ∗
        ptsTo (recPtr + 24#64 + 8#64) .full tail336) ⊢
    wpTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext blkId jump post
      (fun rets => |==> (emp ∗ matchGprList 1 rets
        (promotePostFn block heap recPtr srcStatePtr prevOut newSd physAvail slotsAvail physNeed slotsNeed xs)))
      (.tailCall symMc ccMc argVars) env := by
  ipm enter as [_, [[[[hheap, hsrc], hprevVec], htag], htailMem]]
  ipm have [pure hsrc344, hsrc] consuming hsrc by
    (show SessionStructureOwn block srcStatePtr .full newSd ⊢
        ⌜srcStatePtr.toNat + 344 ≤ 2 ^ 64⌝ ∗ SessionStructureOwn block srcStatePtr .full newSd by
      dsimp only [SessionStructureOwn]; ipm enter as [pure h, r]
      ipm goal split; · exact h
      ipm goal split; · exact h
      ipm goal exact r)
  ipm have exists raw, [pure hraw344, hsrcRaw, hrelocBack] consuming hsrc by
    reloc_sessionStructure block .full newSd srcStatePtr (recPtr + 24#64) hrec24_344
  ipm exit
  refine wpProgTerm_tailCall_ext_gpr1_bupd (xs := [recPtr + 24#64, srcStatePtr, 344#64]) hNoMc
    (hExtMc raw) hArgs rfl
    (F := (ptsTo (recPtr + 24#64) .full raw -∗ SessionStructureOwn block (recPtr + 24#64) .full newSd) ∗
      RustVecVecU8Own block recPtr .full prevOut ∗ heap pa1 sa1) ?_ ?_
  · dsimp only [memcpyPreFn]
    ipm enter as [_, [[[[[hheap, hprevVec], htag], htailMem], hsrcRaw], hrelocBack]]
    ipm update htagU consuming htag by forget_ptsTo (AtomSep.length_leBytes64 vecNoneNicheWord)
    ipm update htailU consuming htailMem by forget_ptsTo htail336
    ipm have hdstU consuming [htagU, htailU] by
      Entails.of_eq (ptsToUninit_add (addr := recPtr + 24#64) (m := 8) (n := 336) (by omega)).symm
    ipm update intro
    ipm goal split right [hrelocBack, hprevVec, hheap]; swap; · ipm frame
    ipm goal split; · exact ⟨by change raw.length = 344; exact hraw344, by bv_omega, by bv_omega⟩
    change AtomSep.IPM.EnvsEntails _ _ (ptsToUninit (recPtr + 24#64) 344 ∗ ptsTo srcStatePtr .full raw)
    ipm frame
  · intro _rv
    dsimp only [memcpyPostFn, matchGprList, promotePostFn]; rw [AtomSep.emp_sepConj]
    ipm enter as [[hdstRaw, [hsrcRaw, _]], [hrelocBack, [hprevVec, hheap]]]
    ipm have hnewCurr from hyp hrelocBack with [hyp hdstRaw]
    ipm update hsrcU consuming hsrcRaw by forget_ptsTo hraw344
    ipm update intro
    ipm goal exists pa1, sa1; ipm goal split; · exact ⟨hpa, hsa⟩
    ipm goal split right [hsrcU, hheap]; swap; · ipm frame
    dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
    ipm goal split; · exact hrec368
    ipm frame

/-- `SessionRecord::promote_state(recPtr @ x0, srcStatePtr @ x1)` (`rfl`-identical to
`Cli.ExtDepsProtocol2.sessionRecordPromoteStateSpec`). -/
@[expose] def sessionRecordPromoteStateSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (promotePrev : List (List (BitVec 8)) → Option ProtoSessionData → List (List (BitVec 8)))
    (recPtr srcStatePtr : BitVec 64)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (newSd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = recPtr ∧ rb.x1 = srcStatePtr ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    SessionRecordRawOwn block recPtr .full prev curr ∗
    SessionStructureOwn block srcStatePtr .full newSd ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      SessionRecordRawOwn block recPtr .full (promotePrev prev curr) (some newSd) ∗
      ptsToUninit srcStatePtr 344 ∗
      heap pa sa

#derive_abi_frames sessionRecordPromoteStateSpec

section PromoteStateExports
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
  (codecs : ProtocolSessionRecordCodecs onExit pl ctx m)
  (hmemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
    AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
  (recPtr srcStatePtr : BitVec 64)
  (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (newSd : ProtoSessionData)
  (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
  (hrec_nz : recPtr ≠ 0#64) (hrec_al : recPtr.toNat % 8 = 0)
  (hbnd_curr : ArchiveCurrBounded curr)
  (hpn : archiveCurrPhys curr ≤ physNeed) (hsl : archiveCurrSlots curr ≤ slotsNeed)
  (hsn : 32 + archiveStackNeed m ≤ stackNeed)
  (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
  (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
  (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
include codecs hmemmove hrec_nz hrec_al hbnd_curr hpn hsl hsn hpl halloc hsess hrt hm

theorem session_record_promote_state_atom_ok :
    AbiCallOk onExit (pl.atomAddr promoteStateAtom.id) ctx
      (sessionRecordPromoteStateSpec m.Heap m.Block promotePrev recPtr srcStatePtr
        prev curr newSd physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded promoteStateAtom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded promoteStateAtom pl :=
    Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers _))
  let symAddr : SymId → BitVec 64 := fun
    | 0 => pl.atomAddr rNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord27archive_current_state_innerAtomId
    | 1 => pl.atomAddr rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureEBGAtomId
    | 2 => pl.symAddr "memcpy"
    | 10 => pl.atomAddr promoteStateAtom.id
    | _ => 0#64
  let stackOf : SymId → Nat := fun
    | 0 => archiveStackNeed m
    | 10 => 32 + archiveStackNeed m
    | _ => 0
  let ext0 := ProofLib.Arm64.V5.Arm64EnvCtx.withCall
    (Arm64EnvCtx.empty symAddr protoRecPromoteState_ccTable) 0 1
    (mkV4GprSpec 1 1 1 (archivePreFn m.Block m.Heap recPtr prev curr physAvail slotsAvail)
      (archivePostFn m.Block m.Heap recPtr prev curr physAvail slotsAvail))
  let ext := withCallFamily ext0 2 3 fun raw =>
    mkV4GprSpec 3 3 1 (memcpyPreFn raw) (memcpyPostFn raw)
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    extSound_archive_memcpy m codecs hmemmove recPtr prev curr physAvail slotsAvail
      hrec_nz hrec_al hpl halloc hsess hrt hm symAddr protoRecPromoteState_ccTable stackOf
      0 1 2 3 rfl rfl rfl rfl (Nat.le_refl _)
  let P : MidProg := MidProg.add MidProg.empty 10
    { fn := protoRecPromoteState_l2, cc := 0,
      abPred := FrameChunksAbLayout 32 protoRecPromoteState_hints.chunks }
  have hLinked : ProofLib.Arm64.V5.Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl ?_
    intro envCtx _ _ _ hEnvCalls
    refine protoRecPromoteState_lowerSoundWith onExit pl ctx envCtx
      (archiveStackNeed m) (fun d => stackOf d.sym) hcode hven ?_ ?_
    · intro d hd
      simp only [protoRecPromoteState_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> simp only [stackOf] <;> omega
    · intro desc calleeCc sig spec hmem hcc hsig hcall
      have h1 : pl.isUndefWeakTarget desc.target = false ∧
          pl.resolveTarget desc.target desc.addend = ext.symAddr desc.sym ∧
          desc.flavor = .sysv := by
        simp only [protoRecPromoteState_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl <;>
          refine ⟨rfl, ?_, rfl⟩ <;>
          simp [LinkPlacement.resolveTarget_zero, LinkPlacement.targetBase, ext, ext0, withCallFamily,
            ProofLib.Arm64.V5.Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symAddr]
      refine ⟨h1.1, ?_⟩
      rw [h1.2.1]; rw [h1.2.2] at hsig
      exact hEnvCalls desc.sym desc.ccId calleeCc sig spec hcc hsig hcall
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 10) (ccId := 0) (nArgs := 2) (nRets := 1)
    hLinked rfl hsn
    (fun | [x0, x1] => ⌜x0 = recPtr ∧ x1 = srcStatePtr ∧ physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
            SessionRecordRawOwn m.Block recPtr .full prev curr ∗
            SessionStructureOwn m.Block srcStatePtr .full newSd ∗ m.Heap physAvail slotsAvail
         | _ => ⌜False⌝)
    (promotePostFn m.Block m.Heap recPtr srcStatePtr (promotePrev prev curr) newSd physAvail slotsAvail physNeed slotsNeed)
    (fun rb => by simp only [aapcs64GprVals, sessionRecordPromoteStateSpec]; exact Entails.rfl)
    (fun rb rb' => by simp only [sessionRecordPromoteStateSpec, promotePostFn]; exact Entails.rfl)
    ?_
  intro xs hlen
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> simp at hlen
  ipm enter as [_, [pure hpure, hrec, hsrc, hheap]]
  obtain ⟨rfl, rfl, hpa_in, hsa_in⟩ := hpure
  ipm exit
  refine wpProgCall_enter (A := ProofLib.Arm64.V4.arm64V4Arch) rfl rfl fun ab _ => ?_
  have halloc0 : protoRecPromoteState_l2.allocas = [] :=
    (ProofLib.V4.L2.raiseFn_meta .erased _ _).2.2
  dsimp only [List.map]; rw [halloc0]
  dsimp only [ProofLib.Core.V5.midAllocaRes, ProofLib.Core.V5.midAllocaResAux]
  refine Entails.trans (Entails.of_eq (AtomSep.sepConj_emp _)) ?_
  prog_enter
  prog_steps_block
  refine wpProgOps_call_ext_gpr1 (xs := [a0]) rfl (Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)) rfl rfl
    (F := SessionStructureOwn m.Block a1 .full newSd) ?_ ?_
  · dsimp only [archivePreFn]
    ipm enter as [_, [[hrec, hsrc], hheap]]
    ipm goal split right [hsrc]; swap; · ipm goal exact hsrc
    ipm goal split; · exact ⟨rfl, hbnd_curr, by omega, by omega⟩
    ipm frame
  intro _archRet
  dsimp only [archivePostFn]
  ipm enter as [exists pa1, exists sa1, [pure harchOut, hrec, hheap], hsrc]
  obtain ⟨hpa1, hsa1⟩ := harchOut
  ipm ctx unfold [SessionRecordRawOwn, OptSessionStructureOwn, ptsToU64]
  ipm have [pure hrec368, hprevVec, exists tail336, [pure htailPure, htag, htailMem]] from hyp hrec
  obtain ⟨hrec24_344, htail336⟩ := htailPure
  ipm exit
  prog_steps_block
  prog_branch_true by decide
  prog_steps_block
  exact promote_tail_memcpy m.Block m.Heap a0 a1 (promotePrev prev curr) newSd tail336
    pa1 sa1 physAvail slotsAvail physNeed slotsNeed hrec368 hrec24_344 htail336
    (by omega) (by omega) rfl (fun raw => Or.inr ⟨rfl, rfl, raw, rfl⟩) rfl

theorem session_record_promote_state_sym_ok :
    AbiCallOk onExit (pl.symAddr sessionRecordPromoteStateSym) ctx
      (sessionRecordPromoteStateSpec m.Heap m.Block promotePrev recPtr srcStatePtr
        prev curr newSd physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  unfold sessionRecordPromoteStateSym; rw [hpl.sym_30]
  exact session_record_promote_state_atom_ok m codecs hmemmove recPtr srcStatePtr
    prev curr newSd physAvail slotsAvail physNeed slotsNeed stackNeed
    hrec_nz hrec_al hbnd_curr hpn hsl hsn hpl halloc hsess hrt hm

end PromoteStateExports

/-! ## 3. `P075` `SessionRecord::promote_old_session` (`50` Instructions) -/

/-- `SessionRecord::promote_old_session(recPtr @ x0, idx @ x1, srcStatePtr @ x2)` (`rfl`-identical
to the canonical 3-arg `Cli.ExtDepsProtocol2.sessionRecordPromoteOldSessionSpec`). -/
@[expose] def sessionRecordPromoteOldSessionSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (promoteOldPrev : List (List (BitVec 8)) → Option ProtoSessionData → Nat → List (List (BitVec 8)))
    (recPtr srcStatePtr : BitVec 64)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (idx : Nat) (newSd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = recPtr ∧ rb.x1 = BitVec.ofNat 64 idx ∧ rb.x2 = srcStatePtr ∧
      idx < prev.length ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    SessionRecordRawOwn block recPtr .full prev curr ∗
    SessionStructureOwn block srcStatePtr .full newSd ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      SessionRecordRawOwn block recPtr .full (promoteOldPrev prev curr idx) (some newSd) ∗
      ptsToUninit srcStatePtr 344 ∗
      heap pa sa

#derive_abi_frames sessionRecordPromoteOldSessionSpec

private abbrev oldWpBlk (onExit : ProcessOutcome → Prop) (P : MidProg) (ext : Arm64EnvCtx)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp) (blk : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased ext { tlsBase := 0#64 } protoRecPromoteOld_l2 ab post post (fun o _ => onExit o) blk args

private abbrev oldWpFn (onExit : ProcessOutcome → Prop) (P : MidProg) (ext : Arm64EnvCtx)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp) (args : List Val) : SepProp :=
  wpFnTerm (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased ext { tlsBase := 0#64 } protoRecPromoteOld_l2 ab post post (fun o _ => onExit o) args

/-- V5 proof for Block 4..6 of `promote_old_session` (`archive_current_state_inner` -> `memcpy`). -/
private theorem promote_old_b4 {onExit : ProcessOutcome → Prop}
    {P : MidProg} {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (block : BitVec 64 → Nat → SepProp) (heap : Nat → Nat → SepProp)
    (recPtr srcStatePtr : BitVec 64) (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) (idx : Nat) (newSd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed : Nat) (hbnd_curr : ArchiveCurrBounded curr)
    (hpn : archiveCurrPhys curr ≤ physNeed) (hsl : archiveCurrSlots curr ≤ slotsNeed)
    (hpa_in : physNeed ≤ physAvail) (hsa_in : slotsNeed ≤ slotsAvail)
    (hNoArch : P.fns 2 = none)
    (hExtArch : ext.calls 2 3 (mkV4GprSpec 3 1 1
      (archivePreFn block heap recPtr (prev.eraseIdx idx) curr physAvail slotsAvail)
      (archivePostFn block heap recPtr (prev.eraseIdx idx) curr physAvail slotsAvail)))
    (hNoMc : P.fns 4 = none)
    (hExtMc : ∀ raw, ext.calls 4 1 (mkV4GprSpec 1 3 1 (memcpyPreFn raw) (memcpyPostFn raw)))
    {xs : List (BitVec 64)} :
    ((|==> SessionRecordRawOwn block recPtr .full (prev.eraseIdx idx) curr) ∗
      SessionStructureOwn block srcStatePtr .full newSd ∗ heap physAvail slotsAvail) ⊢
    oldWpBlk onExit P ext ab
      (fun rets => |==> (emp ∗ matchGprList 1 rets
        (promotePostFn block heap recPtr srcStatePtr (promoteOldPrev prev curr idx) newSd
          physAvail slotsAvail physNeed slotsNeed xs)))
      4 [.int .w64 recPtr, .int .w64 srcStatePtr] := by
  prog_enter; prog_steps_block
  refine wpProgOps_call_ext_gpr1_bupd (xs := [recPtr]) hNoArch hExtArch rfl rfl
    (F := SessionStructureOwn block srcStatePtr .full newSd) ?_ ?_
  · dsimp only [archivePreFn]
    ipm enter as [hrecMod, [hsrc, hheap]]
    ipm update hrec from hyp hrecMod; ipm update intro
    ipm goal split right [hsrc]; swap; · ipm goal exact hsrc
    ipm goal split; · exact ⟨rfl, hbnd_curr, by omega, by omega⟩
    ipm frame
  intro _archRet; dsimp only [archivePostFn]
  ipm enter as [exists pa1, exists sa1, [pure harchOut, hrec, hheap], hsrc]
  obtain ⟨hpa1, hsa1⟩ := harchOut
  ipm ctx unfold [SessionRecordRawOwn, OptSessionStructureOwn, ptsToU64]
  ipm have [pure hrec368, hprevVec, exists tail336, [pure htailPure, htag, htailMem]] from hyp hrec
  obtain ⟨hrec24_344, htail336⟩ := htailPure; ipm exit
  prog_steps_block
  prog_branch_true by decide
  prog_steps_block
  exact promote_tail_memcpy block heap recPtr srcStatePtr (promoteOldPrev prev curr idx) newSd tail336
    pa1 sa1 physAvail slotsAvail physNeed slotsNeed hrec368 hrec24_344 htail336
    (by omega) (by omega) hNoMc hExtMc rfl

/-- V5 proof for Block 2..3 of `promote_old_session` (`eCap ≠ 0` dealloc -> Block 4). -/
private theorem promote_old_b2 {onExit : ProcessOutcome → Prop}
    {P : MidProg} {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    (block : BitVec 64 → Nat → SepProp) (heap : Nat → Nat → SepProp)
    (recPtr srcStatePtr eBuf : BitVec 64) (bs : List (BitVec 8)) (eCap physAvail slotsAvail : Nat)
    (heLe : bs.length ≤ eCap) (he63 : eCap < 2 ^ 63) (heNe : eBuf ≠ 0#64)
    (R : SepProp) (hNoDealloc : P.fns 1 = none)
    (hExtDealloc : ext.calls 1 2 (mkV4GprSpec 2 3 0
      (deallocPreFn block heap physAvail slotsAvail (eBuf, eCap))
      (deallocPostFn heap physAvail slotsAvail (eBuf, eCap))))
    (hb4 : (heap physAvail slotsAvail ∗ R) ⊢ oldWpBlk onExit P ext ab post 4 [.int .w64 recPtr, .int .w64 srcStatePtr]) :
    ((ptsTo eBuf .full bs ∗ ptsToUninit (eBuf + BitVec.ofNat 64 bs.length) (eCap - bs.length) ∗
        block eBuf eCap) ∗ heap physAvail slotsAvail ∗ R) ⊢
    oldWpBlk onExit P ext ab post 2
      [.int .w64 recPtr, .int .w64 srcStatePtr, .int .w64 (BitVec.ofNat 64 eCap), .int .w64 eBuf] := by
  prog_enter; prog_steps_block
  prog_branch_false by exact ofNat64_add_one_ne_zero he63
  prog_steps_block
  refine wpProgOps_call_ext_gpr0_bupd (xs := [eBuf, BitVec.ofNat 64 eCap, 1#64]) hNoDealloc hExtDealloc rfl rfl
    (F := R) ?_ ?_
  · dsimp only [deallocPreFn]
    ipm enter as [[heBs, [heUninit, heBlk]], [hheap, hR]]
    ipm update hbsU consuming heBs by ptsTo_uninit_of_full eBuf bs
    ipm update intro
    ipm goal split right [hR]; swap; · ipm goal exact hR
    ipm goal split; · exact ⟨rfl, heNe⟩
    rw [show eCap = bs.length + (eCap - bs.length) by omega,
      ptsToUninit_add (addr := eBuf) (m := bs.length) (n := eCap - bs.length) (by omega)]
    ipm frame
  dsimp only [deallocPostFn]; exact hb4

/-- Structural V5 proof for Block 0..1 of `promote_old_session` with untouched resources in `R0`. -/
private theorem promote_old_b0_b1 {onExit : ProcessOutcome → Prop}
    {P : MidProg} {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    (recPtr srcStatePtr bufPtr eBuf : BitVec 64)
    (prevLen idx eCap elemLen : Nat) (tailRaw : List (BitVec 8))
    (hidx : idx < prevLen) (h24l : 24 * prevLen < 2 ^ 63) (hbnd : bufPtr.toNat + 24 * prevLen ≤ 2 ^ 64)
    (he63 : eCap < 2 ^ 63) (htail_len : tailRaw.length = 24 * (prevLen - 1 - idx))
    (R0 : SepProp) (hNoMm : P.fns 0 = none)
    (hExtMm : ∀ p, ext.calls 0 1 (mkV4GprSpec 1 3 1 (memmovePreFn p) (memmovePostFn p)))
    (hAfter :
      let elemPtr := bufPtr + BitVec.ofNat 64 (24 * idx)
      let hdr24 := leBytes64 (BitVec.ofNat 64 eCap) ++ leBytes64 eBuf ++ leBytes64 (BitVec.ofNat 64 elemLen)
      let postMem :=
        ptsTo (recPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 (prevLen - 1))) ∗
        ptsTo elemPtr .full (AtomSep.Pure.writeSlice (hdr24 ++ tailRaw) 0
          (AtomSep.Pure.readSlice (hdr24 ++ tailRaw) 24 tailRaw.length)) ∗
        ptsTo (recPtr + 8#64) .full (leBytes64 bufPtr) ∗ R0
      (eCap = 0 → postMem ⊢ oldWpBlk onExit P ext ab post 4 [.int .w64 recPtr, .int .w64 srcStatePtr]) ∧
      (eCap ≠ 0 → postMem ⊢ oldWpBlk onExit P ext ab post 2
        [.int .w64 recPtr, .int .w64 srcStatePtr, .int .w64 (BitVec.ofNat 64 eCap), .int .w64 eBuf])) :
    (let elemPtr := bufPtr + BitVec.ofNat 64 (24 * idx);
     ptsTo (recPtr + 8#64) .full (leBytes64 bufPtr) ∗
     ptsTo (recPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 prevLen)) ∗
     ptsTo elemPtr .full (leBytes64 (BitVec.ofNat 64 eCap)) ∗
     ptsTo (elemPtr + 8#64) .full (leBytes64 eBuf) ∗
     ptsTo (elemPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 elemLen)) ∗
     ptsTo (elemPtr + 24#64) .full tailRaw ∗ R0) ⊢
    oldWpFn onExit P ext ab post [.int .w64 recPtr, .int .w64 (BitVec.ofNat 64 idx), .int .w64 srcStatePtr] := by
  dsimp only at hAfter ⊢
  let hdr24 := leBytes64 (BitVec.ofNat 64 eCap) ++ leBytes64 eBuf ++ leBytes64 (BitVec.ofNat 64 elemLen)
  have hhdr_len : hdr24.length = 24 := by simp [hdr24]
  have hshl := mul24_shl_eq (n := prevLen - 1 - idx) (by omega)
  prog_enter; prog_steps_block
  prog_branch_false by simp [BitVec.ule, BitVec.toNat_ofNat]; omega
  prog_steps_block
  rw [show bufPtr + BitVec.ofNat 64 idx * 24#64 = bufPtr + BitVec.ofNat 64 (24 * idx) by bv_omega]
  generalize helemEq : bufPtr + BitVec.ofNat 64 (24 * idx) = elemPtr at hAfter ⊢
  have hjoin := hdr24_join_tail elemPtr (BitVec.ofNat 64 eCap) eBuf (BitVec.ofNat 64 elemLen) tailRaw (by omega)
  dsimp only [ptsToU64] at hjoin; rw [add_mvn_eq_sub (by omega) hidx]
  refine wpProgOps_call_ext_gpr1
    (xs := [elemPtr, elemPtr + 24#64,
      ((BitVec.ofNat 64 (prevLen - 1 - idx)) + (BitVec.ofNat 64 (prevLen - 1 - idx) <<< 1)) <<< 3])
    hNoMm (hExtMm (elemPtr, hdr24 ++ tailRaw, 0, 24)) rfl rfl
    (F := ptsTo (recPtr + 8#64) .full (leBytes64 bufPtr) ∗
      ptsTo (recPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 prevLen)) ∗ R0) ?_ ?_
  · dsimp only [memmovePreFn]
    ipm enter as [hbuf, [hlen, [heCap, [heBuf, [heLen, [htailRaw, hR0]]]]]]
    ipm have hbufAll consuming [heCap, heBuf, heLen, htailRaw] by Entails.of_eq hjoin
    ipm goal split left [hbufAll]
    · ipm goal split
      · rw [hshl, List.length_append, hhdr_len, htail_len]
        exact ⟨(BitVec.add_zero _).symm, rfl, by omega, by omega, by omega, by rw [← helemEq]; bv_omega⟩
      ipm goal exact hbufAll
    ipm frame
  intro _mmRet; dsimp only [memmovePostFn]; rw [hshl, ← htail_len]
  prog_steps_block; rw [ofNat64_sub_one (by omega) (by omega)]
  split
  case isTrue he0 =>
    ipm enter as [hlen, [[hbufMoved, _], [hbuf, hR0]]]
    ipm goal apply by hAfter.1 ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mp he0)); ipm frame
  case isFalse he0 =>
    ipm enter as [hlen, [[hbufMoved, _], [hbuf, hR0]]]
    ipm goal apply by hAfter.2 (fun h0 => by subst h0; simp at he0); ipm frame

section PromoteOldExports
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
  (codecs : ProtocolSessionRecordCodecs onExit pl ctx m)
  (hmemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
    AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
  (recPtr srcStatePtr : BitVec 64)
  (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
  (idx : Nat) (newSd : ProtoSessionData)
  (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
  (hrec_nz : recPtr ≠ 0#64) (hrec_al : recPtr.toNat % 8 = 0)
  (hbnd_curr : ArchiveCurrBounded curr)
  (hpn : archiveCurrPhys curr ≤ physNeed) (hsl : archiveCurrSlots curr ≤ slotsNeed)
  (hsn : 64 + archiveStackNeed m ≤ stackNeed)
  (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
  (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
  (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
include codecs hmemmove hrec_nz hrec_al hbnd_curr hpn hsl hsn hpl halloc hsess hrt hm

theorem session_record_promote_old_session_atom_ok :
    AbiCallOk onExit (pl.atomAddr promoteOldSessionAtom.id) ctx
      (sessionRecordPromoteOldSessionSpec m.Heap m.Block promoteOldPrev recPtr srcStatePtr
        prev curr idx newSd physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded promoteOldSessionAtom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded promoteOldSessionAtom pl :=
    Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers _))
  have hst_free : m.freeStackNeed ≤ archiveStackNeed m :=
    Nat.le_trans (by omega : m.freeStackNeed ≤ 128 + m.freeStackNeed)
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_left _ 464)))
  let symAddr : SymId → BitVec 64 := fun
    | 0 => pl.symAddr "memmove"
    | 1 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc"
    | 2 => pl.atomAddr rNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord27archive_current_state_innerAtomId
    | 3 => pl.atomAddr rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureEBGAtomId
    | 4 => pl.symAddr "memcpy"
    | 10 => pl.atomAddr promoteOldSessionAtom.id
    | _ => 0#64
  let stackOf : SymId → Nat := fun | 1 => m.freeStackNeed | 2 => archiveStackNeed m | 10 => 64 + archiveStackNeed m | _ => 0
  let ext0 := ProofLib.Arm64.V5.Arm64EnvCtx.withCall (Arm64EnvCtx.empty symAddr protoRecPromoteOld_ccTable) 2 3
    (mkV4GprSpec 3 1 1 (archivePreFn m.Block m.Heap recPtr (prev.eraseIdx idx) curr physAvail slotsAvail)
      (archivePostFn m.Block m.Heap recPtr (prev.eraseIdx idx) curr physAvail slotsAvail))
  let ext1 := withCallFamily ext0 4 1 fun raw => mkV4GprSpec 1 3 1 (memcpyPreFn raw) (memcpyPostFn raw)
  let ext2 := withCallFamily ext1 0 1 fun p => mkV4GprSpec 1 3 1 (memmovePreFn p) (memmovePostFn p)
  let ext := withCallFamily ext2 1 2 fun p =>
    mkV4GprSpec 2 3 0 (deallocPreFn m.Block m.Heap physAvail slotsAvail p) (deallocPostFn m.Heap physAvail slotsAvail p)
  have hExt1 : Arm64ExtSound onExit ctx ext1 stackOf .sysv :=
    extSound_archive_memcpy m codecs hmemmove recPtr (prev.eraseIdx idx) curr physAvail slotsAvail
      hrec_nz hrec_al hpl halloc hsess hrt hm symAddr protoRecPromoteOld_ccTable stackOf 2 3 4 1 rfl rfl rfl rfl (Nat.le_refl _)
  have hExt2 : Arm64ExtSound onExit ctx ext2 stackOf .sysv :=
    extSound_withCallFamily_abiCallOk_gpr (nArgs := 3) (nRets := 1) hExt1 rfl (fun _ => Nat.le_refl _)
      (fun _ rb => by simp only [aapcs64GprVals, memmovePreFn, memmoveInBufSpec]; exact Entails.rfl)
      (fun _ rb rb' => by simp only [aapcs64GprVals, memmovePostFn, memmoveInBufSpec]; exact Entails.rfl)
      (fun p => hmemmove p.1 p.2.1 p.2.2.1 p.2.2.2)
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    extSound_withCallFamily_abiCallOk_gpr (nArgs := 3) (nRets := 0) hExt2 rfl (fun _ => Nat.le_refl _)
      (fun _ rb => by simp only [aapcs64GprVals, deallocPreFn, freeBlockNoRefundSpec]; exact Entails.rfl)
      (fun _ rb rb' => by simp only [deallocPostFn, freeBlockNoRefundSpec]; exact Entails.rfl)
      (fun p => dealloc_no_refund_in_runtime_ctx m p.1 p.2 physAvail slotsAvail hpl hrt hm)
  let P : MidProg := MidProg.add MidProg.empty 10
    { fn := protoRecPromoteOld_l2, cc := 0, abPred := FrameChunksAbLayout 64 protoRecPromoteOld_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl ?_
    intro envCtx _ _ _ hEnvCalls
    refine protoRecPromoteOld_lowerSoundWith onExit pl ctx envCtx (archiveStackNeed m) (fun d => stackOf d.sym) hcode hven ?_ ?_
    · intro d hd
      simp only [protoRecPromoteOld_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl <;> simp only [stackOf] <;> omega
    · intro desc calleeCc sig spec hmem hcc hsig hcall
      have h1 : pl.isUndefWeakTarget desc.target = false ∧
          pl.resolveTarget desc.target desc.addend = ext.symAddr desc.sym ∧ desc.flavor = .sysv := by
        simp only [protoRecPromoteOld_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl <;>
          refine ⟨rfl, ?_, rfl⟩ <;>
          simp [LinkPlacement.resolveTarget_zero, LinkPlacement.targetBase, ext, ext2, ext1, ext0, withCallFamily,
            ProofLib.Arm64.V5.Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symAddr]
      refine ⟨h1.1, ?_⟩; rw [h1.2.1]; rw [h1.2.2] at hsig
      exact hEnvCalls desc.sym desc.ccId calleeCc sig spec hcc hsig hcall
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 10) (ccId := 0) (nArgs := 3) (nRets := 1)
    hLinked rfl hsn
    (fun | [x0, x1, x2] => ⌜x0 = recPtr ∧ x1 = BitVec.ofNat 64 idx ∧ x2 = srcStatePtr ∧
            idx < prev.length ∧ physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
            SessionRecordRawOwn m.Block recPtr .full prev curr ∗
            SessionStructureOwn m.Block srcStatePtr .full newSd ∗ m.Heap physAvail slotsAvail
         | _ => ⌜False⌝)
    (promotePostFn m.Block m.Heap recPtr srcStatePtr (promoteOldPrev prev curr idx) newSd physAvail slotsAvail physNeed slotsNeed)
    (fun rb => by simp only [aapcs64GprVals, sessionRecordPromoteOldSessionSpec]; exact Entails.rfl)
    (fun rb rb' => by simp only [sessionRecordPromoteOldSessionSpec, promotePostFn]; exact Entails.rfl) ?_
  intro xs hlen
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;> simp at hlen
  ipm enter as [_, [pure hpure, hrec, hsrc, hheap]]
  obtain ⟨rfl, rfl, rfl, hidx, hpa_in, hsa_in⟩ := hpure; ipm exit
  refine wpProgCall_enter (A := arm64V4Arch) rfl rfl fun ab _ => ?_
  have halloc0 : protoRecPromoteOld_l2.allocas = [] := (ProofLib.V4.L2.raiseFn_meta .erased _ _).2.2
  dsimp only [List.map]; rw [halloc0]; dsimp only [midAllocaRes, midAllocaResAux]
  refine Entails.trans (Entails.of_eq (AtomSep.sepConj_emp _)) ?_
  ipm enter as [_, [[hrec, hsrc], hheap]]
  ipm ctx unfold [SessionRecordRawOwn, RustVecVecU8Own, ptsToU64]
  ipm have [pure hrec368, exists cap, exists bufPtr, [pure hvecPure, hcap, hbuf, hlen, hvecRest], hcurr] from hyp hrec
  obtain ⟨hhdr24, hle, hc63, h24c, hne, hal, hbnd⟩ := hvecPure
  have hcap_ne0 : cap ≠ 0 := by omega
  simp only [hcap_ne0, ↓reduceIte]
  ipm have [hslice, [huninitTail, hblock]] from hyp hvecRest
  have hopen := slice_open_for_erase m.Block prev hidx bufPtr (by omega) (by omega)
  dsimp only at hopen
  ipm have exists eCap, exists eBuf, exists tailRaw,
      [pure hePure, heCap, heBuf, heLen, htailRaw, heRest, heraseBack] consuming hslice by hopen
  obtain ⟨he24, heLe, he63, heNe, heBnd, htail_len⟩ := hePure
  ipm ctx unfold [ptsToU64]
  let elemPtr := bufPtr + BitVec.ofNat 64 (24 * idx)
  let hdr24 := leBytes64 (BitVec.ofNat 64 eCap) ++ leBytes64 eBuf ++ leBytes64 (BitVec.ofNat 64 prev[idx].length)
  have hhdr_len : hdr24.length = 24 := by simp [hdr24]
  have herase_len : (prev.eraseIdx idx).length = prev.length - 1 := List.length_eraseIdx_of_lt hidx
  have hclose := slice_close_after_erase m.Block prev hidx hle bufPtr h24c hbnd hdr24 tailRaw hhdr_len htail_len
  dsimp only at hclose
  let post := fun rets => |==> (emp ∗ matchGprList 1 rets
    (promotePostFn m.Block m.Heap a0 a2 (promoteOldPrev prev curr idx) newSd physAvail slotsAvail physNeed slotsNeed
      [a0, BitVec.ofNat 64 idx, a2]))
  have hb4 := promote_old_b4 (onExit := onExit) (P := P) (ext := ext) (ab := ab)
    (xs := [a0, BitVec.ofNat 64 idx, a2]) m.Block m.Heap a0 a2 prev curr idx newSd
    physAvail slotsAvail physNeed slotsNeed hbnd_curr hpn hsl hpa_in hsa_in
    rfl (Or.inl (Or.inl (Or.inl (Or.inl ⟨rfl, rfl, rfl⟩))))
    rfl (fun raw => Or.inl (Or.inl (Or.inr ⟨rfl, rfl, raw, rfl⟩)))
  let R0 : SepProp := ptsTo a0 .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
    (if eCap = 0 then emp else ptsTo eBuf .full prev[idx] ∗
      ptsToUninit (eBuf + BitVec.ofNat 64 prev[idx].length) (eCap - prev[idx].length) ∗ m.Block eBuf eCap) ∗
    (ptsTo elemPtr .full tailRaw -∗ RustVecU8SliceOwn m.Block bufPtr .full (prev.eraseIdx idx)) ∗
    ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * prev.length)) (24 * (cap - prev.length)) ∗
    m.Block bufPtr (24 * cap) ∗ OptSessionStructureOwn m.Block (a0 + 24#64) .full curr ∗
    SessionStructureOwn m.Block a2 .full newSd ∗ m.Heap physAvail slotsAvail
  let R : SepProp := ptsTo (a0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 (prev.eraseIdx idx).length)) ∗
    ptsTo elemPtr .full (AtomSep.Pure.writeSlice (hdr24 ++ tailRaw) 0
      (AtomSep.Pure.readSlice (hdr24 ++ tailRaw) 24 tailRaw.length)) ∗
    ptsTo a0 .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ ptsTo (a0 + 8#64) .full (leBytes64 bufPtr) ∗
    (ptsTo elemPtr .full tailRaw -∗ RustVecU8SliceOwn m.Block bufPtr .full (prev.eraseIdx idx)) ∗
    ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * prev.length)) (24 * (cap - prev.length)) ∗
    m.Block bufPtr (24 * cap) ∗ OptSessionStructureOwn m.Block (a0 + 24#64) .full curr ∗
    SessionStructureOwn m.Block a2 .full newSd
  have hb4R : (m.Heap physAvail slotsAvail ∗ R) ⊢ oldWpBlk onExit P ext ab post 4 [.int .w64 a0, .int .w64 a2] := by
    dsimp only [R]
    ipm enter as [hheap, [hlen, [hbufMoved, [hcap, [hbuf, [heraseBack, [huninitTail, [hblock, [hcurr, hsrc]]]]]]]]]
    ipm goal apply by hb4
    ipm goal split right [hsrc, hheap]; swap; · ipm frame
    ipm update [hslice', huninitTail'] consuming [hbufMoved, heraseBack, huninitTail] by hclose
    ipm update intro
    dsimp only [SessionRecordRawOwn, RustVecVecU8Own, ptsToU64]
    ipm goal split; · exact hrec368
    ipm goal split right [hcurr]; swap; · ipm goal exact hcurr
    ipm goal exists cap, bufPtr; simp only [hcap_ne0, ↓reduceIte]
    ipm goal split; · exact ⟨hhdr24, by omega, hc63, h24c, hne, hal, hbnd⟩
    ipm frame
  ipm goal apply by
    promote_old_b0_b1 a0 a2 bufPtr eBuf prev.length idx eCap prev[idx].length tailRaw
      hidx (by omega) (by omega) he63 htail_len R0 rfl (fun p => Or.inl (Or.inr ⟨rfl, rfl, p, rfl⟩))
      ⟨fun h0 => by
        dsimp only [R0, elemPtr, hdr24]; rw [← herase_len]; simp only [h0, ↓reduceIte]
        ipm enter as [hlen, [hbufMoved, [hbuf, [hcap, [heRest, [heraseBack, [huninitTail, [hblock, [hcurr, [hsrc, hheap]]]]]]]]]]
        ipm ctx clear [heRest]; ipm goal apply by hb4R; dsimp only [R, elemPtr, hdr24]; simp only [h0]; ipm frame,
      fun hne0 => by
        dsimp only [R0, elemPtr, hdr24]; rw [← herase_len]; simp only [hne0, ↓reduceIte]
        have hb2 := promote_old_b2 m.Block m.Heap a0 a2 eBuf prev[idx] eCap physAvail slotsAvail
          heLe he63 heNe R rfl (Or.inr ⟨rfl, rfl, (eBuf, eCap), rfl⟩) hb4R
        ipm enter as [hlen, [hbufMoved, [hbuf, [hcap, [heRest, [heraseBack, [huninitTail, [hblock, [hcurr, [hsrc, hheap]]]]]]]]]]
        ipm goal apply by hb2; dsimp only [R, elemPtr, hdr24]; ipm frame⟩
  dsimp only [R0, elemPtr]; ipm frame

theorem session_record_promote_old_session_sym_ok :
    AbiCallOk onExit (pl.symAddr sessionRecordPromoteOldSessionSym) ctx
      (sessionRecordPromoteOldSessionSpec m.Heap m.Block promoteOldPrev recPtr srcStatePtr
        prev curr idx newSd physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  unfold sessionRecordPromoteOldSessionSym; rw [hpl.sym_32]
  exact session_record_promote_old_session_atom_ok m codecs hmemmove recPtr srcStatePtr
    prev curr idx newSd physAvail slotsAvail physNeed slotsNeed stackNeed
    hrec_nz hrec_al hbnd_curr hpn hsl hsn hpl halloc hsess hrt hm

end PromoteOldExports

end LibsignalBinary.Proofs.Protocol.SessionRecord3
