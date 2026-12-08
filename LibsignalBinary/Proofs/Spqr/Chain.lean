/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.ChainDefs
public import LibsignalBinary.Proofs.Spqr.ChainFromPbAfterBase
public import LibsignalBinary.Proofs.Spqr.ChainIntoPbLoop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainFromVn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainAddEpochPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainSendPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainNewCore -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainNew -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainRecvKeyPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KeyHistoryDropPb -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KeyHistoryDropChain -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.KeyHistoryGrow
import LibsignalBinary.Proofs.Spqr.ChainCodec
import LibsignalBinary.Proofs.Spqr.ChainIntoPb
import LibsignalBinary.Proofs.Spqr.ChainAddEpoch
import LibsignalBinary.Proofs.Spqr.ChainSend
import LibsignalBinary.Proofs.Spqr.ChainRecvKey

/-! # SPQR v1.6.0 `Chain` Subsystem Facade (`LibsignalBinary.Proofs.Spqr.Chain`)
Bundles primary-atom placement/context (`ChainPlacement`, `ChainLoadedCtx`), external dependencies
(`ChainExtDeps`), and `0-sorry` contracts for **EXPORTS 21–26**, `Chain::new`, `spqr::chain_from`,
and drop glues in [LibsignalBinary](../../../README.md). -/

set_option autoImplicit false
public section
namespace LibsignalBinary.Proofs.Spqr.Chain

open Arm64 (USER_VA_LIMIT)
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk Dfrac SepProp SepPersistent Entails Reaches
  ptsTo ptsToUninit regsOwn Reaches_ptsTo_va_bound pers_dup)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.RustStd (rustNoAllocShimSym rustNoAllocShimSpec rustAllocSym rdlAllocSpec
  rustReallocSym rdlReallocGrowSpec rustDeallocSym)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memmoveSpec)
open CryptoGames.HMAC (ShaState)
open CryptoVerification.LibsignalSpqrV1 (Direction ChainParamsPB ChainPB EpochSecret
  VersionNegotiationPB ChainEpochDirection Chain ChainError ChainResult spqrHkdfWith)
open LibsignalBinary.Proofs.Spqr.Defs (spqrChainFromPbSym spqrChainIntoPbSym spqrChainFromVnSym
  spqrChainAddEpochSym spqrChainSendKeySym SpqrByteVecOwn VersionNegotiationPBOwn ChainOwn)
open LibsignalBinary.Proofs.Spqr.RawVecBase (spqrDoReserveAtom)
open LibsignalBinary.Proofs.Spqr.RawVec (growOneChainEpochAtom SpqrRawVecCodeCtx)
open LibsignalBinary.Proofs.Spqr.ChainDefs (dropSliceChainEpochAtom dropSliceEpochPbAtom
  dropOptChainPbAtom dropChainAtom vecDequeChainEpochGrowAtom nextKeyInternalAtom chainIntoPbAtom
  chainFromPbAtom chainNewAtom chainFromVnAtom chainFromAtom chainAddEpochAtom chainSendKeyAtom
  chainRecvKeyAtom sliceConcatAtom hkdfToSliceAtom chainNextInfoAtom chainStartInfoAtom
  chainAddEpochInfoAtom cst16Offf0Atom cst32Off0Atom cst16Off100Atom SpqrChainPlacement
  SpqrChainCodeCtx hkdfToSliceCallSpec sliceConcat2CallSpec addr_add_nat_add)
open LibsignalBinary.Proofs.Spqr.KeyHistoryGrow (reaches_materialize_uninit reaches_split_uninit)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDropPb (dropOptChainPbSpec drop_opt_chain_pb_atom_ok)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDropChain (dropChainSpec drop_chain_atom_ok)
open LibsignalBinary.Proofs.Spqr.ChainFromPbAfterBase (chainFromPbSpec)
open LibsignalBinary.Proofs.Spqr.ChainCodec (chain_from_pb_sym_ok)
open LibsignalBinary.Proofs.Spqr.ChainIntoPbLoop (chainIntoPbSpec)
open LibsignalBinary.Proofs.Spqr.ChainIntoPb (chain_into_pb_sym_ok)
open LibsignalBinary.Proofs.Spqr.ChainNewCore (chainNewPhysCost chainNewSlotsCost chainNewSpec chain_new_atom_ok)
open LibsignalBinary.Proofs.Spqr.ChainFromVn (chainFromVnPhysCost chainFromVnSlotsCost chainFromVnSpec chain_from_vn_sym_ok)
open LibsignalBinary.Proofs.Spqr.ChainNew (chainFromSpec chain_from_atom_ok)
open LibsignalBinary.Proofs.Spqr.ChainAddEpochPure (chainAddEpochSpec)
open LibsignalBinary.Proofs.Spqr.ChainAddEpoch (chain_add_epoch_sym_ok)
open LibsignalBinary.Proofs.Spqr.ChainSendPure (ChainSendKeyValid chainSendKeyExcept
  chainSendKeyPhysCost chainSendKeySlotsCost chainSendKeySpec sendKey_target_link_eq pack_sendKey_err_decreased)
open LibsignalBinary.Proofs.Spqr.ChainSend (chain_send_key_sym_ok)
open LibsignalBinary.Proofs.Spqr.ChainRecvKeyPure (chainRecvKeySpec)
open LibsignalBinary.Proofs.Spqr.ChainRecvKey (chain_recv_key_atom_ok)

abbrev ChainPlacement (pl : LinkPlacement) : Prop := SpqrChainPlacement pl

/-- Duplicate-free static context of primary `SpqrAtoms` owned by `Chain`. -/
@[expose] def ChainLoadedCtx (pl : LinkPlacement) : SepProp :=
  SpqrRawVecCodeCtx pl ∗ CodeAtomLoaded dropSliceChainEpochAtom pl ∗ CodeAtomLoaded dropSliceEpochPbAtom pl ∗
  CodeAtomLoaded dropOptChainPbAtom pl ∗ CodeAtomLoaded dropChainAtom pl ∗
  CodeAtomLoaded vecDequeChainEpochGrowAtom pl ∗ CodeAtomLoaded nextKeyInternalAtom pl ∗
  CodeAtomLoaded chainIntoPbAtom pl ∗ CodeAtomLoaded chainFromPbAtom pl ∗ CodeAtomLoaded chainNewAtom pl ∗
  CodeAtomLoaded chainFromVnAtom pl ∗ CodeAtomLoaded chainFromAtom pl ∗ CodeAtomLoaded chainAddEpochAtom pl ∗
  CodeAtomLoaded chainSendKeyAtom pl ∗ CodeAtomLoaded chainRecvKeyAtom pl ∗
  RODataAtomLoaded chainNextInfoAtom pl ∗ RODataAtomLoaded chainStartInfoAtom pl ∗
  RODataAtomLoaded chainAddEpochInfoAtom pl ∗ RODataAtomLoaded cst16Offf0Atom pl
instance (pl : LinkPlacement) : SepPersistent (ChainLoadedCtx pl) := by unfold ChainLoadedCtx; infer_instance

@[expose] def ChainMergedRoCtx (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded cst32Off0Atom pl ∗ RODataAtomLoaded cst16Off100Atom pl
instance (pl : LinkPlacement) : SepPersistent (ChainMergedRoCtx pl) := by unfold ChainMergedRoCtx; infer_instance

theorem chainLoadedCtx_to_spqrChainCodeCtx (pl : LinkPlacement) : ChainLoadedCtx pl ⊢ SpqrChainCodeCtx pl := by
  unfold ChainLoadedCtx SpqrChainCodeCtx SpqrRawVecCodeCtx
  sep_rw [pers_dup (P := CodeAtomLoaded spqrDoReserveAtom pl), pers_dup (P := CodeAtomLoaded growOneChainEpochAtom pl)]
  sep_cancel

structure ChainExtDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp)
    (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl) (cs hs as_ rs fs : Nat) : Prop where
  ro_cst32 : ctx ⊢ RODataAtomLoaded cst32Off0Atom pl
  ro_cst16_100 : ctx ⊢ RODataAtomLoaded cst16Off100Atom pl
  slice_concat_ok : ∀ dq0 dq1 outVecPtr slicesPtr p0 p1 bs0 bs1 pa sa, AbiCallOk onExit (pl.atomAddr sliceConcatAtom.id)
    ctx (sliceConcat2CallSpec m.Heap m.Block dq0 dq1 outVecPtr slicesPtr p0 p1 bs0 bs1 pa sa cs)
  hkdf_ok : ∀ pa sa dqS dqK dqI sPtr kPtr iPtr oPtr salt ikm info okmLen, AbiCallOk onExit (pl.atomAddr hkdfToSliceAtom.id)
    ctx (hkdfToSliceCallSpec F (m.Heap pa sa) dqS dqK dqI sPtr kPtr iPtr oPtr salt ikm info okmLen hs)
  shim_ok : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec
  alloc_ok : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block pa sa as_)
  realloc_ok : ∀ p bs r pa sa, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx (rdlReallocGrowSpec m.Heap m.Block p bs r pa sa rs)
  dealloc_ok : ∀ p r pa sa, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockBudgetSpec m.Heap m.Block p r pa sa fs)
  memcpy_ok : ∀ srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full srcBs)
  memmove_ok : ∀ dstBs srcBs, AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs srcBs)

private theorem reaches_false_of_ptsTo_ge60 {onExit : ProcessOutcome → Prop} {pc ptr : BitVec 64}
    {dq : Dfrac} {bs : List (BitVec 8)} {R : SepProp} {Q : BitVec 64 → SepProp} (hge : ¬ bs.length < 2 ^ 60) :
    Reaches onExit pc (ptsTo ptr dq bs ∗ R) Q :=
  Reaches_ptsTo_va_bound (fun h => hge (by simp [h])) fun hva => False.elim (hge (by unfold USER_VA_LIMIT at hva; omega))
private theorem reaches_false_of_byteVec_ge60 {onExit : ProcessOutcome → Prop} {block : BitVec 64 → Nat → SepProp}
    {pc vecPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {R : SepProp} {Q : BitVec 64 → SepProp}
    (hge : ¬ bs.length < 2 ^ 60) : Reaches onExit pc (SpqrByteVecOwn block vecPtr dq bs ∗ R) Q := by
  unfold SpqrByteVecOwn; sym_open_inv as ⟨cap, _, _, _, _, _, _⟩; have hc0 : cap ≠ 0 := by omega
  simp only [hc0, ↓reduceIte]; exact Reaches.mono_pre (by sep_frame; exact Entails.rfl) (reaches_false_of_ptsTo_ge60 hge)
/-! ## Verified Contracts (EXPORTS 21–26, `Chain::new`, `spqr::chain_from`, Drop Glues) -/
theorem chain_from_pb_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pbPtr sretPtr : BitVec 64) (pb : ChainPB) (pa sa fs : Nat)
    (hpl : ChainPlacement pl) (hctx : ctx ⊢ ChainLoadedCtx pl)
    (hdealloc : ∀ p r a s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockBudgetSpec m.Heap m.Block p r a s fs)) :
    AbiCallOk onExit (pl.symAddr spqrChainFromPbSym) ctx (chainFromPbSpec m.Heap m.Block pbPtr sretPtr pb pa sa fs) :=
  chain_from_pb_sym_ok m pbPtr sretPtr pb pa sa fs hpl (Entails.trans hctx (chainLoadedCtx_to_spqrChainCodeCtx pl)) hdealloc
theorem chain_into_pb_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr sretPtr : BitVec 64) (ch : Chain) (pa sa as_ fs : Nat)
    (hpl : ChainPlacement pl) (hctx : ctx ⊢ ChainLoadedCtx pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ a s, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block a s as_))
    (hdealloc : ∀ p r a s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockBudgetSpec m.Heap m.Block p r a s fs)) :
    AbiCallOk onExit (pl.symAddr spqrChainIntoPbSym) ctx (chainIntoPbSpec m.Heap m.Block selfPtr sretPtr ch pa sa as_ fs) :=
  chain_into_pb_sym_ok m selfPtr sretPtr ch pa sa as_ fs hpl (Entails.trans hctx (chainLoadedCtx_to_spqrChainCodeCtx pl))
    hshim halloc hdealloc

@[expose] def chainNewCallSpec (F : ShaState → List (BitVec 8) → ShaState) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (dqIkm : Dfrac) (sretPtr ikmPtr : BitVec 64)
    (initialKey : List (BitVec 8)) (dir : Direction) (params : ChainParamsPB) (pa sa hs as_ rs : Nat) : AbiSpec :=
  { chainNewSpec F heap block dqIkm sretPtr ikmPtr initialKey dir params pa sa hs as_ rs with
    pre := fun rb => ⌜rb.x0 = sretPtr ∧ rb.x1 = ikmPtr ∧ rb.x2 = BitVec.ofNat 64 initialKey.length ∧
      rb.x3.truncate 32 = dir.toI32 ∧ rb.x4.truncate 32 = params.maxJump ∧ rb.x5.truncate 32 = params.maxOooKeys ∧
      sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧ ikmPtr.toNat + initialKey.length ≤ 2 ^ 64 ∧
      chainNewPhysCost ≤ pa ∧ chainNewSlotsCost ≤ sa⌝ ∗
      ptsToUninit sretPtr 0x58 ∗ ptsTo ikmPtr dqIkm initialKey ∗ heap pa sa }
theorem chain_new_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {cs hs as_ rs fs : Nat} (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl)
    (dqIkm : Dfrac) (sretPtr ikmPtr : BitVec 64) (initialKey : List (BitVec 8)) (dir : Direction)
    (params : ChainParamsPB) (pa sa : Nat) (hpl : ChainPlacement pl) (hctx : ctx ⊢ ChainLoadedCtx pl)
    (deps : ChainExtDeps onExit pl ctx F m cs hs as_ rs fs) :
    AbiCallOk onExit (pl.atomAddr chainNewAtom.id) ctx
      (chainNewCallSpec F m.Heap m.Block dqIkm sretPtr ikmPtr initialKey dir params pa sa hs as_ rs) := by
  by_cases hlt : initialKey.length < 2 ^ 60
  · refine AbiCallOk.conseq (spec := chainNewSpec F m.Heap m.Block dqIkm sretPtr ikmPtr initialKey dir params pa sa hs as_ rs)
      (Nat.le_refl _) (fun rb => ?_) (fun _ _ => Entails.rfl)
      (chain_new_atom_ok F m dqIkm sretPtr ikmPtr initialKey dir params pa sa hs as_ rs hpl
        (Entails.trans hctx (chainLoadedCtx_to_spqrChainCodeCtx pl)) deps.ro_cst32 deps.hkdf_ok
        deps.shim_ok deps.alloc_ok deps.realloc_ok deps.memcpy_ok deps.memmove_ok)
    dsimp only [chainNewCallSpec, chainNewSpec]; sym_open_inv as ⟨h0, h1, h2, h3, h4, h5, hs0, hi, hp, hsl⟩
    exact AtomSep.pure_sepConj_intro_left ⟨h0, h1, h2, h3, h4, h5, hs0, hlt, hi, hp, hsl⟩ Entails.rfl
  · apply AbiCallOk.of_exact_stack; intro _ _
    exact Reaches.mono_pre (by dsimp only [chainNewCallSpec]; sep_frame; exact Entails.rfl) (reaches_false_of_ptsTo_ge60 hlt)
@[expose] def chainFromVnCallSpec (F : ShaState → List (BitVec 8) → ShaState) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (dqVn : Dfrac) (vnPtr sretPtr : BitVec 64)
    (vn : VersionNegotiationPB) (pa sa hs as_ rs : Nat) : AbiSpec :=
  { chainFromVnSpec F heap block dqVn vnPtr sretPtr vn pa sa hs as_ rs with
    pre := fun rb => ⌜rb.x0 = vnPtr ∧ rb.x8 = sretPtr ∧ sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
      chainFromVnPhysCost vn ≤ pa ∧ chainFromVnSlotsCost vn ≤ sa⌝ ∗
      VersionNegotiationPBOwn block vnPtr dqVn vn ∗ ptsToUninit sretPtr 0x58 ∗ heap pa sa }
theorem chain_from_vn_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {cs hs as_ rs fs : Nat} (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl)
    (dqVn : Dfrac) (vnPtr sretPtr : BitVec 64) (vn : VersionNegotiationPB) (pa sa : Nat)
    (hpl : ChainPlacement pl) (hctx : ctx ⊢ ChainLoadedCtx pl) (deps : ChainExtDeps onExit pl ctx F m cs hs as_ rs fs) :
    AbiCallOk onExit (pl.symAddr spqrChainFromVnSym) ctx
      (chainFromVnCallSpec F m.Heap m.Block dqVn vnPtr sretPtr vn pa sa hs as_ rs) := by
  by_cases hlt : vn.authKey.length < 2 ^ 60
  · refine AbiCallOk.conseq (spec := chainFromVnSpec F m.Heap m.Block dqVn vnPtr sretPtr vn pa sa hs as_ rs)
      (Nat.le_refl _) (fun rb => ?_) (fun _ _ => Entails.rfl)
      (chain_from_vn_sym_ok F m dqVn vnPtr sretPtr vn pa sa hs as_ rs hpl
        (Entails.trans hctx (chainLoadedCtx_to_spqrChainCodeCtx pl)) deps.ro_cst32
        deps.hkdf_ok deps.shim_ok deps.alloc_ok deps.realloc_ok deps.memcpy_ok deps.memmove_ok)
    dsimp only [chainFromVnCallSpec, chainFromVnSpec]; sym_open_inv as ⟨h0, h8, hs0, hp, hsl⟩
    exact AtomSep.pure_sepConj_intro_left ⟨h0, h8, hs0, hlt, hp, hsl⟩ Entails.rfl
  · apply AbiCallOk.of_exact_stack; intro _ _; dsimp only [chainFromVnCallSpec]; sym_open_inv [VersionNegotiationPBOwn]
    exact Reaches.mono_pre (by sep_frame; exact Entails.rfl) (reaches_false_of_byteVec_ge60 hlt)
theorem chain_from_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {cs hs as_ rs fs : Nat} (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl)
    (dqVn : Dfrac) (sretPtr optPbPtr vnPtr : BitVec 64) (optPb : Option ChainPB)
    (optVn : Option VersionNegotiationPB) (pa sa : Nat) (hpl : ChainPlacement pl) (hctx : ctx ⊢ ChainLoadedCtx pl)
    (deps : ChainExtDeps onExit pl ctx F m cs hs as_ rs fs) :
    AbiCallOk onExit (pl.atomAddr chainFromAtom.id) ctx
      (chainFromSpec F m.Heap m.Block dqVn sretPtr optPbPtr vnPtr optPb optVn pa sa hs as_ rs fs) :=
  chain_from_atom_ok F m dqVn sretPtr optPbPtr vnPtr optPb optVn pa sa hs as_ rs fs hpl
    (Entails.trans hctx (chainLoadedCtx_to_spqrChainCodeCtx pl)) deps.ro_cst32 deps.hkdf_ok
    deps.shim_ok deps.alloc_ok deps.realloc_ok deps.dealloc_ok deps.memcpy_ok deps.memmove_ok
theorem chain_add_epoch_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {cs hs as_ rs fs : Nat} (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl)
    (selfPtr esPtr : BitVec 64) (ch : Chain) (es : EpochSecret) (pa sa : Nat)
    (hpl : ChainPlacement pl) (hctx : ctx ⊢ ChainLoadedCtx pl)
    (deps : ChainExtDeps onExit pl ctx F m cs hs as_ rs fs) (hstk_pad : 80 ≤ hs + fs := by omega) :
    AbiCallOk onExit (pl.symAddr spqrChainAddEpochSym) ctx
      (chainAddEpochSpec F m.Heap m.Block selfPtr esPtr ch es pa sa hs as_ rs fs) :=
  chain_add_epoch_sym_ok F m selfPtr esPtr ch es pa sa hs as_ rs fs hpl
    (Entails.trans hctx (chainLoadedCtx_to_spqrChainCodeCtx pl)) deps.hkdf_ok deps.shim_ok
    deps.alloc_ok deps.realloc_ok deps.dealloc_ok deps.memcpy_ok deps.memmove_ok hstk_pad
theorem chain_send_key_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {cs hs as_ rs fs : Nat} (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl)
    (selfPtr sretPtr : BitVec 64) (ch : Chain) (epoch : BitVec 64) (pa sa : Nat)
    (hpl : ChainPlacement pl) (hctx : ctx ⊢ ChainLoadedCtx pl) (deps : ChainExtDeps onExit pl ctx F m cs hs as_ rs fs) :
    AbiCallOk onExit (pl.symAddr spqrChainSendKeySym) ctx
      (chainSendKeySpec F m.Heap m.Block selfPtr sretPtr ch epoch pa sa cs hs as_ fs) :=
  chain_send_key_sym_ok F m selfPtr sretPtr ch epoch pa sa cs hs as_ fs hpl
    (Entails.trans hctx (chainLoadedCtx_to_spqrChainCodeCtx pl)) deps.ro_cst32
    deps.slice_concat_ok deps.hkdf_ok deps.shim_ok deps.alloc_ok deps.dealloc_ok
@[expose] def chainSendKeyNoPanicSpec (F : ShaState → List (BitVec 8) → ShaState) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr sretPtr : BitVec 64) (ch : Chain) (epoch : BitVec 64)
    (pa sa cs hs as_ fs : Nat) : AbiSpec :=
  { chainSendKeySpec F heap block selfPtr sretPtr ch epoch pa sa cs hs as_ fs with
    pre := fun rb => ⌜rb.x0 = selfPtr ∧ rb.x1 = epoch ∧ rb.x8 = sretPtr ∧ sretPtr.toNat + 0x28 ≤ 2 ^ 64 ∧
      !(ch.sendKey (spqrHkdfWith F) epoch).isPanic ∧
      chainSendKeyPhysCost ch epoch ≤ pa ∧ chainSendKeySlotsCost ch epoch ≤ sa⌝ ∗
      ChainOwn block selfPtr .full ch ∗ ptsToUninit sretPtr 0x28 ∗ heap pa sa }
theorem chain_send_key_nopanic_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] {cs hs as_ rs fs : Nat} (F : ShaState → List (BitVec 8) → ShaState)
    (m : MallocngIface onExit pl) (selfPtr sretPtr : BitVec 64) (ch : Chain) (epoch : BitVec 64) (pa sa : Nat)
    (hpl : ChainPlacement pl) (hctx : ctx ⊢ ChainLoadedCtx pl) (deps : ChainExtDeps onExit pl ctx F m cs hs as_ rs fs) :
    AbiCallOk onExit (pl.symAddr spqrChainSendKeySym) ctx
      (chainSendKeyNoPanicSpec F m.Heap m.Block selfPtr sretPtr ch epoch pa sa cs hs as_ fs) := by
  by_cases hlt : epoch < ch.sendEpoch
  · rw [hpl.sym_chain_send_key]
    have hcode : ctx ⊢ CodeAtomLoaded chainSendKeyAtom pl := Entails.trans hctx (by unfold ChainLoadedCtx; sep_cancel)
    apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [chainSendKeyNoPanicSpec, chainSendKeySpec]
    sym_open_inv as ⟨hx0, hx1, hx8, hsret_bnd, _, _, _⟩
    sym_open_inv [ChainOwn] as ⟨padSelf, hself_bnd, hpadSelf⟩; subst hx0 hx1 hx8; sym_stack_alloc 208
    have hbhs : decide (ch.sendEpoch ≤ rb0.x1) = false := by
      rw [decide_eq_false_iff_not, BitVec.le_def]; rw [BitVec.lt_def] at hlt; omega
    refine reaches_split_uninit rb0.x8 8 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_split_uninit (rb0.x8 + 8#64) 1 31 (by decide) (by sep_frame; exact Entails.rfl) ?_
    rw [show rb0.x8 + 8#64 + BitVec.ofNat 64 1 = rb0.x8 + 9#64 from addr_add_nat_add rb0.x8 8 1]
    refine reaches_split_uninit (rb0.x8 + 9#64) 7 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
    rw [show rb0.x8 + 9#64 + BitVec.ofNat 64 7 = rb0.x8 + 0x10#64 from addr_add_nat_add rb0.x8 9 7]
    refine reaches_split_uninit (rb0.x8 + 0x10#64) 8 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
    rw [show rb0.x8 + 0x10#64 + BitVec.ofNat 64 8 = rb0.x8 + 0x18#64 from addr_add_nat_add rb0.x8 16 8]
    refine reaches_split_uninit (rb0.x8 + 0x18#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    rw [show rb0.x8 + 0x18#64 + BitVec.ofNat 64 8 = rb0.x8 + 0x20#64 from addr_add_nat_add rb0.x8 24 8]
    sym_steps to 0x214; sym_stack_free
    refine reaches_materialize_uninit (rb0.x8 + 9#64) 7 (by sep_frame; exact Entails.rfl) fun pad7 hp7 => ?_
    refine reaches_materialize_uninit (rb0.x8 + 0x20#64) 8 (by sep_frame; exact Entails.rfl) fun tail8 ht8 => ?_
    sep_rw [pack_sendKey_err_decreased m.Block rb0.x8 ch.sendEpoch rb0.x1 pad7 tail8 hsret_bnd hp7 ht8]
    have hse : chainSendKeyExcept F ch rb0.x1 = .error (.sendKeyEpochDecreased ch.sendEpoch rb0.x1) := by
      unfold chainSendKeyExcept Chain.sendKey; simp [hlt]
    rw [hse, show chainSendKeyPhysCost ch rb0.x1 = 0 by simp [chainSendKeyPhysCost, hlt],
      show chainSendKeySlotsCost ch rb0.x1 = 0 by simp [chainSendKeySlotsCost, hlt], Nat.sub_zero, Nat.sub_zero]
    sym_pack_post unfold [ChainOwn] [padSelf]; unfold Chain.sendKey; simp [hlt]
  · refine AbiCallOk.conseq (spec := chainSendKeySpec F m.Heap m.Block selfPtr sretPtr ch epoch pa sa cs hs as_ fs)
      (Nat.le_refl _) (fun rb => ?_) (fun _ _ => Entails.rfl)
      (chain_send_key_ok F m selfPtr sretPtr ch epoch pa sa hpl hctx deps)
    dsimp only [chainSendKeyNoPanicSpec, chainSendKeySpec]; sym_open_inv as ⟨h0, h1, h8, hs0, hnoP, hp, hsl⟩
    refine AtomSep.pure_sepConj_intro_left ⟨h0, h1, h8, hs0, fun idx0 link hepoch hlink => ?_, hp, hsl⟩ Entails.rfl
    cases hnk : link.send.nextKey (spqrHkdfWith F) with
    | ok _ =>
      dsimp only [ChainEpochDirection.nextKey, ChainEpochDirection.nextKeyInternal] at hnk
      have hl : link.send.next.length = 32 := by by_contra hne; simp [bne_iff_ne.mpr hne] at hnk
      exact ⟨hl, fun hc => by simp [hl, hc] at hnk⟩
    | error p =>
      exfalso; have htgt := sendKey_target_link_eq (ch := ch) (epoch := epoch) (List.getElem?_eq_some_iff.mp hlink).1
      unfold Chain.sendKey at hnoP; simp only [hlt, ↓reduceIte, hepoch, ChainResult.ofError, Bind.bind, Except.bind] at hnoP
      cases hbne : (ch.sendEpoch != epoch)
      · simp [hbne, hlink, hnk, ChainResult.ofPanic, ChainResult.isPanic, ChainError.isPanic] at hnoP
      · simp only [hbne, ↓reduceIte] at htgt hnoP; rw [htgt.2, hlink] at hnoP
        simp [hnk, ChainResult.ofPanic, ChainResult.isPanic, ChainError.isPanic] at hnoP
theorem chain_recv_key_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {cs hs as_ rs fs : Nat} (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl)
    (sretPtr selfPtr : BitVec 64) (ch : Chain) (epoch : BitVec 64) (idx : BitVec 32) (pa sa : Nat)
    (hpl : ChainPlacement pl) (hctx : ctx ⊢ ChainLoadedCtx pl) (deps : ChainExtDeps onExit pl ctx F m cs hs as_ rs fs) :
    AbiCallOk onExit (pl.atomAddr chainRecvKeyAtom.id) ctx
      (chainRecvKeySpec F m.Heap m.Block sretPtr selfPtr ch epoch idx pa sa cs hs as_ rs fs) :=
  chain_recv_key_atom_ok F m sretPtr selfPtr ch epoch idx pa sa cs hs as_ rs fs hpl
    (Entails.trans hctx (chainLoadedCtx_to_spqrChainCodeCtx pl)) deps.ro_cst32 deps.ro_cst16_100
    deps.slice_concat_ok deps.hkdf_ok deps.shim_ok deps.alloc_ok deps.realloc_ok deps.dealloc_ok
theorem drop_chain_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (ch : Chain) (pa sa fs : Nat)
    (hpl : ChainPlacement pl) (hctx : ctx ⊢ ChainLoadedCtx pl)
    (hdealloc : ∀ p r a s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockBudgetSpec m.Heap m.Block p r a s fs)) :
    AbiCallOk onExit (pl.atomAddr dropChainAtom.id) ctx (dropChainSpec m.Heap m.Block ptr ch pa sa fs) :=
  drop_chain_atom_ok m ptr ch pa sa fs hpl (Entails.trans hctx (chainLoadedCtx_to_spqrChainCodeCtx pl)) hdealloc
theorem drop_opt_chain_pb_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (opt : Option ChainPB) (pa sa fs : Nat)
    (hpl : ChainPlacement pl) (hctx : ctx ⊢ ChainLoadedCtx pl)
    (hdealloc : ∀ p r a s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockBudgetSpec m.Heap m.Block p r a s fs)) :
    AbiCallOk onExit (pl.atomAddr dropOptChainPbAtom.id) ctx (dropOptChainPbSpec m.Heap m.Block ptr opt pa sa fs) :=
  drop_opt_chain_pb_atom_ok m ptr opt pa sa fs hpl (Entails.trans hctx (chainLoadedCtx_to_spqrChainCodeCtx pl)) hdealloc
end LibsignalBinary.Proofs.Spqr.Chain
