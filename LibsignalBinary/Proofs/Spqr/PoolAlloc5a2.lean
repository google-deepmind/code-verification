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
public import LibsignalBinary.Proofs.Spqr.BundleLoadedCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainNewCore -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainNew -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainAddEpochPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Chain -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.InitApiDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesIntoPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.TopApiSpecs -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.RawVec
import LibsignalBinary.Proofs.Spqr.ChainFromPbAfterBase
import LibsignalBinary.Proofs.Spqr.ChainIntoPbLoop
import LibsignalBinary.Proofs.Spqr.KeyHistoryGrow
import LibsignalBinary.Proofs.Spqr.KeyHistoryDropChain
import LibsignalBinary.Proofs.Spqr.StatesIntoPb
import LibsignalBinary.Proofs.Spqr.TopApiDefs

/-!
# `TopApiSpecs` Callee Adapters (`Spqr.PoolAlloc5a2`)

Part of [LibsignalBinary](../../../README.md).

Bridges `StatesIntoPb`, `Chain.{from_pb, into_pb, new, from, add_epoch}`, and `drop_chain` onto
`TopApiSpecs` for any allocator satisfying `m.Heap pa sa ⊢ ⌜pa ≤ MAX_MALLOC_REQ⌝`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.PoolAlloc5a2

open Arm64 (USER_VA_LIMIT)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk Dfrac Entails Reaches SepPersistent SepProp
  ptsTo ptsToUninit regsOwn
  Reaches_ptsTo_va_bound pers_and_eq_sepConj
  pure_sepConj_elim_left pure_sepConj_intro_left
  sepAnd_intro
  sepExists_intro
)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost reallocPhysCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (
  rdlAllocSpec rustAllocSym rustDeallocSym rustNoAllocShimSpec rustNoAllocShimSym
)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Chain ChainPB ChainParamsPB Direction EpochSecret PolyDecoder PolyEncoder
  States VersionNegotiationPB spqrAuthApi spqrHkdfWith spqrPolyApi
)
open LibsignalBinary.Proofs.Spqr.Defs (
  ChainOwn SpqrByteVecOwn VersionNegotiationPBOwn
  extMemcpySym spqrChainAddEpochSym spqrChainFromPbSym spqrChainIntoPbSym spqrStatesIntoPbSym
)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (SpqrFullLoadedCtx SpqrFullPlacement)
open LibsignalBinary.Proofs.Spqr.RawVec (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Spqr.ChainDefs (
  EpochSecretOwn SpqrChainCodeCtx chainFromAtom chainNewAtom dropChainAtom
)
open LibsignalBinary.Proofs.Spqr.ChainNewCore (chainNewPhysCost chainNewSlotsCost)
open LibsignalBinary.Proofs.Spqr.ChainNew (
  OptRefVnOwn chainFromPhysCost chainFromSlotsCost
)
open LibsignalBinary.Proofs.Spqr.ChainAddEpochPure (
  chainAddEpochPhysCost chainAddEpochSlotsCost
)
open LibsignalBinary.Proofs.Spqr.Chain (
  ChainExtDeps ChainLoadedCtx chain_add_epoch_ok chain_from_ok chain_from_pb_ok
  chain_into_pb_ok chain_new_ok
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryGrow (vecDequeGrowPhysCost)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDropChain (dropChainSpec drop_chain_atom_ok)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  dropGlueSpec polyDecoderIntoPbCallSpec polyEncoderIntoPbCallSpec statesIntoPbSpec
)
open LibsignalBinary.Proofs.Spqr.StatesIntoPbBase (
  statesIntoPbCt1Bounded statesIntoPbPhysNeed statesIntoPbSlotsNeed statesIntoPbStackNeed
)
open LibsignalBinary.Proofs.Spqr.StatesIntoPb (states_into_pb_sym_ok)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (optAllocPhysCost optAllocSlotsCost)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (OptVnRefOwn)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (opt_req_le_max_of_phys_avail)
open LibsignalBinary.Generated.Spqr (
  rNvMsk_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyEncoder7into_pbAtom
  rNvMsn_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyDecoder7into_pbAtom
)

private theorem keep_pure {P : SepProp} {φ : Prop} (h : P ⊢ ⌜φ⌝) : P ⊢ ⌜φ⌝ ∗ P := by
  rw [← pers_and_eq_sepConj]; exact sepAnd_intro h Entails.rfl

theorem states_into_pb_heapMax_ok {F : ShaCompress}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hpl : SpqrFullPlacement pl) (hctx : ctx ⊢ SpqrFullLoadedCtx pl)
    (encPhys : PolyEncoder → Nat) (encSlots : PolyEncoder → Nat)
    (decPhys : PolyDecoder → Nat) (decSlots : PolyDecoder → Nat)
    (encSN decSN aSN dSN : Nat)
    (hmc : ∀ bs, AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec .full bs))
    (hsh : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (hal : ∀ a s, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block a s aSN))
    (hde : ∀ p r a s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec m.Heap m.Block p r a s dSN))
    (henc : ∀ oP sP enc a s, oP.toNat + 0x38 ≤ 2 ^ 64 → oP.toNat % 8 = 0 →
      sP.toNat + 0x190 ≤ 2 ^ 64 → sP.toNat % 8 = 0 →
      AbiCallOk onExit
        (pl.atomAddr rNvMsk_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyEncoder7into_pbAtom.id)
        ctx (polyEncoderIntoPbCallSpec m.Heap m.Block oP sP enc a s (encPhys enc) (encSlots enc) encSN))
    (hdec : ∀ oP sP dec a s, oP.toNat + 0x28 ≤ 2 ^ 64 → oP.toNat % 8 = 0 →
      sP.toNat + 0x190 ≤ 2 ^ 64 → sP.toNat % 8 = 0 →
      AbiCallOk onExit
        (pl.atomAddr rNvMsn_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyDecoder7into_pbAtom.id)
        ctx (polyDecoderIntoPbCallSpec m.Heap m.Block oP sP dec a s (decPhys dec) (decSlots dec) decSN))
    (hheap : ∀ pa sa : Nat, m.Heap pa sa ⊢ ⌜pa ≤ MAX_MALLOC_REQ⌝)
    (selfPtr sretPtr : BitVec 64) (st : States spqrPolyApi (spqrAuthApi F)) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr spqrStatesIntoPbSym) ctx
      (statesIntoPbSpec m.Heap m.Block selfPtr sretPtr st pa sa
        (statesIntoPbPhysNeed encPhys decPhys st)
        (statesIntoPbSlotsNeed encSlots decSlots st)
        (statesIntoPbStackNeed encSN decSN aSN dSN)) := by
  intro rb cap hsp hneed
  have hcode : ctx ⊢ CodeAtomLoaded StatesIntoPbBase.statesIntoPbAtom pl :=
    Entails.trans hctx (by extract_loaded_ctx)
  have hjt : ctx ⊢ RODataAtomLoaded StatesIntoPbBase.statesIntoPbJtAtom pl :=
    Entails.trans hctx (by extract_loaded_ctx)
  refine Reaches.mono_pre
    (keep_pure (Entails.trans (by dsimp only [statesIntoPbSpec]; sep_cancel) (hheap pa sa)))
    (Reaches.pure_left fun hpa => ?_)
  refine Reaches.assert_pure (φ := statesIntoPbPhysNeed encPhys decPhys st ≤ pa)
    (by dsimp only [statesIntoPbSpec]; sep_frame) fun hphys => ?_
  have hct1 : statesIntoPbCt1Bounded st := by
    cases st with
    | ct1Sampled s =>
      dsimp only [statesIntoPbCt1Bounded]; dsimp only [statesIntoPbPhysNeed] at hphys
      exact opt_req_le_max_of_phys_avail
        (by dsimp [StatesIntoPbBase.optAllocPhysCost, optAllocPhysCost] at *; omega) hpa
    | ekReceivedCt1Sampled s =>
      dsimp only [statesIntoPbCt1Bounded]; dsimp only [statesIntoPbPhysNeed] at hphys
      exact opt_req_le_max_of_phys_avail
        (by dsimp [StatesIntoPbBase.optAllocPhysCost, optAllocPhysCost] at *; omega) hpa
    | ct1Acknowledged s =>
      dsimp only [statesIntoPbCt1Bounded]; dsimp only [statesIntoPbPhysNeed] at hphys
      exact opt_req_le_max_of_phys_avail
        (by dsimp [StatesIntoPbBase.optAllocPhysCost, optAllocPhysCost] at *; omega) hpa
    | _ => trivial
  exact states_into_pb_sym_ok m hpl.statesIntoPb encPhys encSlots decPhys decSlots
    encSN decSN aSN dSN selfPtr sretPtr st pa sa
    (statesIntoPbPhysNeed encPhys decPhys st)
    (statesIntoPbSlotsNeed encSlots decSlots st)
    (statesIntoPbStackNeed encSN decSN aSN dSN)
    hct1 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    hcode hjt hmc hsh hal hde henc hdec rb cap hsp hneed

private theorem reaches_false_of_ptsTo_ge60 {onExit : ProcessOutcome → Prop} {pc ptr : BitVec 64}
    {dq : Dfrac} {bs : List (BitVec 8)} {R : SepProp} {Q : BitVec 64 → SepProp}
    (hge : ¬ bs.length < 2 ^ 60) : Reaches onExit pc (ptsTo ptr dq bs ∗ R) Q :=
  Reaches_ptsTo_va_bound (fun h => hge (by simp [h]))
    fun hva => False.elim (hge (by unfold USER_VA_LIMIT at hva; omega))

private theorem reaches_false_of_byteVec_ge60 {onExit : ProcessOutcome → Prop}
    {block : BitVec 64 → Nat → SepProp} {pc vecPtr : BitVec 64}
    {dq : Dfrac} {bs : List (BitVec 8)} {R : SepProp} {Q : BitVec 64 → SepProp}
    (hge : ¬ bs.length < 2 ^ 60) :
    Reaches onExit pc (SpqrByteVecOwn block vecPtr dq bs ∗ R) Q := by
  unfold SpqrByteVecOwn; sym_open_inv as ⟨cap, _, _, _, _, _, _⟩
  have hc0 : cap ≠ 0 := by omega
  simp only [hc0, ↓reduceIte]
  exact Reaches.mono_pre (by sep_frame; exact Entails.rfl) (reaches_false_of_ptsTo_ge60 hge)

theorem chain_from_pb_top_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hpl : SpqrFullPlacement pl) (hctx : ctx ⊢ ChainLoadedCtx pl) (fs : Nat)
    (hde : ∀ p r a s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec m.Heap m.Block p r a s fs))
    (pbPtr sretPtr : BitVec 64) (pb : ChainPB) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr spqrChainFromPbSym) ctx
      (TopApiSpecs.chainFromPbSpec m.Heap m.Block pbPtr sretPtr pb pa sa 0 0 (256 + fs)) := by
  refine AbiCallOk.conseq
    (spec := ChainFromPbAfterBase.chainFromPbSpec m.Heap m.Block pbPtr sretPtr pb pa sa fs)
    (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_)
    (chain_from_pb_ok m pbPtr sretPtr pb pa sa fs hpl.chain hctx hde)
  · dsimp only [TopApiSpecs.chainFromPbSpec, ChainFromPbAfterBase.chainFromPbSpec]
    exact pure_sepConj_elim_left fun ⟨h0, h8, _, _, hs, _, _, _⟩ =>
      pure_sepConj_intro_left ⟨h0, h8, hs⟩ Entails.rfl
  · dsimp only [TopApiSpecs.chainFromPbSpec, ChainFromPbAfterBase.chainFromPbSpec]
    refine Entails.trans ?_ (sepExists_intro _ pa)
    refine Entails.trans ?_ (sepExists_intro _ sa)
    exact pure_sepConj_intro_left ⟨by omega, by omega⟩ (by sep_perm)

theorem chain_into_pb_top_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hpl : SpqrFullPlacement pl) (hctx : ctx ⊢ ChainLoadedCtx pl) (as_ fs : Nat)
    (hsh : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (hal : ∀ a s, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block a s as_))
    (hde : ∀ p r a s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec m.Heap m.Block p r a s fs))
    (selfPtr sretPtr : BitVec 64) (ch : Chain) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr spqrChainIntoPbSym) ctx
      (TopApiSpecs.chainIntoPbCallSpec m.Heap m.Block selfPtr sretPtr ch pa sa
        (optAllocPhysCost (112 * ch.links.length))
        (optAllocSlotsCost (112 * ch.links.length))
        (352 + as_ + fs)) := by
  refine AbiCallOk.conseq
    (spec := ChainIntoPbLoop.chainIntoPbSpec m.Heap m.Block selfPtr sretPtr ch pa sa as_ fs)
    (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_)
    (chain_into_pb_ok m selfPtr sretPtr ch pa sa as_ fs hpl.chain hctx hsh hal hde)
  · dsimp only [TopApiSpecs.chainIntoPbCallSpec, ChainIntoPbLoop.chainIntoPbSpec,
      ChainDefs.optAllocPhysCost, ChainDefs.optAllocSlotsCost,
      optAllocPhysCost, optAllocSlotsCost]
    exact pure_sepConj_elim_left fun ⟨h0, h8, _, _, hs, _, hm, hp, hsl⟩ =>
      pure_sepConj_intro_left ⟨h0, h8, hs, hm, hp, hsl⟩ Entails.rfl
  · dsimp only [TopApiSpecs.chainIntoPbCallSpec, ChainIntoPbLoop.chainIntoPbSpec,
      ChainDefs.optAllocPhysCost, ChainDefs.optAllocSlotsCost,
      optAllocPhysCost, optAllocSlotsCost]
    refine Entails.trans ?_ (sepExists_intro _ (pa - optAllocPhysCost (112 * ch.links.length)))
    refine Entails.trans ?_ (sepExists_intro _ (sa - optAllocSlotsCost (112 * ch.links.length)))
    exact pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩ (by sep_perm)

theorem chain_new_top_ok {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {cs hs as_ rs fs : Nat}
    (m : MallocngIface onExit pl) (hpl : SpqrFullPlacement pl) (hctx : ctx ⊢ ChainLoadedCtx pl)
    (deps : ChainExtDeps onExit pl ctx F m cs hs as_ rs fs)
    (sretPtr akPtr : BitVec 64) (dqAk : Dfrac) (ak : List (BitVec 8))
    (dir : Direction) (cp : ChainParamsPB) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr chainNewAtom.id) ctx
      (TopApiSpecs.chainNewSpec F m.Heap m.Block sretPtr akPtr dqAk ak dir cp pa sa
        chainNewPhysCost chainNewSlotsCost (368 + hs + as_ + rs)) := by
  refine AbiCallOk.conseq
    (spec := Chain.chainNewCallSpec F m.Heap m.Block dqAk sretPtr akPtr ak dir cp pa sa hs as_ rs)
    (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_)
    (chain_new_ok F m dqAk sretPtr akPtr ak dir cp pa sa hpl.chain hctx deps)
  · dsimp only [TopApiSpecs.chainNewSpec, Chain.chainNewCallSpec]
    exact pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, h4, h5, _, _, hs, _, _, ha, hp, hsl⟩ =>
      pure_sepConj_intro_left ⟨h0, h1, h2, h3, h4, h5, hs, ha, hp, hsl⟩ Entails.rfl
  · dsimp only [TopApiSpecs.chainNewSpec, Chain.chainNewCallSpec, ChainNewCore.chainNewSpec]
    refine Entails.trans ?_ (sepExists_intro _ (pa - chainNewPhysCost))
    refine Entails.trans ?_ (sepExists_intro _ (sa - chainNewSlotsCost))
    exact pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩ Entails.rfl

theorem chain_from_top_ok {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {cs hs as_ rs fs : Nat}
    (m : MallocngIface onExit pl) (hpl : SpqrFullPlacement pl) (hctx : ctx ⊢ ChainLoadedCtx pl)
    (deps : ChainExtDeps onExit pl ctx F m cs hs as_ rs fs)
    (sretPtr optChainPtr optVnPtr : BitVec 64) (dqVn : Dfrac)
    (optChain : Option ChainPB) (optVn : Option VersionNegotiationPB) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr chainFromAtom.id) ctx
      (TopApiSpecs.chainFromSpec F m.Heap m.Block sretPtr optChainPtr optVnPtr dqVn
        optChain optVn pa sa (chainFromPhysCost optChain optVn)
        (chainFromSlotsCost optChain optVn) (400 + hs + as_ + rs + fs)) := by
  cases optVn with
  | none =>
    refine AbiCallOk.conseq
      (spec := ChainNew.chainFromSpec F m.Heap m.Block dqVn sretPtr optChainPtr optVnPtr
        optChain none pa sa hs as_ rs fs)
      (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_)
      (chain_from_ok F m dqVn sretPtr optChainPtr optVnPtr optChain none pa sa hpl.chain hctx deps)
    · dsimp only [TopApiSpecs.chainFromSpec, ChainNew.chainFromSpec, OptVnRefOwn, OptRefVnOwn]
      refine pure_sepConj_elim_left fun ⟨h0, h1, h2, _, _, hs58, _, _, _, hp, hsl⟩ =>
        pure_sepConj_intro_left ⟨h0, h1, h2, hs58, hp, hsl⟩ (by sep_perm)
    · dsimp only [TopApiSpecs.chainFromSpec, ChainNew.chainFromSpec, OptVnRefOwn, OptRefVnOwn]
      refine Entails.trans ?_ (sepExists_intro _ (pa - chainFromPhysCost optChain none))
      refine Entails.trans ?_ (sepExists_intro _ (sa - chainFromSlotsCost optChain none))
      exact pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩ (by sep_perm)
  | some vn =>
    by_cases hlt : vn.authKey.length < 2 ^ 60
    · apply AbiCallOk.of_exact_stack; intro rb hsp
      dsimp only [TopApiSpecs.chainFromSpec, OptVnRefOwn]
      refine Reaches.assert_pure (φ := optVnPtr.toNat % 8 = 0)
        (by sep_frame) fun hvn_al => ?_
      have hok : AbiCallOk onExit (pl.atomAddr chainFromAtom.id) ctx
          (TopApiSpecs.chainFromSpec F m.Heap m.Block sretPtr optChainPtr optVnPtr dqVn
            optChain (some vn) pa sa (chainFromPhysCost optChain (some vn))
            (chainFromSlotsCost optChain (some vn)) (400 + hs + as_ + rs + fs)) := by
        refine AbiCallOk.conseq
          (spec := ChainNew.chainFromSpec F m.Heap m.Block dqVn sretPtr optChainPtr optVnPtr
            optChain (some vn) pa sa hs as_ rs fs)
          (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_)
          (chain_from_ok F m dqVn sretPtr optChainPtr optVnPtr optChain (some vn)
            pa sa hpl.chain hctx deps)
        · dsimp only [TopApiSpecs.chainFromSpec, ChainNew.chainFromSpec, OptVnRefOwn, OptRefVnOwn]
          refine pure_sepConj_elim_left fun ⟨h0, h1, h2, _, _, hs58, _, _, _, hp, hsl⟩ => ?_
          refine Entails.trans (by sep_perm : _ ⊢
            ⌜optVnPtr ≠ 0#64 ∧ optVnPtr.toNat % 8 = 0⌝ ∗
              (ptsToUninit sretPtr 88 ∗ Defs.OptChainPBOwn m.Block optChainPtr .full optChain ∗
                VersionNegotiationPBOwn m.Block optVnPtr dqVn vn ∗ m.Heap pa sa)) ?_
          refine pure_sepConj_elim_left fun ⟨hvn_nz, _⟩ => ?_
          have hvn_p : optVnPtr ≠ 0#64 ∧ vn.authKey.length < 2 ^ 60 := ⟨hvn_nz, hlt⟩
          exact pure_sepConj_intro_left ⟨h0, h1, h2, hs58, hp, hsl⟩
            (Entails.trans (pure_sepConj_intro_left hvn_p Entails.rfl) (by sep_perm))
        · dsimp only [TopApiSpecs.chainFromSpec, ChainNew.chainFromSpec, OptVnRefOwn, OptRefVnOwn]
          refine Entails.trans (by sep_perm : _ ⊢
            ⌜optVnPtr ≠ 0#64 ∧ vn.authKey.length < 2 ^ 60⌝ ∗
              (Defs.ChainResultOwn m.Block sretPtr .full
                  (CryptoVerification.LibsignalSpqrV1.chainFrom (spqrHkdfWith F) optChain (some vn)) ∗
                ptsToUninit optChainPtr 80 ∗
                VersionNegotiationPBOwn m.Block optVnPtr dqVn vn ∗
                m.Heap (pa - chainFromPhysCost optChain (some vn))
                  (sa - chainFromSlotsCost optChain (some vn)))) ?_
          refine pure_sepConj_elim_left fun ⟨hvn_nz, _⟩ => ?_
          have hvn_q : optVnPtr ≠ 0#64 ∧ optVnPtr.toNat % 8 = 0 := ⟨hvn_nz, hvn_al⟩
          refine Entails.trans ?_ (sepExists_intro _ (pa - chainFromPhysCost optChain (some vn)))
          refine Entails.trans ?_ (sepExists_intro _ (sa - chainFromSlotsCost optChain (some vn)))
          exact pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩
            (Entails.trans (pure_sepConj_intro_left hvn_q Entails.rfl) (by sep_perm))
      exact hok rb _ hsp (Nat.le_refl _)
    · apply AbiCallOk.of_exact_stack; intro _ _
      dsimp only [TopApiSpecs.chainFromSpec, OptVnRefOwn]
      sym_open_inv [VersionNegotiationPBOwn]
      exact Reaches.mono_pre (by sep_frame; exact Entails.rfl) (reaches_false_of_byteVec_ge60 hlt)

theorem chain_add_epoch_top_ok {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {cs hs as_ rs fs : Nat}
    (m : MallocngIface onExit pl) (hpl : SpqrFullPlacement pl) (hctx : ctx ⊢ ChainLoadedCtx pl)
    (deps : ChainExtDeps onExit pl ctx F m cs hs as_ rs fs) (hstk_pad : 80 ≤ hs + fs)
    (hheap : ∀ pa sa : Nat, m.Heap pa sa ⊢ ⌜pa ≤ MAX_MALLOC_REQ⌝)
    (selfPtr esPtr : BitVec 64) (ch ch' : Chain) (es : EpochSecret) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr spqrChainAddEpochSym) ctx
      (TopApiSpecs.chainAddEpochSpec F m.Heap m.Block selfPtr esPtr ch ch' es pa sa
        (chainAddEpochPhysCost ch.links.length)
        (chainAddEpochSlotsCost ch.links.length)
        (256 + hs + as_ + rs + fs)) := by
  by_cases hnr : ch.nextRoot.length < 2 ^ 60
  · by_cases hes : es.secret.length < 2 ^ 60
    · intro rb cap hsp hneed
      refine Reaches.mono_pre
        (keep_pure (Entails.trans (by dsimp only [TopApiSpecs.chainAddEpochSpec]; sep_cancel)
          (hheap pa sa)))
        (Reaches.pure_left fun hpa => ?_)
      refine Reaches.assert_pure (φ := ch.addEpoch (spqrHkdfWith F) es = .ok ch' ∧
          chainAddEpochPhysCost ch.links.length ≤ pa)
        (by
          dsimp only [TopApiSpecs.chainAddEpochSpec]
          sep_frame
          exact ⟨hpure.2.2.2.2.2.2.2.2.1, hpure.2.2.2.2.2.2.2.2.2.1⟩) fun ⟨hadd, hphys⟩ => ?_
      have hcur_ne : ch.currentEpoch ≠ 0xffffffffffffffff#64 := by
        intro h; simp [Chain.addEpoch, h] at hadd
      have hep_eq : es.epoch = ch.currentEpoch + 1#64 := by
        by_contra h
        have hb : (es.epoch != ch.currentEpoch + 1#64) = true := bne_iff_ne.mpr h
        simp [Chain.addEpoch, hcur_ne, hb] at hadd
      have hgrow_max : 112 * rawVecGrowOneCap ch.links.length ≤ MAX_MALLOC_REQ := by
        have hv : optAllocPhysCost (112 * rawVecGrowOneCap ch.links.length) ≤ pa := by
          dsimp only [chainAddEpochPhysCost, vecDequeGrowPhysCost, reallocPhysCost,
            optAllocPhysCost] at hphys ⊢
          split_ifs at hphys ⊢ <;> omega
        exact opt_req_le_max_of_phys_avail hv hpa
      have hok : AbiCallOk onExit (pl.symAddr spqrChainAddEpochSym) ctx
          (TopApiSpecs.chainAddEpochSpec F m.Heap m.Block selfPtr esPtr ch ch' es pa sa
            (chainAddEpochPhysCost ch.links.length)
            (chainAddEpochSlotsCost ch.links.length)
            (256 + hs + as_ + rs + fs)) := by
        refine AbiCallOk.conseq
          (spec := ChainAddEpochPure.chainAddEpochSpec F m.Heap m.Block selfPtr esPtr ch es
            pa sa hs as_ rs fs)
          (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_)
          (chain_add_epoch_ok F m selfPtr esPtr ch es pa sa hpl.chain hctx deps hstk_pad)
        · dsimp only [TopApiSpecs.chainAddEpochSpec, ChainAddEpochPure.chainAddEpochSpec]
          refine pure_sepConj_elim_left fun ⟨h0, h1, _, _, _, _, _, _, _, hp, hsl⟩ =>
            pure_sepConj_intro_left ⟨h0, h1, hcur_ne, hep_eq, hnr, hes, hgrow_max, hp, hsl⟩
              Entails.rfl
        · dsimp only [TopApiSpecs.chainAddEpochSpec, ChainAddEpochPure.chainAddEpochSpec]
          refine pure_sepConj_elim_left fun hadd' => ?_
          have heq : _ = ch' := Except.ok.inj (hadd'.symm.trans hadd)
          rw [heq]
          refine Entails.trans ?_ (sepExists_intro _ (pa - chainAddEpochPhysCost ch.links.length))
          refine Entails.trans ?_ (sepExists_intro _ (sa - chainAddEpochSlotsCost ch.links.length))
          exact pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩ Entails.rfl
      exact hok rb cap hsp hneed
    · apply AbiCallOk.of_exact_stack; intro _ _
      dsimp only [TopApiSpecs.chainAddEpochSpec]; sym_open_inv [EpochSecretOwn]
      exact Reaches.mono_pre (by sep_frame; exact Entails.rfl) (reaches_false_of_byteVec_ge60 hes)
  · apply AbiCallOk.of_exact_stack; intro _ _
    dsimp only [TopApiSpecs.chainAddEpochSpec]; sym_open_inv [ChainOwn]
    exact Reaches.mono_pre (by sep_frame; exact Entails.rfl) (reaches_false_of_byteVec_ge60 hnr)

theorem drop_chain_top_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hpl : SpqrFullPlacement pl) (hctx : ctx ⊢ SpqrChainCodeCtx pl) (fs : Nat)
    (hde : ∀ p r a s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec m.Heap m.Block p r a s fs))
    (ptr : BitVec 64) (ch : Chain) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr dropChainAtom.id) ctx
      (dropGlueSpec m.Heap ptr 88 (ChainOwn m.Block ptr .full ch) pa sa (80 + fs)) := by
  refine AbiCallOk.conseq
    (spec := dropChainSpec m.Heap m.Block ptr ch pa sa fs)
    (Nat.le_refl _)
    (fun _ => by
      dsimp only [dropGlueSpec, dropChainSpec]
      exact pure_sepConj_elim_left fun ⟨h0, _⟩ => pure_sepConj_intro_left h0 Entails.rfl)
    (fun _ _ => by
      dsimp only [dropGlueSpec, dropChainSpec]
      refine Entails.trans ?_ (sepExists_intro _ pa)
      exact pure_sepConj_intro_left (Nat.le_refl _) Entails.rfl)
    (drop_chain_atom_ok m ptr ch pa sa fs hpl.chain hctx hde)

end LibsignalBinary.Proofs.Spqr.PoolAlloc5a2
