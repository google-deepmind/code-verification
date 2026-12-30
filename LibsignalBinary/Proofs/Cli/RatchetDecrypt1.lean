/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib.Arm64 -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import VerifiedLibraries.RustStd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SmallClonePool1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SmallClonePool2 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.SmallClonePool
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1

/-!
# `libsignal_cli_ratchet::decrypt_signal` Small Pool & Layout Helpers (`Cli.RatchetDecrypt1`)

Session-wide small-allocation pool interface (`RatchetSmallPool`) and pure memory-layout /
arithmetic helpers shared across the ProofLib V5 `Cli.RatchetDecrypt*` modules for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.RatchetDecrypt1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (GName Dfrac AbiCallOk SepProp SepPersistent Entails
  emp emp_sepConj sepConj_emp sepConj_assoc sepConj_comm sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left sepExists_intro sepExists_elim sepImp_intro sepImp_mp
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsTo_append)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt)
open VerifiedLibraries.Mallocng (MallocngIface MallocngPlacement mkMallocngIfaceGib2)
open VerifiedLibraries.RustStd (rustAllocSym rdlAllocSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own ProtoChainData ProtoChainOwn
  VecProtoChainOwn ProtoSessionData)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a (mallocngWithFrame abiCallOk_frame_conseq)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmPlacement CliHrmLoadedCtx CliRatchetDecryptLoadedCtx cliHrmLoadedCtx_to_ratchetDecrypt
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressOwn CliAddressRef)
open LibsignalBinary.Proofs.Cli.RatchetDefs (chainCloneAtom
  vecU8ClonePhysCost vecU8CloneSlotsCost
  amortizedOptChainClonePhys amortizedOptChainCloneSlots
  amortizedVecChainClonePhys amortizedVecChainCloneSlots)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp pack_rustVecU8Src)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (split_ptsTo_word64 split_ptsTo_word128)
open LibsignalBinary.Proofs.Cli.SmallClonePool1 (SMALL_POOL_ENTRY_PHYS SMALL_POOL_ENTRY_SLOTS)
open LibsignalBinary.Proofs.Cli.SmallClonePool2 (amortizedChainCloneSpec)
open LibsignalBinary.Proofs.Cli.SmallClonePool (SmallClonePoolHeap smallClonePoolHeap_mono
  enter_smallClonePool exit_smallClonePool rust_alloc_std_small_pool_in_runtime_ctx
  chain_clone_small_pool_rd_ok)

/-! ## 1. Session-Wide Small-Allocation Pool Interface (`RatchetSmallPool`) -/

structure RatchetSmallPoolFor (PoolHeap : Nat → Nat → SepProp) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl) : Prop where
  mono : ∀ {pa' pa0 sa' sa0}, pa' ≤ pa0 → sa' ≤ sa0 → PoolHeap pa0 sa0 ⊢ PoolHeap pa' sa'
  enter : ∀ pa sa, m.Heap (pa + SMALL_POOL_ENTRY_PHYS) (sa + SMALL_POOL_ENTRY_SLOTS) ⊢ PoolHeap pa sa
  exit : ∀ pa sa, PoolHeap pa sa ⊢ m.Heap pa sa
  alloc_std_ok : ∀ pa sa,
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec PoolHeap m.Block pa sa m.mallocStackNeed)
  chain_clone_ok : ∀ srcBlock sretPtr srcPtr dq ch pa sa,
    AbiCallOk onExit (pl.atomAddr chainCloneAtom.id) ctx
      (amortizedChainCloneSpec PoolHeap m.Block srcBlock sretPtr srcPtr dq ch pa sa m.mallocStackNeed)

@[expose] def RatchetSmallPool (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl) : Prop :=
  ∃ PoolHeap : Nat → Nat → SepProp, RatchetSmallPoolFor PoolHeap onExit pl ctx m

theorem ratchetSmallPool_of_ratchetDecrypt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    RatchetSmallPool onExit pl ctx (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) :=
  ⟨SmallClonePoolHeap γ pl,
   { mono := smallClonePoolHeap_mono, enter := enter_smallClonePool γ pl, exit := exit_smallClonePool γ pl
     alloc_std_ok := fun pa sa =>
       rust_alloc_std_small_pool_in_runtime_ctx hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ hpl.runtime hrt hm pa sa
     chain_clone_ok := fun srcBlock sretPtr srcPtr dq ch pa sa =>
       chain_clone_small_pool_rd_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ srcBlock sretPtr srcPtr dq ch pa sa hpl hctx hrt hm }⟩

theorem ratchetSmallPool_of_mkMallocngIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    RatchetSmallPool onExit pl ctx (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) :=
  ratchetSmallPool_of_ratchetDecrypt hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ hpl
    (cliHrmLoadedCtx_to_ratchetDecrypt hctx) hrt hm

theorem ratchetSmallPool_withFrame {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hp : RatchetSmallPool onExit pl ctx m) (R : SepProp) :
    RatchetSmallPool onExit pl ctx (mallocngWithFrame m R) := by
  rcases hp with ⟨PoolHeap, hpFor⟩
  exact ⟨fun pa sa => PoolHeap pa sa ∗ R,
    { mono := fun hp' hs' => sepConj_mono_left R (hpFor.mono hp' hs')
      enter := fun pa sa => sepConj_mono_left R (hpFor.enter pa sa)
      exit := fun pa sa => sepConj_mono_left R (hpFor.exit pa sa)
      alloc_std_ok := fun pa sa =>
        abiCallOk_frame_conseq R (hpFor.alloc_std_ok pa sa) (Nat.le_refl _)
          (fun _ => Entails.of_eq (by dsimp only [rdlAllocSpec, mallocngWithFrame]; sep_perm))
          (fun _ _ => Entails.of_eq (by dsimp only [rdlAllocSpec, mallocngWithFrame]; sep_perm))
      chain_clone_ok := fun srcBlock sretPtr srcPtr dq ch pa sa =>
        abiCallOk_frame_conseq R (hpFor.chain_clone_ok srcBlock sretPtr srcPtr dq ch pa sa) (Nat.le_refl _)
          (fun _ => Entails.of_eq (by dsimp only [amortizedChainCloneSpec, mallocngWithFrame]; sep_perm))
          (fun _ _ => Entails.of_eq (by dsimp only [amortizedChainCloneSpec, mallocngWithFrame]; sep_perm)) }⟩

/-! ## 2. Pure Word, Ownership, & Clone Budget Helpers -/

theorem sepImp_mp_swap (P Q : SepProp) : P ∗ (P -∗ Q) ⊢ Q :=
  Entails.trans (Entails.of_eq (sepConj_comm P (P -∗ Q))) (sepImp_mp P Q)

theorem cliAddressOwn_as_ref (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    (nameBytes : List (BitVec 8)) (devId : BitVec 8) :
    CliAddressOwn block ptr dq nameBytes devId ⊢ CliAddressRef block ptr dq nameBytes devId ∗
      (CliAddressRef block ptr dq nameBytes devId -∗ CliAddressOwn block ptr dq nameBytes devId) := by
  unfold CliAddressOwn CliAddressRef
  refine sepExists_elim fun pad7 => pure_sepConj_elim_left fun ⟨hbnd, hl7⟩ => ?_
  have hp : (RustVecU8Own block ptr dq nameBytes ∗ ptsToU8 (ptr + 24#64) dq devId ∗
      ptsTo (ptr + 25#64) dq pad7) =
      ((RustVecU8Own block ptr dq nameBytes ∗ ptsToU8 (ptr + 24#64) dq devId) ∗
        ptsTo (ptr + 25#64) dq pad7) := by sep_perm
  rw [hp, pure_eq_emp hbnd, emp_sepConj]; refine sepConj_mono_right _ (sepImp_intro ?_)
  refine Entails.trans ?_ (sepExists_intro _ pad7); rw [pure_eq_emp ⟨hbnd, hl7⟩, emp_sepConj]; sep_perm

theorem leBytes32_word32_exact {xs : List (BitVec 8)} (h : xs.length = 4) :
    leBytes32 (word32OfBytesLE xs 0) = xs := by
  rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega)]; simp [h]

theorem split_ptsTo_word32 (p : BitVec 64) {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = 4 + n) (hbnd : 4 + n ≤ 2 ^ 64 := by decide) :
    ptsTo p .full bs = (ptsToU32 p .full (word32OfBytesLE bs 0) ∗ ptsTo (p + 4#64) .full (bs.drop 4)) := by
  have htake : bs = bs.take 4 ++ bs.drop 4 := (List.take_append_drop 4 bs).symm
  have htlen : (bs.take 4).length = 4 := by simp [hlen]
  have hdlen : (bs.drop 4).length = n := by simp [hlen]
  conv_lhs => rw [htake]; rw [ptsTo_append (by rw [htlen, hdlen]; exact hbnd), htlen]
  have hw : word32OfBytesLE (bs.take 4) 0 = word32OfBytesLE bs 0 := by
    have h1 := leBytes32_word32_exact htlen
    have h2 : leBytes32 (word32OfBytesLE bs 0) = bs.take 4 := by
      rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero]
    simpa [AtomSep.Pure.word32OfBytesLE_leBytes32] using congrArg (fun l => word32OfBytesLE l 0) (h1.trans h2.symm)
  rw [show p + BitVec.ofNat 64 4 = p + 4#64 from rfl, ← leBytes32_word32_exact htlen, hw]; rfl

theorem ptsToU32_pair_u64 (p : BitVec 64) (w : BitVec 64) :
    (ptsToU32 p .full (w.truncate 32) ∗ ptsToU32 (p + 4#64) .full ((w >>> 32).truncate 32)) = ptsToU64 p .full w := by
  dsimp only [ptsToU32, ptsToU64]
  have hbytes : leBytes32 (w.truncate 32) ++ leBytes32 ((w >>> 32).truncate 32) = leBytes64 w := by
    unfold leBytes32 leBytes64; simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (apply BitVec.eq_of_getLsbD_eq; intro i hi;
       simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
         hi, show i < 32 by omega, show 8 + i < 32 by omega, show 16 + i < 32 by omega,
         show 24 + i < 32 by omega, Nat.zero_add, decide_true, Bool.true_and])
    all_goals (congr 1; omega)
  have h1 : (leBytes32 (w.truncate 32)).length = 4 := rfl
  have h2 : (leBytes32 ((w >>> 32).truncate 32)).length = 4 := rfl
  rw [← hbytes, ptsTo_append (addr := p) (by rw [h1, h2]; decide), h1]

@[expose] def Words96At (p : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ptsToU128 p .full (word128OfBytesLE bs 0) ∗ ptsToU128 (p + 0x10#64) .full (word128OfBytesLE (bs.drop 0x10) 0) ∗
  ptsToU128 (p + 0x20#64) .full (word128OfBytesLE (bs.drop 0x20) 0) ∗ ptsToU128 (p + 0x30#64) .full (word128OfBytesLE (bs.drop 0x30) 0) ∗
  ptsToU128 (p + 0x40#64) .full (word128OfBytesLE (bs.drop 0x40) 0) ∗ ptsToU128 (p + 0x50#64) .full (word128OfBytesLE (bs.drop 0x50) 0)

theorem ptsTo_eq_words96 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 96) :
    ptsTo p .full bs = Words96At p bs := by
  dsimp only [Words96At]
  rw [split_ptsTo_word128 p (n := 80) hl, split_ptsTo_word128 (p + 16#64) (n := 64) (by simp [hl]),
      split_ptsTo_word128 ((p + 16#64) + 16#64) (n := 48) (by simp [hl]),
      split_ptsTo_word128 (((p + 16#64) + 16#64) + 16#64) (n := 32) (by simp [hl]),
      split_ptsTo_word128 ((((p + 16#64) + 16#64) + 16#64) + 16#64) (n := 16) (by simp [hl]),
      split_ptsTo_word128 (((((p + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (n := 0) (by simp [hl]),
      show ((((((bs.drop 16).drop 16).drop 16).drop 16).drop 16).drop 16) = [] by simp [hl], AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

@[expose] def Words104At (p : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  Words96At p (bs.take 96) ∗ ptsToU64 (p + 0x60#64) .full (word64OfBytesLE (bs.drop 0x60) 0)

theorem ptsTo_eq_words104 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 104) :
    ptsTo p .full bs = Words104At p bs := by
  have hbs : bs = bs.take 96 ++ bs.drop 96 := (List.take_append_drop 96 bs).symm
  have happ := ptsTo_append (addr := p) (dq := .full) (bs1 := bs.take 96) (bs2 := bs.drop 96) (by simp [hl])
  rw [← hbs, show BitVec.ofNat 64 (bs.take 96).length = 0x60#64 by simp [hl]] at happ
  rw [happ, ptsTo_eq_words96 p (by simp [hl]), split_ptsTo_word64 (p + 0x60#64) (n := 0) (by simp [hl]),
      show (bs.drop 96).drop 8 = [] by simp [hl], AtomSep.ptsTo_nil, sepConj_emp]; rfl

theorem peek_rustVecU8_len (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (bs : List (BitVec 8)) :
    RustVecU8Own block p .full bs ⊢
      ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      (ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) -∗ RustVecU8Own block p .full bs) := by
  unfold RustVecU8Own; refine sepExists_elim fun c => sepExists_elim fun b => pure_sepConj_elim_left fun hp => ?_
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToU64 (p + 16#64) .full _ ∗ _)
    (sepConj_mono_right _ (sepImp_intro ?_))
  refine Entails.trans ?_ (sepExists_intro _ c); refine Entails.trans ?_ (sepExists_intro _ b)
  rw [pure_eq_emp hp, emp_sepConj]; sep_perm

theorem unpack_rustVecU8_nonempty (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (bs : List (BitVec 8)) (hne0 : bs.length ≠ 0) :
    RustVecU8Own block p .full bs ⊢
      ∃ₛ buf : BitVec 64, ⌜buf.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsToU64 (p + 8#64) .full buf ∗ ptsTo buf .full bs ∗
        ((ptsToU64 (p + 8#64) .full buf ∗ ptsTo buf .full bs) -∗ RustVecU8Own block p .full bs) := by
  conv_lhs => unfold RustVecU8Own
  refine sepExists_elim fun cap => sepExists_elim fun buf => pure_sepConj_elim_left fun ⟨hp24, hle, hc63, hne, hbnd⟩ => ?_
  have hcap_ne : cap ≠ 0 := by omega
  simp only [hcap_ne, ↓reduceIte]; refine Entails.trans ?_ (sepExists_intro _ buf)
  rw [pure_eq_emp (show buf.toNat + bs.length ≤ 2 ^ 64 by omega), emp_sepConj]
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToU64 (p + 8#64) .full buf ∗ _)
    (sepConj_mono_right _ (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsTo buf .full bs ∗ _)
      (sepConj_mono_right _ (sepImp_intro ?_))))
  have hpack := pack_rustVecU8Src (block := block) (ptr := p) (bufPtr := buf) (dq := .full) (cap := cap) (bs := bs)
    ⟨hp24, hle, hc63, hne, hbnd⟩
  simp only [hcap_ne, ↓reduceIte] at hpack; refine Entails.trans ?_ hpack; sep_perm

theorem unpack_rustVecU8_full (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (bs : List (BitVec 8)) (hne0 : bs.length ≠ 0) :
    RustVecU8Own block p .full bs ⊢
      ∃ₛ buf : BitVec 64, ⌜buf.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 (p + 8#64) .full buf ∗ ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo buf .full bs ∗
        ((ptsToU64 (p + 8#64) .full buf ∗ ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo buf .full bs) -∗
          RustVecU8Own block p .full bs) := by
  conv_lhs => unfold RustVecU8Own
  refine sepExists_elim fun cap => sepExists_elim fun buf => pure_sepConj_elim_left fun ⟨hp24, hle, hc63, hne, hbnd⟩ => ?_
  have hcap_ne : cap ≠ 0 := by omega
  simp only [hcap_ne, ↓reduceIte]; refine Entails.trans ?_ (sepExists_intro _ buf)
  rw [pure_eq_emp (show buf.toNat + bs.length ≤ 2 ^ 64 by omega), emp_sepConj]
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToU64 (p + 8#64) .full buf ∗ _)
    (sepConj_mono_right _ (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ _)
      (sepConj_mono_right _ (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsTo buf .full bs ∗ _)
        (sepConj_mono_right _ (sepImp_intro ?_))))))
  have hpack := pack_rustVecU8Src (block := block) (ptr := p) (bufPtr := buf) (dq := .full) (cap := cap) (bs := bs)
    ⟨hp24, hle, hc63, hne, hbnd⟩
  simp only [hcap_ne, ↓reduceIte] at hpack; refine Entails.trans ?_ hpack; sep_perm

theorem peek_vecProtoChain_len (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (chs : List ProtoChainData) :
    VecProtoChainOwn block p .full chs ⊢
      ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 chs.length) ∗
      (ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 chs.length) -∗ VecProtoChainOwn block p .full chs) := by
  unfold VecProtoChainOwn; refine sepExists_elim fun c => sepExists_elim fun b => pure_sepConj_elim_left fun hp => ?_
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToU64 (p + 16#64) .full _ ∗ _)
    (sepConj_mono_right _ (sepImp_intro ?_))
  refine Entails.trans ?_ (sepExists_intro _ c); refine Entails.trans ?_ (sepExists_intro _ b)
  rw [pure_eq_emp hp, emp_sepConj]; sep_perm

theorem protoChain_peek_cap (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (ch : ProtoChainData) :
    ProtoChainOwn block p .full ch ⊢
      ∃ₛ cap : Nat, ⌜cap < 2 ^ 63⌝ ∗ ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
        (ptsToU64 p .full (BitVec.ofNat 64 cap) -∗ ProtoChainOwn block p .full ch) := by
  dsimp only [ProtoChainOwn]; refine pure_sepConj_elim_left fun hp104 => ?_
  let Tail3 := RustVecU8Own block (p + 24#64) .full ch.senderRatchetKeyPrivate ∗
    Protocol.DefsLayout.VecProtoMessageKeyOwn block (p + 48#64) .full ch.messageKeys ∗
    Protocol.DefsLayout.OptProtoChainKeyOwn block (p + 72#64) .full ch.chainKey
  change RustVecU8Own block p .full ch.senderRatchetKey ∗ Tail3 ⊢ _; dsimp only [RustVecU8Own]
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun cap => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun buf => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hp24 => Entails.trans ?_ (sepExists_intro _ cap)
  rw [pure_eq_emp hp24.2.2.1, emp_sepConj]
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ _)
    (sepConj_mono_right _ (sepImp_intro ?_))
  rw [pure_eq_emp hp104, emp_sepConj]; change _ ⊢ RustVecU8Own block p .full ch.senderRatchetKey ∗ Tail3
  dsimp only [RustVecU8Own]
  rw [AtomSep.sepExists_sepConj_left]; refine Entails.trans ?_ (sepExists_intro _ cap)
  rw [AtomSep.sepExists_sepConj_left]; refine Entails.trans ?_ (sepExists_intro _ buf)
  rw [sepConj_assoc, pure_eq_emp hp24, emp_sepConj]; sep_perm

@[expose] def ppkIdTag (optId : Option (BitVec 32)) : BitVec 32 :=
  match optId with | none => 0#32 | some _ => 1#32

@[expose] def ppkIdVal (optId : Option (BitVec 32)) (padId : List (BitVec 8)) : BitVec 32 :=
  match optId with | none => word32OfBytesLE padId 0 | some id => id

theorem ppkIdField_pack (r : BitVec 64) (optId : Option (BitVec 32)) (padId : List (BitVec 8))
    (h4 : padId.length = 4) :
    (ptsToU32 r .full (ppkIdTag optId) ∗ ptsToU32 (r + 4#64) .full (ppkIdVal optId padId)) ⊢
    (match optId with
     | none => ∃ₛ padId : List (BitVec 8), ⌜padId.length = 4⌝ ∗ ptsToU32 r .full 0#32 ∗ ptsTo (r + 4#64) .full padId
     | some id => ptsToU32 r .full 1#32 ∗ ptsToU32 (r + 4#64) .full id) := by
  cases optId with
  | none =>
    refine Entails.trans ?_ (sepExists_intro _ padId); rw [pure_eq_emp h4, emp_sepConj]
    dsimp only [ppkIdTag, ppkIdVal, ptsToU32]; rw [leBytes32_word32_exact h4]; exact Entails.rfl
  | some id => exact Entails.rfl

@[expose] def stage1aPhys (sd : ProtoSessionData) : Nat :=
  vecU8ClonePhysCost sd.localIdentityPublic + vecU8ClonePhysCost sd.remoteIdentityPublic + vecU8ClonePhysCost sd.rootKey

@[expose] def stage1aSlots (sd : ProtoSessionData) : Nat :=
  vecU8CloneSlotsCost sd.localIdentityPublic + vecU8CloneSlotsCost sd.remoteIdentityPublic + vecU8CloneSlotsCost sd.rootKey

@[expose] def stage1Phys (sd : ProtoSessionData) : Nat :=
  stage1aPhys sd + amortizedOptChainClonePhys sd.senderChain + amortizedVecChainClonePhys sd.receiverChains

@[expose] def stage1Slots (sd : ProtoSessionData) : Nat :=
  stage1aSlots sd + amortizedOptChainCloneSlots sd.senderChain + amortizedVecChainCloneSlots sd.receiverChains

end LibsignalBinary.Proofs.Cli.RatchetDecrypt1
