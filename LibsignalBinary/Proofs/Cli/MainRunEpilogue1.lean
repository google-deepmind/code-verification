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
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.MainRunBundleLeaves

/-!
# Shared Postcondition Packing, `StoresOwn` Drop Alignment, & `RawHeapBuf` Helpers (`Cli.MainRunEpilogue1`)

Pure separation-logic and `bupd`/`Reaches` helpers shared across the ProofLib V5
`libsignal_cli::run` proofs (`MainRunEpilogue`, `MainRun1*`, `MainRunInit*`,
`MainRunSend`, `MainRunRecv*`, `MainRun`) and `MainRunReloc2` (`RawHeapBuf`,
`reaches_vecTail_to_raw`). Zero `sym_*` tactics.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunEpilogue1

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (
  SepProp Dfrac Entails Reaches
  emp ptsTo ptsToU64 ptsToUninit ptsTo_nil
  fsTreeOwn
  bupd_intro bupd_mono bupd_frame_r bupd_sep_pair
  sepExists_intro sepExists_elim sepConj_assoc sepConj_mono_left
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustBoxSliceOwn RustVecU8Own
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  DirEntrySliceOwn DirOwn StoresState StoresOwn CliRunResultOwn CliHwStorageInv
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (HrmEval)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  reaches_forget_ptsTo reaches_merge_uninit
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  VecU8Tail rustVecU8Own_open_slice
)
open LibsignalBinary.Proofs.Cli.MainRunBundleLeaves (
  reaches_mat_uninit
)

attribute [local irreducible] CliHwStorageInv

/-! ## 1. `RunSpecPost` & `StoresOwn` Drop-Alignment Helpers -/

/-- Spatial postcondition of `cliRunSpec` (`rfl`-aligned with `HrmSpecs.cliRunSpec`). -/
@[expose] def RunSpecPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (sretPtr callPtr storesPtr inputPtr : BitVec 64)
    (dqIn dqFs dqTape : Dfrac)
    (tree : FsTree)
    (input : List (BitVec 8))
    (physFloor slotsFloor : Nat)
    (res : HrmEval (StoresState × List (BitVec 8))) : SepProp :=
  match res with
  | .panic => ⌜False⌝
  | .err =>
    ∃ₛ (pa sa : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
      ⌜physFloor ≤ pa ∧ slotsFloor ≤ sa⌝ ∗
      CliRunResultOwn pl m.Block sretPtr none ∗ ptsToUninit callPtr 56 ∗ ptsToUninit storesPtr 320 ∗
      ptsTo inputPtr dqIn input ∗ CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa sa
  | .ok (st', out) =>
    ∃ₛ (pa sa : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
      ⌜physFloor ≤ pa ∧ slotsFloor ≤ sa⌝ ∗
      CliRunResultOwn pl m.Block sretPtr (some (st', out)) ∗ ptsToUninit callPtr 56 ∗ ptsToUninit storesPtr 320 ∗
      ptsTo inputPtr dqIn input ∗ CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa sa

/-- Invariant pass-through resources across `run` return assembly. -/
@[expose] def RunPassthroughFrame (pl : LinkPlacement)
    (callPtr inputPtr np' : BitVec 64) (dqIn dqFs dqTape : Dfrac)
    (tree : FsTree) (input tp' : List (BitVec 8)) : SepProp :=
  ptsToUninit callPtr 56 ∗
  ptsTo inputPtr dqIn input ∗
  CoinsState pl dqTape np' tp' ∗
  CliHwStorageInv pl ∗
  openatCap ∗
  fsTreeOwn dqFs tree

theorem pack_runSpecPost_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    {sretPtr callPtr storesPtr inputPtr np' : BitVec 64}
    {dqIn dqFs dqTape : Dfrac} {tree : FsTree}
    {input tp' : List (BitVec 8)} {physFloor slotsFloor pa sa : Nat}
    (hpa : physFloor ≤ pa) (hsa : slotsFloor ≤ sa) :
    (CliRunResultOwn pl m.Block sretPtr none ∗ ptsToUninit storesPtr 320 ∗
      RunPassthroughFrame pl callPtr inputPtr np' dqIn dqFs dqTape tree input tp' ∗
      m.Heap pa sa) ⊢
      RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape tree input
        physFloor slotsFloor .err := by
  dsimp only [RunSpecPost, RunPassthroughFrame]
  refine Entails.trans ?_ (sepExists_intro _ pa)
  refine Entails.trans ?_ (sepExists_intro _ sa)
  refine Entails.trans ?_ (sepExists_intro _ np')
  refine Entails.trans ?_ (sepExists_intro _ tp')
  exact pure_sepConj_intro_left ⟨hpa, hsa⟩ (by sep_cancel)

theorem pack_runSpecPost_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    {sretPtr callPtr storesPtr inputPtr np' : BitVec 64}
    {dqIn dqFs dqTape : Dfrac} {tree : FsTree}
    {st' : StoresState} {input out tp' : List (BitVec 8)} {physFloor slotsFloor pa sa : Nat}
    (hpa : physFloor ≤ pa) (hsa : slotsFloor ≤ sa) :
    (CliRunResultOwn pl m.Block sretPtr (some (st', out)) ∗ ptsToUninit storesPtr 320 ∗
      RunPassthroughFrame pl callPtr inputPtr np' dqIn dqFs dqTape tree input tp' ∗
      m.Heap pa sa) ⊢
      RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape tree input
        physFloor slotsFloor (.ok (st', out)) := by
  dsimp only [RunSpecPost, RunPassthroughFrame]
  refine Entails.trans ?_ (sepExists_intro _ pa)
  refine Entails.trans ?_ (sepExists_intro _ sa)
  refine Entails.trans ?_ (sepExists_intro _ np')
  refine Entails.trans ?_ (sepExists_intro _ tp')
  exact pure_sepConj_intro_left ⟨hpa, hsa⟩ (by sep_cancel)

theorem reaches_pack_err_sret {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hperm : P ⊢ ptsToUninit (sretPtr + 8#64) 336 ∗ (ptsTo sretPtr .full (leBytes64 vecNoneNicheWord) ∗ R))
    (hk : Reaches onExit pc (CliRunResultOwn pl block sretPtr none ∗ R) post) :
    Reaches onExit pc P post := by
  refine reaches_mat_uninit (sretPtr + 8#64) 336 hperm fun tail336 hlen => ?_
  refine Reaches.mono_pre ?_ hk
  have hpack : (ptsTo (sretPtr + 8#64) .full tail336 ∗ ptsTo sretPtr .full (leBytes64 vecNoneNicheWord)) ⊢
      CliRunResultOwn pl block sretPtr none := by
    unfold CliRunResultOwn ptsToU64
    refine Entails.trans ?_ (sepExists_intro _ tail336)
    exact pure_sepConj_intro_left ⟨hsret, hlen⟩ (by sep_cancel)
  change (ptsTo (sretPtr + 8#64) .full tail336 ∗ (ptsToU64 sretPtr .full vecNoneNicheWord ∗ R)) ⊢ _
  sep_rw [hpack]; sep_cancel

theorem elimUninit_pack_err_sret (pl : LinkPlacement)
    (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64) {R Q : SepProp}
    [AtomSep.IPM.ElimUninit Q]
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hk : (CliRunResultOwn pl block sretPtr none ∗ R) ⊢ Q) :
    (ptsToU64 sretPtr .full vecNoneNicheWord ∗ ptsToUninit (sretPtr + 8#64) 336 ∗ R) ⊢ Q := by
  refine Entails.trans (by sep_perm :
    (ptsToU64 sretPtr .full vecNoneNicheWord ∗ ptsToUninit (sretPtr + 8#64) 336 ∗ R) ⊢
      ptsToUninit (sretPtr + 8#64) 336 ∗ (ptsToU64 sretPtr .full vecNoneNicheWord ∗ R)) ?_
  refine AtomSep.IPM.ElimUninit.elim_uninit (Q := Q) (sretPtr + 8#64) 336 _ fun tail336 hlen => ?_
  refine Entails.trans ?_ hk
  have hpack : (ptsTo (sretPtr + 8#64) .full tail336 ∗ ptsToU64 sretPtr .full vecNoneNicheWord) ⊢
      CliRunResultOwn pl block sretPtr none := by
    unfold CliRunResultOwn
    refine Entails.trans ?_ (sepExists_intro _ tail336)
    exact pure_sepConj_intro_left ⟨hsret, hlen⟩ (by sep_cancel)
  change (ptsTo (sretPtr + 8#64) .full tail336 ∗ (ptsToU64 sretPtr .full vecNoneNicheWord ∗ R)) ⊢ _
  sep_rw [hpack]; sep_cancel

private theorem dirEntrySliceOwn_to_drop (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (dq : Dfrac) :
    ∀ entries, DirEntrySliceOwn block basePtr dq entries =
      LibsignalBinary.Proofs.Cli.StoresDrop1.DirEntrySliceOwn block basePtr dq entries
  | [] => rfl
  | (_, _) :: rest => by
    dsimp only [DirEntrySliceOwn, LibsignalBinary.Proofs.Cli.StoresDrop1.DirEntrySliceOwn]
    rw [dirEntrySliceOwn_to_drop block (basePtr + 48#64) dq rest]

private theorem dirOwn_to_drop (block : BitVec 64 → Nat → SepProp)
    (ptr pathPtr : BitVec 64) (pathLen : Nat) (dq : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8))) :
    DirOwn block ptr pathPtr pathLen dq changed =
      LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn block ptr pathPtr pathLen dq changed := by
  unfold DirOwn LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn
  congr 1; ext cap; congr 1; ext bufPtr
  by_cases hc : cap = 0
  · simp [hc]
  · simp [hc, dirEntrySliceOwn_to_drop]

@[expose] def toDropStoresState (st : StoresState) :
    LibsignalBinary.Proofs.Cli.StoresDrop1.StoresState :=
  { identityOwn := st.identityOwn
    identityPeers := st.identityPeers
    signed := st.signed
    kyberOneTime := st.kyberOneTime
    kyberLastResort := st.kyberLastResort
    oneTime := st.oneTime
    sessions := st.sessions
    pubDir := st.pubDir }

theorem storesOwn_to_drop (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (st : StoresState) :
    StoresOwn pl block ptr dq st =
      LibsignalBinary.Proofs.Cli.StoresDrop1.StoresOwn pl block ptr dq (toDropStoresState st) := by
  unfold StoresOwn LibsignalBinary.Proofs.Cli.StoresDrop1.StoresOwn toDropStoresState
  simp only [dirOwn_to_drop]

/-! ## 2. `RawHeapBuf` Deallocation Helpers (`Reaches` & V5 `bupd`) -/

/-- Uninitialized heap buffer token (`emp` when `cap = 0`, `ptr ≠ 0 ∗ ptsToUninit ∗ block` when `cap ≠ 0`). -/
@[expose] def RawHeapBuf (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (ptr : BitVec 64) : SepProp :=
  if cap = 0 then emp
  else ⌜ptr ≠ 0#64⌝ ∗ ptsToUninit ptr cap ∗ block ptr cap

theorem rawHeapBuf_zero (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) :
    RawHeapBuf block 0 ptr = emp := rfl

theorem rawHeapBuf_ne_zero (block : BitVec 64 → Nat → SepProp) {cap : Nat} (ptr : BitVec 64)
    (hc : cap ≠ 0) :
    RawHeapBuf block cap ptr = (⌜ptr ≠ 0#64⌝ ∗ ptsToUninit ptr cap ∗ block ptr cap) := by
  dsimp only [RawHeapBuf]; simp only [hc, ↓reduceIte]

theorem reaches_raw_ne_zero {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) {cap : Nat} (ptr : BitVec 64) (hc : cap ≠ 0)
    (hperm : P ⊢ RawHeapBuf block cap ptr ∗ R)
    (hk : ptr ≠ 0#64 → Reaches onExit pc (ptsToUninit ptr cap ∗ block ptr cap ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  rw [rawHeapBuf_ne_zero block ptr hc, sepConj_assoc]
  exact Reaches.pure_left (fun hne => Reaches.mono_pre (by sep_perm) (hk hne))

theorem bupd_vecTail_to_raw (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (ptr : BitVec 64) (bs : List (BitVec 8))
    (hle : bs.length ≤ cap) (hne : ptr ≠ 0#64) :
    (ptsTo ptr .full bs ∗ VecU8Tail block cap ptr .full bs) ⊢
      |==> RawHeapBuf block cap ptr := by
  by_cases hc : cap = 0
  · subst hc
    have hbs0 : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hbs0
    dsimp only [VecU8Tail, RawHeapBuf]
    simp only [↓reduceIte, ptsTo_nil]
    exact Entails.trans (by sep_cancel : (emp ∗ emp) ⊢ emp) (bupd_intro emp)
  · dsimp only [VecU8Tail, RawHeapBuf]
    simp only [hc, ↓reduceIte]
    have h1 : ptsTo ptr .full bs ⊢ |==> ptsToUninit ptr bs.length := AtomSep.IPM.ptsTo_reclaim
    have h2 : (ptsToUninit ptr bs.length ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
        ptsToUninit ptr cap := by
      have hm := AtomSep.IPM.ptsToUninit_merge (addr := ptr) (m := bs.length) (n := cap - bs.length)
      rwa [show bs.length + (cap - bs.length) = cap by omega] at hm
    refine Entails.trans (sepConj_mono_left _ h1) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    refine pure_sepConj_intro_left hne ?_
    sep_rw [h2]; sep_cancel

theorem reaches_vecTail_to_raw {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (cap : Nat) (ptr : BitVec 64) (bs : List (BitVec 8))
    (hle : bs.length ≤ cap) (hne : ptr ≠ 0#64) (hbnd : ptr.toNat + cap ≤ 2 ^ 64)
    (hperm : P ⊢ (ptsTo ptr .full bs ∗ VecU8Tail block cap ptr .full bs) ∗ R)
    (hk : Reaches onExit pc (RawHeapBuf block cap ptr ∗ R) post) :
    Reaches onExit pc P post := by
  have _ := hbnd
  refine Reaches.mono_pre hperm ?_
  by_cases hc : cap = 0
  · subst hc
    have hbs0 : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hbs0
    dsimp only [VecU8Tail, RawHeapBuf] at hk ⊢
    simp only [↓reduceIte, ptsTo_nil] at hk ⊢
    exact Reaches.mono_pre (by sep_cancel) hk
  · dsimp only [VecU8Tail, RawHeapBuf] at hk ⊢
    simp only [hc, ↓reduceIte] at hk ⊢
    refine reaches_forget_ptsTo ptr bs.length (by sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_merge_uninit ptr bs.length (cap - bs.length) (by omega)
      (by sep_frame; exact Entails.rfl) ?_
    rw [show bs.length + (cap - bs.length) = cap by omega]
    refine Reaches.mono_pre ?_ hk
    have hp : (ptsToUninit ptr cap ∗ block ptr cap) ⊢
        (⌜ptr ≠ 0#64⌝ ∗ ptsToUninit ptr cap ∗ block ptr cap) :=
      pure_sepConj_intro_left hne (by sep_cancel)
    sep_rw [hp]; sep_cancel

theorem bupd_open_vec_raw (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (bs : List (BitVec 8)) :
    RustVecU8Own block hdrPtr .full bs ⊢
      |==> ∃ₛ (cap : Nat) (bufPtr : BitVec 64),
        ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
        ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        RawHeapBuf block cap bufPtr := by
  refine Entails.trans (rustVecU8Own_open_slice block hdrPtr .full bs) ?_
  refine sepExists_elim fun cap => sepExists_elim fun bufPtr => ?_
  refine pure_sepConj_elim_left fun ⟨hhdr, hle, hc63, hne, hbnd, _⟩ => ?_
  have hraw := bupd_vecTail_to_raw block cap bufPtr bs hle hne
  refine Entails.trans (by sep_perm :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr .full bs ∗ VecU8Tail block cap bufPtr .full bs) ⊢
      (ptsTo bufPtr .full bs ∗ VecU8Tail block cap bufPtr .full bs) ∗
      (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
        ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length))) ?_
  refine Entails.trans (sepConj_mono_left _ hraw) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  exact pure_sepConj_intro_left ⟨hhdr, hle, hc63, hne, hbnd⟩ (by sep_cancel)

theorem bupd_open_boxSlice_raw (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (bs : List (BitVec 8)) :
    RustBoxSliceOwn block hdrPtr .full bs ⊢
      |==> ∃ₛ bufPtr : BitVec 64,
        ⌜hdrPtr.toNat + 16 ≤ 2 ^ 64 ∧ bs.length < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 hdrPtr .full bufPtr ∗
        ptsToU64 (hdrPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
        RawHeapBuf block bs.length bufPtr := by
  unfold RustBoxSliceOwn
  refine sepExists_elim fun bufPtr => ?_
  refine pure_sepConj_elim_left fun ⟨hhdr, hlen63, hne, hbnd⟩ => ?_
  by_cases hl0 : bs.length = 0
  · refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine pure_sepConj_intro_left ⟨hhdr, hlen63, hne, hbnd⟩ ?_
    rw [hl0, rawHeapBuf_zero]
    simp only [↓reduceIte]
    sep_cancel
  · simp only [hl0, ↓reduceIte]
    have h1 : ptsTo bufPtr .full bs ⊢ |==> ptsToUninit bufPtr bs.length := AtomSep.IPM.ptsTo_reclaim
    refine Entails.trans (by sep_perm :
      (ptsToU64 hdrPtr .full bufPtr ∗ ptsToU64 (hdrPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsTo bufPtr .full bs ∗ block bufPtr bs.length) ⊢
        ptsTo bufPtr .full bs ∗
        (ptsToU64 hdrPtr .full bufPtr ∗ ptsToU64 (hdrPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
          block bufPtr bs.length)) ?_
    refine Entails.trans (sepConj_mono_left _ h1) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine pure_sepConj_intro_left ⟨hhdr, hlen63, hne, hbnd⟩ ?_
    rw [rawHeapBuf_ne_zero block bufPtr hl0]
    have hp : (ptsToUninit bufPtr bs.length ∗ block bufPtr bs.length) ⊢
        (⌜bufPtr ≠ 0#64⌝ ∗ ptsToUninit bufPtr bs.length ∗ block bufPtr bs.length) :=
      pure_sepConj_intro_left hne (by sep_cancel)
    sep_rw [hp]; sep_cancel

theorem reaches_open_vec_raw {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64) (bs : List (BitVec 8))
    (hperm : P ⊢ RustVecU8Own block hdrPtr .full bs ∗ R)
    (hk : ∀ (cap : Nat) (bufPtr : BitVec 64),
      hdrPtr.toNat + 24 ≤ 2 ^ 64 → bs.length ≤ cap → cap < 2 ^ 63 →
      bufPtr ≠ 0#64 → bufPtr.toNat + cap ≤ 2 ^ 64 →
      Reaches onExit pc
        (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
          ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
          RawHeapBuf block cap bufPtr ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre (Entails.trans hperm
    (sepConj_mono_left R (rustVecU8Own_open_slice block hdrPtr .full bs))) ?_
  rw [AtomSep.sepExists_sepConj_left]; apply Reaches.exists_left; intro cap
  rw [AtomSep.sepExists_sepConj_left]; apply Reaches.exists_left; intro bufPtr
  rw [sepConj_assoc]; apply Reaches.pure_left
  rintro ⟨hhdr, hle, hc63, hne, hbnd, _⟩
  exact reaches_vecTail_to_raw block cap bufPtr bs hle hne hbnd
    (by sep_frame; exact Entails.rfl)
    (Reaches.mono_pre (by sep_perm) (hk cap bufPtr hhdr hle hc63 hne hbnd))

theorem reaches_open_boxSlice_raw {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64) (bs : List (BitVec 8))
    (hperm : P ⊢ RustBoxSliceOwn block hdrPtr .full bs ∗ R)
    (hk : ∀ bufPtr : BitVec 64,
      hdrPtr.toNat + 16 ≤ 2 ^ 64 → bs.length < 2 ^ 63 →
      bufPtr ≠ 0#64 → bufPtr.toNat + bs.length ≤ 2 ^ 64 →
      Reaches onExit pc
        (ptsToU64 hdrPtr .full bufPtr ∗
          ptsToU64 (hdrPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
          RawHeapBuf block bs.length bufPtr ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  unfold RustBoxSliceOwn
  rw [AtomSep.sepExists_sepConj_left]; apply Reaches.exists_left; intro bufPtr
  rw [sepConj_assoc]; apply Reaches.pure_left
  rintro ⟨hhdr, hlen63, hne, hbnd⟩
  have hk' := hk bufPtr hhdr hlen63 hne hbnd
  by_cases hl0 : bs.length = 0
  · rw [hl0] at hk' ⊢
    dsimp only [RawHeapBuf] at hk' ⊢
    simp only [↓reduceIte] at hk' ⊢
    exact Reaches.mono_pre (by sep_perm) hk'
  · dsimp only [RawHeapBuf] at hk' ⊢
    simp only [hl0, ↓reduceIte] at hk' ⊢
    refine reaches_forget_ptsTo bufPtr bs.length (by sep_frame; exact Entails.rfl) rfl ?_
    refine Reaches.mono_pre ?_ hk'
    have hp : (ptsToUninit bufPtr bs.length ∗ block bufPtr bs.length) ⊢
        (⌜bufPtr ≠ 0#64⌝ ∗ ptsToUninit bufPtr bs.length ∗ block bufPtr bs.length) :=
      pure_sepConj_intro_left hne (by sep_cancel)
    sep_rw [hp]; sep_perm

end LibsignalBinary.Proofs.Cli.MainRunEpilogue1
