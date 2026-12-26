/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDropSpe -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDropRec -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.CliAtoms
import GeneratedLean.VDec.CliV5StoresDrop1Decomp
import GeneratedLean.VDec.CliV5StoresDrop2Decomp
import GeneratedLean.VDec.CliV5StoresDrop3Decomp

/-!
# `libsignal_cli` `SessionFiles`, `IdentityFiles`, & `Stores` `drop_glue` (`Cli.StoresDrop`)

Proves `0-sorry` `AbiCallOk` contracts for `drop_glue<SessionFiles>` (`37i`),
`drop_glue<IdentityFiles>` (`62i`), and `drop_glue<Stores>` (`115i`) using ProofLib V5
(`MidProg` + `Arm64ProgLinked`), and re-exports all `Cli.StoresDrop{1,Spe,Rec}` contracts.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.StoresDrop

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk MachineRegs SepProp SepPersistent Entails
  emp ptsTo ptsToU64 ptsToUninit
  sepConj_mono bupd_intro bupd_mono bupd_sep_pair
  pure_sepConj_elim_left pure_sepConj_intro_left ptsToU64_to_uninit
)
open AtomSep.ABI.V2 (atomVeneersLoaded_of_noVeneers)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.RustStd (rustDeallocSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  DirEntrySliceOwn DirOwn IdentityFilesOwn StoresState StoresOwn
  CliStoresDropPlacement CliStoresDropLoadedCtx
  cliDropGlueSessionFilesAtom cliDropGlueIdentityFilesAtom cliDropGlueStoresAtom
  dealloc_no_refund_in_runtime_ctx ofNat64_sub_one
)
open LibsignalBinary.Generated.Cli (
  lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom
  lanon_003f00a79e91920624d59726495b7b90_53Atom
  cst8Atom
)
open ProofLib.V4 (V4Fn V4Block BlockId SymId CallConvId Val Op Term CorePureOp BinOp CmpPred MemW W Ty wpBlockTerm)
open ProofLib.Arm64.V4 (arm64V4Arch Arm64EnvCtx Arm64CallCfg)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec matchGprList)
open ProofLib.Core.V5 (MidProg wpProgCall progArch)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked aapcs64GprVals
  arm64ExtSound_empty arm64ExtSound_withCall_abiCallOk_gpr
  arm64ProgLinked_empty arm64ProgLinked_add arm64NoTpidr_to_with
  abiCallOk_of_wpProgCall_gpr
  wpProgOps_call_ext_gpr0 wpProgOps_call_ext_gpr0_bupd wpProgTerm_tailCall_ext_gpr0_bupd
)
open GeneratedLean.VDec.CliV5StoresDrop1Decomp (
  cliStoresDrop1_ccTable cliStoresDrop1_hints cliStoresDrop1_l2 cliStoresDrop1_lowerSoundWith
)
open GeneratedLean.VDec.CliV5StoresDrop2Decomp (
  cliStoresDrop2_ccTable cliStoresDrop2_hints cliStoresDrop2_l2 cliStoresDrop2_lowerSoundWith
)
open GeneratedLean.VDec.CliV5StoresDrop3Decomp (
  cliStoresDrop3_ccTable cliStoresDrop3_hints cliStoresDrop3_l2 cliStoresDrop3_lowerSoundWith
)

/-! ## 1. Pure, `bupd`, & Polymorphic Callee Helpers -/

private theorem bv64_mul48_shift {cap : Nat} (h : 48 * cap < 2 ^ 64) :
    ((BitVec.ofNat 64 cap + BitVec.ofNat 64 cap <<< 1) <<< 4).toNat = 48 * cap := by
  have hsh1 : (BitVec.ofNat 64 cap <<< 1) = BitVec.ofNat 64 (2 * cap) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
  rw [hsh1]
  have hadd : BitVec.ofNat 64 cap + BitVec.ofNat 64 (2 * cap) = BitVec.ofNat 64 (3 * cap) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  rw [hadd]; simp [BitVec.toNat_shiftLeft]; omega

private theorem ofNat64_eq_zero_of_lt {n : Nat} (hlt : n < 2 ^ 64) (h : BitVec.ofNat 64 n = 0#64) :
    n = 0 := by
  have htn := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at htn; omega

private theorem ofNat64_sub_one_eq_zero {n : Nat} (h1 : 1 ≤ n) (hlt : n < 2 ^ 63)
    (h : BitVec.ofNat 64 n - 1#64 = 0#64) : n = 1 := by
  rw [ofNat64_sub_one h1 hlt] at h; have := ofNat64_eq_zero_of_lt (by omega) h; omega

private theorem sepExists_l {α : Type} {Φ : α → SepProp} {R Q : SepProp}
    (h : ∀ x, (Φ x ∗ R) ⊢ Q) : ((∃ₛ x, Φ x) ∗ R) ⊢ Q := by
  rw [AtomSep.sepExists_sepConj_left]; exact AtomSep.sepExists_elim h

private theorem pure_sep_l {p : Prop} {A B Q : SepProp}
    (h : p → ((A ∗ B) ⊢ Q)) : ((⌜p⌝ ∗ A) ∗ B) ⊢ Q :=
  Entails.trans (by sep_perm : ((⌜p⌝ ∗ A) ∗ B) ⊢ ⌜p⌝ ∗ (A ∗ B)) (pure_sepConj_elim_left h)

private theorem bupd_uninit_merge {a b : BitVec 64} {m n k : Nat}
    (haddr : a + BitVec.ofNat 64 m = b) (hsum : m + n = k) :
    (|==> ptsToUninit a m ∗ |==> ptsToUninit b n) ⊢ |==> ptsToUninit a k := by
  subst haddr; subst hsum
  exact Entails.trans (bupd_sep_pair Entails.rfl Entails.rfl) (bupd_mono AtomSep.IPM.ptsToUninit_merge)

private theorem bupd_uninit_merge_r {a b : BitVec 64} {m n k : Nat}
    (haddr : a + BitVec.ofNat 64 m = b) (hsum : m + n = k) :
    (|==> ptsToUninit a m ∗ ptsToUninit b n) ⊢ |==> ptsToUninit a k :=
  Entails.trans (sepConj_mono Entails.rfl (bupd_intro _)) (bupd_uninit_merge haddr hsum)

private theorem uninit_of_vec_data (bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hle : bs.length ≤ cap) :
    (ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
      |==> ptsToUninit bufPtr cap := by
  refine Entails.trans (bupd_sep_pair (AtomSep.stackFrame_ptsTo_to_uninit_len rfl) (bupd_intro _)) (bupd_mono ?_)
  have hm : (ptsToUninit bufPtr bs.length ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
      ptsToUninit bufPtr (bs.length + (cap - bs.length)) := AtomSep.IPM.ptsToUninit_merge
  rwa [Nat.add_sub_of_le hle] at hm

private theorem uninit_of_vecHdr24 (p w0 w1 w2 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ⊢
      |==> ptsToUninit p 24 := by
  refine Entails.trans (sepConj_mono (ptsToU64_to_uninit p w0)
    (sepConj_mono (ptsToU64_to_uninit (p + 8#64) w1) (ptsToU64_to_uninit (p + 16#64) w2))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl
    (bupd_uninit_merge (by bv_omega) (by decide : 8 + 8 = 16))) ?_
  exact bupd_uninit_merge rfl (by decide)

private theorem uninit_of_dirHdr40 (p w0 w1 w2 w3 w4 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2 ∗
      ptsToU64 (p + 24#64) .full w3 ∗ ptsToU64 (p + 32#64) .full w4) ⊢
      |==> ptsToUninit p 40 := by
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ∗
    (ptsToU64 (p + 24#64) .full w3 ∗ ptsToU64 (p + 32#64) .full w4)) ?_
  refine Entails.trans (sepConj_mono (uninit_of_vecHdr24 p w0 w1 w2)
    (Entails.trans (sepConj_mono (ptsToU64_to_uninit (p + 24#64) w3) (ptsToU64_to_uninit (p + 32#64) w4))
      (bupd_uninit_merge (by bv_omega) (by decide : 8 + 8 = 16)))) ?_
  exact bupd_uninit_merge rfl (by decide)

private theorem unpack_vec_l {block : BitVec 64 → Nat → SepProp} (hdrPtr : BitVec 64)
    (bs : List (BitVec 8)) {R Q : SepProp}
    (h : ∀ (cap : Nat) (bufPtr : BitVec 64),
      hdrPtr.toNat + 24 ≤ 2 ^ 64 → bs.length ≤ cap → cap < 2 ^ 63 → bufPtr ≠ 0#64 → bufPtr.toNat + cap ≤ 2 ^ 64 →
      ((ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
        ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        (if cap = 0 then emp else ptsTo bufPtr .full bs ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap)) ∗ R) ⊢ Q) :
    (RustVecU8Own block hdrPtr .full bs ∗ R) ⊢ Q := by
  dsimp only [RustVecU8Own]
  refine sepExists_l fun cap => sepExists_l fun bufPtr => pure_sep_l fun ⟨h1, h2, h3, h4, h5⟩ => ?_
  simp only [↓reduceIte]; exact h cap bufPtr h1 h2 h3 h4 h5

private theorem unpack_dir_l {block : BitVec 64 → Nat → SepProp} (dirPtr pathPtr : BitVec 64)
    (pathLen : Nat) (changed : List (List (BitVec 8) × List (BitVec 8))) {R Q : SepProp}
    (h : ∀ (cap : Nat) (bufPtr : BitVec 64),
      dirPtr.toNat + 40 ≤ 2 ^ 64 → changed.length ≤ cap → cap < 2 ^ 63 → 48 * cap < 2 ^ 63 →
      bufPtr ≠ 0#64 → bufPtr.toNat % 8 = 0 → bufPtr.toNat + 48 * cap ≤ 2 ^ 64 →
      ((ptsToU64 dirPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (dirPtr + 8#64) .full bufPtr ∗
        ptsToU64 (dirPtr + 16#64) .full (BitVec.ofNat 64 changed.length) ∗
        ptsToU64 (dirPtr + 24#64) .full pathPtr ∗ ptsToU64 (dirPtr + 32#64) .full (BitVec.ofNat 64 pathLen) ∗
        (if cap = 0 then emp else DirEntrySliceOwn block bufPtr .full changed ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * changed.length)) (48 * (cap - changed.length)) ∗
          block bufPtr (48 * cap))) ∗ R) ⊢ Q) :
    (DirOwn block dirPtr pathPtr pathLen .full changed ∗ R) ⊢ Q := by
  dsimp only [DirOwn]
  refine sepExists_l fun cap => sepExists_l fun bufPtr => pure_sep_l fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ?_
  simp only [↓reduceIte]; exact h cap bufPtr h1 h2 h3 h4 h5 h6 h7

private def freeAnyNoRefundSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail freeSN : Nat) : AbiSpec where
  stackNeed := freeSN
  pre := fun rb => ⌜rb.x0 ≠ 0#64⌝ ∗ ptsToUninit rb.x0 rb.x1.toNat ∗ block rb.x0 rb.x1.toNat ∗ heap physAvail slotsAvail
  post := fun _ _ => heap physAvail slotsAvail

private theorem freeAnyNoRefund_abiCallOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pa sa : Nat)
    (hpl : CliStoresDropPlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeAnyNoRefundSpec m.Heap m.Block pa sa m.freeStackNeed) := by
  intro rb0 stackCap hsp0 hcap
  have h := dealloc_no_refund_in_runtime_ctx m rb0.x0 rb0.x1.toNat pa sa hpl hrt hm rb0 stackCap hsp0 hcap
  dsimp only [freeAnyNoRefundSpec] at *; refine AtomSep.Reaches.mono_pre ?_ h
  dsimp only [StoresDrop1.freeBlockNoRefundSpec]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜rb0.x0 ≠ 0#64⌝ ∗
    (ctx ∗ AtomSep.regsOwn rb0 ∗ AtomSep.StackBelow rb0.sp stackCap ∗
      ptsToUninit rb0.x0 rb0.x1.toNat ∗ m.Block rb0.x0 rb0.x1.toNat ∗ m.Heap pa sa))
    (pure_sepConj_elim_left fun hne =>
      Entails.trans (pure_sepConj_intro_left (⟨rfl, hne⟩ : rb0.x0 = rb0.x0 ∧ rb0.x0 ≠ 0#64) Entails.rfl) (by sep_perm))

private def freeAnyPre (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pa sa : Nat) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [ptr, sz, _] => ⌜ptr ≠ 0#64⌝ ∗ ptsToUninit ptr sz.toNat ∗ block ptr sz.toNat ∗ heap pa sa
  | _ => ⌜False⌝

private def freeAnyPost (heap : Nat → Nat → SepProp) (pa sa : Nat) (_ _ : List (BitVec 64)) : SepProp :=
  heap pa sa

private def freeAnyV4Spec (ccId : CallConvId) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (pa sa : Nat) :=
  mkV4GprSpec ccId 3 0 (freeAnyPre heap block pa sa) (freeAnyPost heap pa sa)

private theorem vec_dealloc_pre {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {pa sa cap : Nat} {bufPtr : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hle : bs.length ≤ cap) (hc : cap < 2 ^ 64) (hne : bufPtr ≠ 0#64) :
    (ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
      block bufPtr cap ∗ heap pa sa ∗ F) ⊢
      |==> (freeAnyPre heap block pa sa [bufPtr, BitVec.ofNat 64 cap, 1#64] ∗ F) := by
  dsimp only [freeAnyPre]
  rw [show (BitVec.ofNat 64 cap).toNat = cap by simp only [BitVec.toNat_ofNat]; omega]
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ∗
    (block bufPtr cap ∗ heap pa sa ∗ F)) ?_
  exact Entails.trans (bupd_sep_pair (uninit_of_vec_data bufPtr cap bs hle) (bupd_intro _))
    (bupd_mono (Entails.trans (pure_sepConj_intro_left hne Entails.rfl) (by sep_perm)))

/-! ## 2. Generic V5 `Dir` Loop & Epilogue Combinators -/

private structure DirCtx where
  onExit : ProcessOutcome → Prop
  P : MidProg
  ext : Arm64EnvCtx
  cfg : Arm64CallCfg
  fn : V4Fn
  ab : ProofLib.V4.AllocaId → BitVec 64
  post : List Val → SepProp
  tailPost : List Val → SepProp
  heap : Nat → Nat → SepProp
  block : BitVec 64 → Nat → SepProp
  pa : Nat
  sa : Nat
  deallocSym : SymId
  deallocCc : CallConvId
  hNone : P.fns deallocSym = none
  hExt : ext.calls deallocSym deallocCc (freeAnyV4Spec deallocCc heap block pa sa)

private abbrev DirCtx.arch (c : DirCtx) :=
  progArch arm64V4Arch .erased c.P c.ext c.cfg (fun o _ => c.onExit o)

private abbrev DirCtx.wpBlk (c : DirCtx) (b : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm c.arch .erased c.ext c.cfg c.fn c.ab c.post c.tailPost (fun o _ => c.onExit o) b args

private theorem DirCtx.enter (c : DirCtx) {blkId : BlockId} {blk : V4Block} {args : List Val} {Pre : SepProp}
    (hBlk : c.fn.blocks[blkId]? = some blk)
    (hBody : Pre ⊢ ProofLib.V4.wpOps c.arch .erased c.ext c.cfg c.ab (fun o _ => c.onExit o) blk.ops args.reverse
      fun env' => ProofLib.V4.wpTerm c.arch .erased c.ext blkId c.wpBlk c.post c.tailPost blk.term env') :
    Pre ⊢ c.wpBlk blkId args :=
  ProofLib.V4.Tactics.wpBlockTerm_enter_erased (A := c.arch) hBlk hBody

private def dirInitBlk (bufIdx : Nat) (bBody : BlockId) : V4Block :=
  { params := [.int .w64, .int .w64, .int .w64]
    ops := [.pure (.const .w64 32#64) [], .pure (.bin .add .w64) [bufIdx, 0]]
    term := .br bBody [4, 3, 2, 0] }

private def dirLoopLatchBlk (bExit bBody : BlockId) : V4Block :=
  { params := [.int .w64, .int .w64, .int .w64, .int .w64]
    ops := [.pure (.const .w64 1#64) [], .pure (.bin .sub .w64) [2, 0], .pure (.cmp .eq .w64) [3, 1],
      .pure (.const .w64 48#64) [], .pure (.bin .add .w64) [4, 0]]
    term := .condBr 2 bExit [8, 7] bBody [8, 7, 3, 0] }

private def dirLoopKCheckBlk (bVchk bKcall : BlockId) : V4Block :=
  { params := [.int .w64, .int .w64, .int .w64, .int .w64]
    ops := [.pure (.const .w64 0xffffffffffffffe0#64) [], .pure (.bin .add .w64) [1, 0],
      .load .w64 0, .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0]]
    term := .condBr 0 bVchk [8, 7, 6, 5] bKcall [8, 7, 6, 5, 2] }

private def dirLoopKCallBlk (sym : SymId) (cc : CallConvId) (bVchk : BlockId) : V4Block :=
  { params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64]
    ops := [.pure (.const .w64 0xffffffffffffffe8#64) [], .pure (.bin .add .w64) [2, 0], .load .w64 0,
      .pure (.const .w32 1#32) [], .pure (.const .w64 1#64) [], .call sym cc [2, 5, 0]]
    term := .br bVchk [9, 8, 7, 6] }

private def dirLoopVCheckBlk (bLatch bVcall : BlockId) : V4Block :=
  { params := [.int .w64, .int .w64, .int .w64, .int .w64]
    ops := [.pure (.const .w64 0xfffffffffffffff8#64) [], .pure (.bin .add .w64) [1, 0],
      .load .w64 0, .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0]]
    term := .condBr 0 bLatch [8, 7, 6, 5] bVcall [8, 7, 6, 5, 2] }

private def dirLoopVCallBlk (sym : SymId) (cc : CallConvId) (bLatch : BlockId) : V4Block :=
  { params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64]
    ops := [.load .w64 1, .pure (.const .w32 1#32) [], .pure (.const .w64 1#64) [], .call sym cc [2, 3, 0]]
    term := .br bLatch [7, 6, 5, 4] }

private def dirExitNonTailOffBlk (dirOff : BitVec 64) (bNext bDealloc : BlockId) : V4Block :=
  { params := [.int .w64, .int .w64]
    ops := [.pure (.const .w64 dirOff) [], .pure (.bin .add .w64) [2, 0], .load .w64 0,
      .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0]]
    term := .condBr 0 bNext [6] bDealloc [6, 5, 2] }

private def dirDeallocNonTailBlk (sym : SymId) (cc : CallConvId) (bNext : BlockId) : V4Block :=
  { params := [.int .w64, .int .w64, .int .w64]
    ops := [.pure (.const .w64 1#64) [], .pure (.bin .shl .w64) [1, 0], .pure (.bin .add .w64) [2, 0],
      .pure (.const .w64 0#64) [], .pure (.bin .or .w64) [0, 5], .pure (.const .w32 8#32) [],
      .pure (.const .w64 8#64) [], .pure (.const .w64 4#64) [], .pure (.bin .shl .w64) [5, 0],
      .call sym cc [4, 0, 2]]
    term := .br bNext [11] }

private def dirExitTailOffBlk (dirOff : BitVec 64) (bRet bTail : BlockId) : V4Block :=
  { params := [.int .w64, .int .w64]
    ops := [.pure (.const .w64 dirOff) [], .pure (.bin .add .w64) [2, 0], .load .w64 0,
      .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0]]
    term := .condBr 0 bRet [] bTail [5, 2] }

private def dirDeallocTailBlk (sym : SymId) (cc : CallConvId) : V4Block :=
  { params := [.int .w64, .int .w64]
    ops := [.pure (.const .w64 1#64) [], .pure (.bin .shl .w64) [1, 0], .pure (.bin .add .w64) [2, 0],
      .pure (.const .w64 0#64) [], .pure (.bin .or .w64) [0, 5], .pure (.const .w64 4#64) [],
      .pure (.bin .shl .w64) [3, 0], .pure (.const .w64 8#64) []]
    term := .tailCall sym cc [3, 1, 0] }

private def dirRetBlk : V4Block := { params := [], ops := [], term := .ret [] }

private theorem wp_dir_entry_loop (c : DirCtx) {bLatch bBody bKcall bVchk bVcall bExit : BlockId}
    (hLatch : c.fn.blocks[bLatch]? = some (dirLoopLatchBlk bExit bBody))
    (hBody : c.fn.blocks[bBody]? = some (dirLoopKCheckBlk bVchk bKcall))
    (hKcall : c.fn.blocks[bKcall]? = some (dirLoopKCallBlk c.deallocSym c.deallocCc bVchk))
    (hVchk : c.fn.blocks[bVchk]? = some (dirLoopVCheckBlk bLatch bVcall))
    (hVcall : c.fn.blocks[bVcall]? = some (dirLoopVCallBlk c.deallocSym c.deallocCc bLatch))
    (v0 v1 : Val) :
    ∀ (kv : List (BitVec 8) × List (BitVec 8)) (rest : List (List (BitVec 8) × List (BitVec 8)))
      (elemPtr : BitVec 64) (R : SepProp),
      (kv :: rest).length < 2 ^ 63 → elemPtr.toNat + 48 * (kv :: rest).length ≤ 2 ^ 64 →
      ((|==> ptsToUninit elemPtr (48 * (kv :: rest).length) ∗ c.heap c.pa c.sa ∗ R) ⊢ c.wpBlk bExit [v0, v1]) →
      (DirEntrySliceOwn c.block elemPtr .full (kv :: rest) ∗ c.heap c.pa c.sa ∗ R) ⊢
        c.wpBlk bBody [v0, v1, .int .w64 (BitVec.ofNat 64 (kv :: rest).length), .int .w64 (elemPtr + 32#64)]
  | kv, rest, elemPtr, R, hlen, hbnd, hCont => by
    dsimp only [DirEntrySliceOwn]
    refine Entails.trans (by sep_perm : _ ⊢ RustVecU8Own c.block elemPtr .full kv.1 ∗
      (RustVecU8Own c.block (elemPtr + 24#64) .full kv.2 ∗
        DirEntrySliceOwn c.block (elemPtr + 48#64) .full rest ∗ c.heap c.pa c.sa ∗ R)) ?_
    refine unpack_vec_l elemPtr kv.1 fun kCap kBuf _ hkLe hk63 hkNe _ => ?_
    refine c.enter hBody ?_; dsimp only [dirLoopKCheckBlk, List.reverse, List.reverseAux]
    have hv8 : (elemPtr + 24#64) + 8#64 = elemPtr + 32#64 := by bv_omega
    have afterKey : (|==> ptsToUninit elemPtr 24 ∗ RustVecU8Own c.block (elemPtr + 24#64) .full kv.2 ∗
        DirEntrySliceOwn c.block (elemPtr + 48#64) .full rest ∗ c.heap c.pa c.sa ∗ R) ⊢
        c.wpBlk bVchk [v0, v1, .int .w64 (BitVec.ofNat 64 (kv :: rest).length), .int .w64 (elemPtr + 32#64)] := by
      refine Entails.trans (by sep_perm : _ ⊢ RustVecU8Own c.block (elemPtr + 24#64) .full kv.2 ∗
        (|==> ptsToUninit elemPtr 24 ∗ DirEntrySliceOwn c.block (elemPtr + 48#64) .full rest ∗ c.heap c.pa c.sa ∗ R)) ?_
      refine unpack_vec_l (elemPtr + 24#64) kv.2 fun vCap vBuf _ hvLe hv63 hvNe _ => ?_
      have afterVal : (|==> ptsToUninit elemPtr 48 ∗ DirEntrySliceOwn c.block (elemPtr + 48#64) .full rest ∗ c.heap c.pa c.sa ∗ R) ⊢
          c.wpBlk bLatch [v0, v1, .int .w64 (BitVec.ofNat 64 (kv :: rest).length), .int .w64 (elemPtr + 32#64)] := by
        refine c.enter hLatch ?_; dsimp only [dirLoopLatchBlk, List.reverse, List.reverseAux]; prog_steps_block
        cases rest with
        | nil => simp only [List.length_singleton, DirEntrySliceOwn]; prog_branch; exact Entails.trans (by sep_perm) hCont
        | cons kv2 rest2 =>
          have hsub := ofNat64_sub_one (n := (kv :: kv2 :: rest2).length) (by simp) hlen
          have hne1 : BitVec.ofNat 64 (kv :: kv2 :: rest2).length ≠ 1#64 := fun h1 => by
            have := ofNat64_sub_one_eq_zero (by simp) hlen (by rw [h1]; decide); simp at this
          prog_branch
          have hbnd' : (elemPtr + 48#64).toNat + 48 * (kv2 :: rest2).length ≤ 2 ^ 64 := by
            rw [BitVec.toNat_add, show (48#64 : BitVec 64).toNat = 48 from rfl,
              Nat.mod_eq_of_lt (by simp only [List.length_cons] at hbnd; omega)]
            simp only [List.length_cons] at hbnd ⊢; omega
          rw [hsub, show elemPtr + 80#64 = (elemPtr + 48#64) + 32#64 by bv_omega]; simp only [List.length_cons, Nat.add_sub_cancel]
          exact Entails.trans (by sep_perm) (wp_dir_entry_loop c hLatch hBody hKcall hVchk hVcall v0 v1
            kv2 rest2 (elemPtr + 48#64) (|==> ptsToUninit elemPtr 48 ∗ R)
            (by simp only [List.length_cons] at hlen ⊢; omega) hbnd'
            (Entails.trans (by sep_perm : _ ⊢
                (|==> ptsToUninit elemPtr 48 ∗ |==> ptsToUninit (elemPtr + 48#64) (48 * (kv2 :: rest2).length)) ∗ (c.heap c.pa c.sa ∗ R))
              (Entails.trans (sepConj_mono
                (bupd_uninit_merge rfl (by simp only [List.length_cons]; omega : 48 + 48 * (kv2 :: rest2).length = 48 * (kv :: kv2 :: rest2).length))
                Entails.rfl) (Entails.trans (by sep_perm) hCont))))
      have finishV : (ptsToU64 (elemPtr + 24#64) .full (BitVec.ofNat 64 vCap) ∗ ptsToU64 (elemPtr + 24#64 + 8#64) .full vBuf ∗
          ptsToU64 (elemPtr + 24#64 + 16#64) .full (BitVec.ofNat 64 kv.2.length) ∗
          |==> ptsToUninit elemPtr 24 ∗ DirEntrySliceOwn c.block (elemPtr + 48#64) .full rest ∗ c.heap c.pa c.sa ∗ R) ⊢
          c.wpBlk bLatch [v0, v1, .int .w64 (BitVec.ofNat 64 (kv :: rest).length), .int .w64 (elemPtr + 32#64)] := by
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 (elemPtr + 24#64) .full (BitVec.ofNat 64 vCap) ∗ ptsToU64 (elemPtr + 24#64 + 8#64) .full vBuf ∗
            ptsToU64 (elemPtr + 24#64 + 16#64) .full (BitVec.ofNat 64 kv.2.length)) ∗
          (|==> ptsToUninit elemPtr 24 ∗ DirEntrySliceOwn c.block (elemPtr + 48#64) .full rest ∗ c.heap c.pa c.sa ∗ R)) ?_
        refine Entails.trans (sepConj_mono (uninit_of_vecHdr24 (elemPtr + 24#64) _ _ _) Entails.rfl) ?_
        refine Entails.trans (by sep_perm : _ ⊢ (|==> ptsToUninit elemPtr 24 ∗ |==> ptsToUninit (elemPtr + 24#64) 24) ∗
          (DirEntrySliceOwn c.block (elemPtr + 48#64) .full rest ∗ c.heap c.pa c.sa ∗ R)) ?_
        exact Entails.trans (sepConj_mono (bupd_uninit_merge rfl (by decide : 24 + 24 = 48)) Entails.rfl) (Entails.trans (by sep_perm) afterVal)
      refine c.enter hVchk ?_; dsimp only [dirLoopVCheckBlk, List.reverse, List.reverseAux]; prog_steps_block
      by_cases hv_z : vCap = 0
      · subst hv_z; simp only [↓reduceIte]; prog_branch; exact Entails.trans (by sep_perm) finishV
      · simp only [hv_z, ↓reduceIte]
        have hv_bv : BitVec.ofNat 64 vCap ≠ 0#64 := fun hz => hv_z (ofNat64_eq_zero_of_lt (by omega) hz)
        prog_branch; refine c.enter hVcall ?_; dsimp only [dirLoopVCallBlk, List.reverse, List.reverseAux]
        rw [← hv8]; prog_steps_block
        refine wpProgOps_call_ext_gpr0_bupd (xs := [vBuf, BitVec.ofNat 64 vCap, 1#64])
          (F := |==> ptsToUninit elemPtr 24 ∗ ptsToU64 (elemPtr + 24#64) .full (BitVec.ofNat 64 vCap) ∗
            ptsToU64 (elemPtr + 24#64 + 8#64) .full vBuf ∗ ptsToU64 (elemPtr + 24#64 + 16#64) .full (BitVec.ofNat 64 kv.2.length) ∗
            DirEntrySliceOwn c.block (elemPtr + 48#64) .full rest ∗ R) c.hNone c.hExt rfl rfl
          (Entails.trans (by sep_perm) (vec_dealloc_pre hvLe (by omega) hvNe))
          (by dsimp only [freeAnyPost]; prog_steps_block; rw [hv8]; exact Entails.trans (by sep_perm) finishV)
    have finishK : (ptsToU64 elemPtr .full (BitVec.ofNat 64 kCap) ∗ ptsToU64 (elemPtr + 8#64) .full kBuf ∗
        ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 kv.1.length) ∗
        RustVecU8Own c.block (elemPtr + 24#64) .full kv.2 ∗
        DirEntrySliceOwn c.block (elemPtr + 48#64) .full rest ∗ c.heap c.pa c.sa ∗ R) ⊢
        c.wpBlk bVchk [v0, v1, .int .w64 (BitVec.ofNat 64 (kv :: rest).length), .int .w64 (elemPtr + 32#64)] := by
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU64 elemPtr .full (BitVec.ofNat 64 kCap) ∗ ptsToU64 (elemPtr + 8#64) .full kBuf ∗
          ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 kv.1.length)) ∗
        (RustVecU8Own c.block (elemPtr + 24#64) .full kv.2 ∗
          DirEntrySliceOwn c.block (elemPtr + 48#64) .full rest ∗ c.heap c.pa c.sa ∗ R)) ?_
      exact Entails.trans (sepConj_mono (uninit_of_vecHdr24 elemPtr _ _ _) Entails.rfl) afterKey
    prog_steps_block
    by_cases hk_z : kCap = 0
    · subst hk_z; simp only [↓reduceIte]; prog_branch; exact Entails.trans (by sep_perm) finishK
    · simp only [hk_z, ↓reduceIte]
      have hk_bv : BitVec.ofNat 64 kCap ≠ 0#64 := fun hz => hk_z (ofNat64_eq_zero_of_lt (by omega) hz)
      prog_branch; refine c.enter hKcall ?_; dsimp only [dirLoopKCallBlk, List.reverse, List.reverseAux]; prog_steps_block
      refine wpProgOps_call_ext_gpr0_bupd (xs := [kBuf, BitVec.ofNat 64 kCap, 1#64])
        (F := ptsToU64 elemPtr .full (BitVec.ofNat 64 kCap) ∗ ptsToU64 (elemPtr + 8#64) .full kBuf ∗
          ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 kv.1.length) ∗
          RustVecU8Own c.block (elemPtr + 24#64) .full kv.2 ∗
          DirEntrySliceOwn c.block (elemPtr + 48#64) .full rest ∗ R) c.hNone c.hExt rfl rfl
        (Entails.trans (by sep_perm) (vec_dealloc_pre hkLe (by omega) hkNe))
        (by dsimp only [freeAnyPost]; prog_steps_block; exact Entails.trans (by sep_perm) finishK)

private theorem wp_dir_non_tail_dealloc (c : DirCtx) {bDealloc bNext : BlockId}
    (hBlk : c.fn.blocks[bDealloc]? = some (dirDeallocNonTailBlk c.deallocSym c.deallocCc bNext))
    (selfPtr bufPtr : BitVec 64) (cap : Nat) (R : SepProp) (h48 : 48 * cap < 2 ^ 63) (hbNe : bufPtr ≠ 0#64)
    (hCont : (c.heap c.pa c.sa ∗ R) ⊢ c.wpBlk bNext [.int .w64 selfPtr]) :
    (|==> ptsToUninit bufPtr (48 * cap) ∗ c.block bufPtr (48 * cap) ∗ c.heap c.pa c.sa ∗ R) ⊢
      c.wpBlk bDealloc [.int .w64 selfPtr, .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 cap)] := by
  refine c.enter hBlk ?_; dsimp only [dirDeallocNonTailBlk, List.reverse, List.reverseAux]; prog_steps_block
  refine wpProgOps_call_ext_gpr0_bupd (xs := [bufPtr, (BitVec.ofNat 64 cap + BitVec.ofNat 64 cap <<< 1) <<< 4, 8#64])
    (F := R) c.hNone c.hExt rfl rfl ?_ (by dsimp only [freeAnyPost]; prog_steps_block; exact hCont)
  dsimp only [freeAnyPre]; rw [bv64_mul48_shift (by omega)]
  exact Entails.trans (bupd_sep_pair Entails.rfl (bupd_intro _))
    (bupd_mono (Entails.trans (pure_sepConj_intro_left hbNe Entails.rfl) (by sep_perm)))

private theorem wp_dir_tail_dealloc (c : DirCtx) {bTail : BlockId}
    (hBlk : c.fn.blocks[bTail]? = some (dirDeallocTailBlk c.deallocSym c.deallocCc))
    (bufPtr : BitVec 64) (cap : Nat) (R : SepProp) (h48 : 48 * cap < 2 ^ 63) (hbNe : bufPtr ≠ 0#64)
    (hCont : (c.heap c.pa c.sa ∗ R) ⊢ c.tailPost []) :
    (|==> ptsToUninit bufPtr (48 * cap) ∗ c.block bufPtr (48 * cap) ∗ c.heap c.pa c.sa ∗ R) ⊢
      c.wpBlk bTail [.int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 cap)] := by
  refine c.enter hBlk ?_; dsimp only [dirDeallocTailBlk, List.reverse, List.reverseAux]; prog_steps_block
  refine wpProgTerm_tailCall_ext_gpr0_bupd (xs := [bufPtr, (BitVec.ofNat 64 cap + BitVec.ofNat 64 cap <<< 1) <<< 4, 8#64])
    (F := R) c.hNone c.hExt rfl rfl ?_ (by dsimp only [freeAnyPost]; exact hCont)
  dsimp only [freeAnyPre]; rw [bv64_mul48_shift (by omega)]
  exact Entails.trans (bupd_sep_pair Entails.rfl (bupd_intro _))
    (bupd_mono (Entails.trans (pure_sepConj_intro_left hbNe Entails.rfl) (by sep_perm)))

private theorem wp_dir_len_to_exit (c : DirCtx) {bInit bLatch bBody bKcall bVchk bVcall bExit : BlockId}
    (swap : Bool)
    (hInit : c.fn.blocks[bInit]? = some (dirInitBlk (if swap then 3 else 2) bBody))
    (hLatch : c.fn.blocks[bLatch]? = some (dirLoopLatchBlk bExit bBody))
    (hBody : c.fn.blocks[bBody]? = some (dirLoopKCheckBlk bVchk bKcall))
    (hKcall : c.fn.blocks[bKcall]? = some (dirLoopKCallBlk c.deallocSym c.deallocCc bVchk))
    (hVchk : c.fn.blocks[bVchk]? = some (dirLoopVCheckBlk bLatch bVcall))
    (hVcall : c.fn.blocks[bVcall]? = some (dirLoopVCallBlk c.deallocSym c.deallocCc bLatch))
    (selfPtr bufPtr : BitVec 64) (cap : Nat) (changed : List (List (BitVec 8) × List (BitVec 8))) (R : SepProp)
    (hle : changed.length ≤ cap) (hc63 : cap < 2 ^ 63) (hbBnd : bufPtr.toNat + 48 * cap ≤ 2 ^ 64)
    (hExit : ((if cap = 0 then emp else |==> ptsToUninit bufPtr (48 * cap) ∗ c.block bufPtr (48 * cap)) ∗ c.heap c.pa c.sa ∗ R) ⊢
      c.wpBlk bExit (if swap then [.int .w64 bufPtr, .int .w64 selfPtr] else [.int .w64 selfPtr, .int .w64 bufPtr])) :
    ((if cap = 0 then emp else DirEntrySliceOwn c.block bufPtr .full changed ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * changed.length)) (48 * (cap - changed.length)) ∗
        c.block bufPtr (48 * cap)) ∗ c.heap c.pa c.sa ∗ R) ⊢
      if (BitVec.ofNat 64 changed.length == 0#64) = true then
        c.wpBlk bExit (if swap then [.int .w64 bufPtr, .int .w64 selfPtr] else [.int .w64 selfPtr, .int .w64 bufPtr])
      else c.wpBlk bInit (if swap then [.int .w64 bufPtr, .int .w64 selfPtr, .int .w64 (BitVec.ofNat 64 changed.length)]
        else [.int .w64 selfPtr, .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 changed.length)]) := by
  cases changed with
  | nil =>
    simp only [List.length_nil, DirEntrySliceOwn, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, beq_self_eq_true, ↓reduceIte]
    by_cases hc : cap = 0
    · subst hc; simp only [↓reduceIte] at hExit ⊢; exact hExit
    · simp only [hc, ↓reduceIte] at hExit ⊢
      refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit bufPtr (48 * cap) ∗ (c.block bufPtr (48 * cap) ∗ c.heap c.pa c.sa ∗ R)) ?_
      exact Entails.trans (sepConj_mono (bupd_intro _) Entails.rfl) (Entails.trans (by sep_perm) hExit)
  | cons kv rest =>
    have hcne : cap ≠ 0 := by simp only [List.length_cons] at hle; omega
    have hnz : ((BitVec.ofNat 64 (kv :: rest).length == 0#64) = true) = False := by
      simp only [beq_iff_eq, eq_iff_iff, iff_false]; intro hz; have := ofNat64_eq_zero_of_lt (by omega) hz; simp at this
    simp only [hcne, hnz, ↓reduceIte] at hExit ⊢
    cases swap <;> simp only [Bool.false_eq_true, ↓reduceIte] at hInit hExit ⊢ <;>
    · refine c.enter hInit ?_; dsimp only [dirInitBlk, List.reverse, List.reverseAux]; prog_pure_n 2; prog_steps 1
      refine Entails.trans (by sep_perm : _ ⊢ DirEntrySliceOwn c.block bufPtr .full (kv :: rest) ∗ c.heap c.pa c.sa ∗
        (ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * (kv :: rest).length)) (48 * (cap - (kv :: rest).length)) ∗
          c.block bufPtr (48 * cap) ∗ R)) ?_
      refine wp_dir_entry_loop c hLatch hBody hKcall hVchk hVcall _ _ kv rest bufPtr _ (by omega) (by omega) ?_
      refine Entails.trans (by sep_perm : _ ⊢
        (|==> ptsToUninit bufPtr (48 * (kv :: rest).length) ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * (kv :: rest).length)) (48 * (cap - (kv :: rest).length))) ∗
        (c.block bufPtr (48 * cap) ∗ c.heap c.pa c.sa ∗ R)) ?_
      exact Entails.trans (sepConj_mono (bupd_uninit_merge_r rfl (by rw [← Nat.mul_add, Nat.add_sub_of_le hle])) Entails.rfl)
        (Entails.trans (by sep_perm) hExit)

private theorem wp_dir_non_tail_off (c : DirCtx) {bInit bLatch bBody bKcall bVchk bVcall bExit bDealloc bNext : BlockId}
    (dirOff : BitVec 64)
    (hInit : c.fn.blocks[bInit]? = some (dirInitBlk 2 bBody))
    (hLatch : c.fn.blocks[bLatch]? = some (dirLoopLatchBlk bExit bBody))
    (hBody : c.fn.blocks[bBody]? = some (dirLoopKCheckBlk bVchk bKcall))
    (hKcall : c.fn.blocks[bKcall]? = some (dirLoopKCallBlk c.deallocSym c.deallocCc bVchk))
    (hVchk : c.fn.blocks[bVchk]? = some (dirLoopVCheckBlk bLatch bVcall))
    (hVcall : c.fn.blocks[bVcall]? = some (dirLoopVCallBlk c.deallocSym c.deallocCc bLatch))
    (hExitBlk : c.fn.blocks[bExit]? = some (dirExitNonTailOffBlk dirOff bNext bDealloc))
    (hDeallocBlk : c.fn.blocks[bDealloc]? = some (dirDeallocNonTailBlk c.deallocSym c.deallocCc bNext))
    (selfPtr pathPtr bufPtr : BitVec 64) (pathLen cap : Nat)
    (changed : List (List (BitVec 8) × List (BitVec 8))) (R : SepProp)
    (hle : changed.length ≤ cap) (hc63 : cap < 2 ^ 63) (h48 : 48 * cap < 2 ^ 63)
    (hbNe : bufPtr ≠ 0#64) (hbBnd : bufPtr.toNat + 48 * cap ≤ 2 ^ 64)
    (hNext : (|==> ptsToUninit (selfPtr + dirOff) 40 ∗ c.heap c.pa c.sa ∗ R) ⊢ c.wpBlk bNext [.int .w64 selfPtr]) :
    ((ptsToU64 (selfPtr + dirOff) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 ((selfPtr + dirOff) + 8#64) .full bufPtr ∗
      ptsToU64 ((selfPtr + dirOff) + 16#64) .full (BitVec.ofNat 64 changed.length) ∗
      ptsToU64 ((selfPtr + dirOff) + 24#64) .full pathPtr ∗ ptsToU64 ((selfPtr + dirOff) + 32#64) .full (BitVec.ofNat 64 pathLen) ∗
      (if cap = 0 then emp else DirEntrySliceOwn c.block bufPtr .full changed ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * changed.length)) (48 * (cap - changed.length)) ∗
        c.block bufPtr (48 * cap))) ∗ c.heap c.pa c.sa ∗ R) ⊢
      if (BitVec.ofNat 64 changed.length == 0#64) = true then c.wpBlk bExit [.int .w64 selfPtr, .int .w64 bufPtr]
      else c.wpBlk bInit [.int .w64 selfPtr, .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 changed.length)] := by
  let hdr := ptsToU64 (selfPtr + dirOff) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 ((selfPtr + dirOff) + 8#64) .full bufPtr ∗
    ptsToU64 ((selfPtr + dirOff) + 16#64) .full (BitVec.ofNat 64 changed.length) ∗
    ptsToU64 ((selfPtr + dirOff) + 24#64) .full pathPtr ∗ ptsToU64 ((selfPtr + dirOff) + 32#64) .full (BitVec.ofNat 64 pathLen)
  refine Entails.trans (by dsimp only [hdr]; sep_perm : _ ⊢
    (if cap = 0 then emp else DirEntrySliceOwn c.block bufPtr .full changed ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * changed.length)) (48 * (cap - changed.length)) ∗
      c.block bufPtr (48 * cap)) ∗ c.heap c.pa c.sa ∗ (hdr ∗ R)) ?_
  refine wp_dir_len_to_exit c false hInit hLatch hBody hKcall hVchk hVcall selfPtr bufPtr cap changed (hdr ∗ R) hle hc63 hbBnd ?_
  refine c.enter hExitBlk ?_; dsimp only [dirExitNonTailOffBlk, List.reverse, List.reverseAux, hdr]; prog_steps_block
  by_cases hc_z : cap = 0
  · subst hc_z; simp only [↓reduceIte]; prog_branch
    exact Entails.trans (by dsimp only [hdr]; sep_perm : _ ⊢ hdr ∗ (c.heap c.pa c.sa ∗ R))
      (Entails.trans (sepConj_mono (uninit_of_dirHdr40 (selfPtr + dirOff) _ _ _ _ _) Entails.rfl) hNext)
  · simp only [hc_z, ↓reduceIte]
    have hc_bv : BitVec.ofNat 64 cap ≠ 0#64 := fun hz => hc_z (ofNat64_eq_zero_of_lt (by omega) hz)
    prog_branch
    refine Entails.trans (by dsimp only [hdr]; sep_perm : _ ⊢
      |==> ptsToUninit bufPtr (48 * cap) ∗ c.block bufPtr (48 * cap) ∗ c.heap c.pa c.sa ∗ (hdr ∗ R)) ?_
    refine wp_dir_non_tail_dealloc c hDeallocBlk selfPtr bufPtr cap (hdr ∗ R) h48 hbNe ?_
    exact Entails.trans (by sep_perm : _ ⊢ hdr ∗ (c.heap c.pa c.sa ∗ R))
      (Entails.trans (sepConj_mono (uninit_of_dirHdr40 (selfPtr + dirOff) _ _ _ _ _) Entails.rfl) hNext)

private theorem wp_dir_tail_off (c : DirCtx) {bInit bLatch bBody bKcall bVchk bVcall bExit bTail bRet : BlockId}
    (dirOff : BitVec 64)
    (hInit : c.fn.blocks[bInit]? = some (dirInitBlk 2 bBody))
    (hLatch : c.fn.blocks[bLatch]? = some (dirLoopLatchBlk bExit bBody))
    (hBody : c.fn.blocks[bBody]? = some (dirLoopKCheckBlk bVchk bKcall))
    (hKcall : c.fn.blocks[bKcall]? = some (dirLoopKCallBlk c.deallocSym c.deallocCc bVchk))
    (hVchk : c.fn.blocks[bVchk]? = some (dirLoopVCheckBlk bLatch bVcall))
    (hVcall : c.fn.blocks[bVcall]? = some (dirLoopVCallBlk c.deallocSym c.deallocCc bLatch))
    (hExitBlk : c.fn.blocks[bExit]? = some (dirExitTailOffBlk dirOff bRet bTail))
    (hTailBlk : c.fn.blocks[bTail]? = some (dirDeallocTailBlk c.deallocSym c.deallocCc))
    (hRetBlk : c.fn.blocks[bRet]? = some dirRetBlk)
    (selfPtr pathPtr bufPtr : BitVec 64) (pathLen cap : Nat)
    (changed : List (List (BitVec 8) × List (BitVec 8))) (R : SepProp)
    (hle : changed.length ≤ cap) (hc63 : cap < 2 ^ 63) (h48 : 48 * cap < 2 ^ 63)
    (hbNe : bufPtr ≠ 0#64) (hbBnd : bufPtr.toNat + 48 * cap ≤ 2 ^ 64)
    (hPost : (|==> ptsToUninit (selfPtr + dirOff) 40 ∗ c.heap c.pa c.sa ∗ R) ⊢ c.post [])
    (hTail : (|==> ptsToUninit (selfPtr + dirOff) 40 ∗ c.heap c.pa c.sa ∗ R) ⊢ c.tailPost []) :
    ((ptsToU64 (selfPtr + dirOff) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 ((selfPtr + dirOff) + 8#64) .full bufPtr ∗
      ptsToU64 ((selfPtr + dirOff) + 16#64) .full (BitVec.ofNat 64 changed.length) ∗
      ptsToU64 ((selfPtr + dirOff) + 24#64) .full pathPtr ∗ ptsToU64 ((selfPtr + dirOff) + 32#64) .full (BitVec.ofNat 64 pathLen) ∗
      (if cap = 0 then emp else DirEntrySliceOwn c.block bufPtr .full changed ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * changed.length)) (48 * (cap - changed.length)) ∗
        c.block bufPtr (48 * cap))) ∗ c.heap c.pa c.sa ∗ R) ⊢
      if (BitVec.ofNat 64 changed.length == 0#64) = true then c.wpBlk bExit [.int .w64 selfPtr, .int .w64 bufPtr]
      else c.wpBlk bInit [.int .w64 selfPtr, .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 changed.length)] := by
  let hdr := ptsToU64 (selfPtr + dirOff) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 ((selfPtr + dirOff) + 8#64) .full bufPtr ∗
    ptsToU64 ((selfPtr + dirOff) + 16#64) .full (BitVec.ofNat 64 changed.length) ∗
    ptsToU64 ((selfPtr + dirOff) + 24#64) .full pathPtr ∗ ptsToU64 ((selfPtr + dirOff) + 32#64) .full (BitVec.ofNat 64 pathLen)
  refine Entails.trans (by dsimp only [hdr]; sep_perm : _ ⊢
    (if cap = 0 then emp else DirEntrySliceOwn c.block bufPtr .full changed ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * changed.length)) (48 * (cap - changed.length)) ∗
      c.block bufPtr (48 * cap)) ∗ c.heap c.pa c.sa ∗ (hdr ∗ R)) ?_
  refine wp_dir_len_to_exit c false hInit hLatch hBody hKcall hVchk hVcall selfPtr bufPtr cap changed (hdr ∗ R) hle hc63 hbBnd ?_
  refine c.enter hExitBlk ?_; dsimp only [dirExitTailOffBlk, List.reverse, List.reverseAux, hdr]; prog_steps_block
  by_cases hc_z : cap = 0
  · subst hc_z; simp only [↓reduceIte]; prog_branch
    refine c.enter hRetBlk ?_; dsimp only [dirRetBlk, List.reverse, List.reverseAux]; prog_steps_block
    exact Entails.trans (by dsimp only [hdr]; sep_perm : _ ⊢ hdr ∗ (c.heap c.pa c.sa ∗ R))
      (Entails.trans (sepConj_mono (uninit_of_dirHdr40 (selfPtr + dirOff) _ _ _ _ _) Entails.rfl) hPost)
  · simp only [hc_z, ↓reduceIte]
    have hc_bv : BitVec.ofNat 64 cap ≠ 0#64 := fun hz => hc_z (ofNat64_eq_zero_of_lt (by omega) hz)
    prog_branch
    refine Entails.trans (by dsimp only [hdr]; sep_perm : _ ⊢
      |==> ptsToUninit bufPtr (48 * cap) ∗ c.block bufPtr (48 * cap) ∗ c.heap c.pa c.sa ∗ (hdr ∗ R)) ?_
    refine wp_dir_tail_dealloc c hTailBlk bufPtr cap (hdr ∗ R) h48 hbNe ?_
    exact Entails.trans (by sep_perm : _ ⊢ hdr ∗ (c.heap c.pa c.sa ∗ R))
      (Entails.trans (sepConj_mono (uninit_of_dirHdr40 (selfPtr + dirOff) _ _ _ _ _) Entails.rfl) hTail)

/-! ## 3. `drop_glue<SessionFiles>` (`cliDropGlueSessionFilesAtom`, `37i`, `40` B) -/

@[expose] def dropGlueSessionFilesSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr pathPtr : BitVec 64) (pathLen : Nat)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 48 + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr⌝ ∗ DirOwn block selfPtr pathPtr pathLen .full changed ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit selfPtr 40 ∗ heap physAvail slotsAvail

theorem cli_drop_glue_session_files_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfPtr pathPtr : BitVec 64) (pathLen : Nat)
    (changed : List (List (BitVec 8) × List (BitVec 8))) (physAvail slotsAvail : Nat)
    (hpl : CliStoresDropPlacement pl) (hctx : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliDropGlueSessionFilesAtom.id) ctx
      (dropGlueSessionFilesSpec m.Heap m.Block selfPtr pathPtr pathLen changed
        physAvail slotsAvail m.freeStackNeed) := by
  let symAddr : SymId → BitVec 64 := fun s =>
    if s == 0 then pl.symAddr rustDeallocSym else pl.atomAddr cliDropGlueSessionFilesAtom.id
  let stackOf : SymId → Nat := fun s => if s == 0 then m.freeStackNeed else 48 + m.freeStackNeed
  let ext : Arm64EnvCtx :=
    (Arm64EnvCtx.empty symAddr cliStoresDrop1_ccTable).withCall 0 1 (freeAnyV4Spec 1 m.Heap m.Block physAvail slotsAvail)
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (arm64ExtSound_empty symAddr cliStoresDrop1_ccTable stackOf)
      rfl (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (freeAnyNoRefund_abiCallOk m physAvail slotsAvail hpl hrt hm)
  let prog : MidProg := MidProg.add MidProg.empty 1 { fn := cliStoresDrop1_l2, cc := 0 }
  have hCode : ctx ⊢ CodeAtomLoaded cliDropGlueSessionFilesAtom pl := Entails.trans hctx (by unfold CliStoresDropLoadedCtx; sep_cancel)
  have hVen : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded cliDropGlueSessionFilesAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers _))
  have hLinked : Arm64ProgLinked onExit ctx prog ext stackOf .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty hExtSound) rfl fun envCtx _ _ _ hCalls =>
      arm64NoTpidr_to_with (cliStoresDrop1_lowerSoundWith onExit pl ctx envCtx m.freeStackNeed
        (fun _ => m.freeStackNeed) hCode hVen (fun _ _ => Nat.le_refl _)
        (fun desc calleeCc sig spec hmem hlu hsig hcall => by
          simp only [cliStoresDrop1_hints, List.mem_singleton] at hmem; subst hmem
          refine ⟨rfl, ?_⟩
          rw [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase,
            show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          exact hCalls 0 1 calleeCc sig spec hlu hsig hcall)).forget
  apply AtomSep.AbiCallOk.elim_post_bupd
  refine abiCallOk_of_wpProgCall_gpr (sym := 1) (ccId := 0) (nArgs := 1) (nRets := 0) (tp := 0#64)
    hLinked rfl (Nat.le_refl _)
    (fun xs => match xs with
      | [p] => ⌜p = selfPtr⌝ ∗ DirOwn m.Block selfPtr pathPtr pathLen .full changed ∗ m.Heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun _ _ => |==> (ptsToUninit selfPtr 40 ∗ m.Heap physAvail slotsAvail))
    (fun rb => by dsimp [dropGlueSessionFilesSpec, aapcs64GprVals]; exact Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hlen; rcases xs with _ | ⟨p, _ | _⟩ <;> simp at hlen
  refine Entails.trans (Entails.trans (sepConj_mono (by sep_cancel : ctx ⊢ emp) Entails.rfl) (by sep_perm)) ?_
  refine pure_sepConj_elim_left fun hp => ?_; subst p
  refine unpack_dir_l selfPtr pathPtr pathLen changed fun cap bufPtr _ hle hc63 h48 hbNe _ hbBnd => ?_
  prog_inline; intro ab _; dsimp only [List.map]
  let postSf : List Val → SepProp := fun rets => matchGprList 0 rets fun _ => |==> (ptsToUninit selfPtr 40 ∗ m.Heap physAvail slotsAvail)
  let dc : DirCtx := ⟨onExit, prog, ext, { tlsBase := 0#64 }, cliStoresDrop1_l2, ab, postSf, postSf,
    m.Heap, m.Block, physAvail, slotsAvail, 0, 1, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
  let hdr := ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
    ptsToU64 (selfPtr + 16#64) .full (BitVec.ofNat 64 changed.length) ∗
    ptsToU64 (selfPtr + 24#64) .full pathPtr ∗ ptsToU64 (selfPtr + 32#64) .full (BitVec.ofNat 64 pathLen)
  prog_enter; prog_steps_block
  refine Entails.trans (by dsimp only [hdr]; sep_perm : _ ⊢
    (if cap = 0 then emp else DirEntrySliceOwn m.Block bufPtr .full changed ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * changed.length)) (48 * (cap - changed.length)) ∗ m.Block bufPtr (48 * cap)) ∗
    m.Heap physAvail slotsAvail ∗ hdr) ?_
  refine wp_dir_len_to_exit dc true (bInit := 1) (bLatch := 2) (bBody := 3) (bKcall := 4) (bVchk := 5)
    (bVcall := 6) (bExit := 7) rfl rfl rfl rfl rfl rfl selfPtr bufPtr cap changed hdr hle hc63 hbBnd ?_
  dsimp only [dc, DirCtx.wpBlk, DirCtx.arch, hdr]; prog_enter; prog_steps_block
  by_cases hc_z : cap = 0
  · subst hc_z; simp only [↓reduceIte]; prog_branch; prog_enter; prog_steps_block; dsimp only [postSf, matchGprList]
    exact Entails.trans (by dsimp only [hdr]; sep_perm : _ ⊢ hdr ∗ m.Heap physAvail slotsAvail)
      (bupd_sep_pair (uninit_of_dirHdr40 selfPtr _ _ _ _ _) (bupd_intro _))
  · simp only [hc_z, ↓reduceIte]
    have hc_bv : BitVec.ofNat 64 cap ≠ 0#64 := fun hz => hc_z (ofNat64_eq_zero_of_lt (by omega) hz)
    prog_branch
    refine Entails.trans (by dsimp only [hdr]; sep_perm : _ ⊢
      |==> ptsToUninit bufPtr (48 * cap) ∗ m.Block bufPtr (48 * cap) ∗ m.Heap physAvail slotsAvail ∗ hdr) ?_
    refine wp_dir_tail_dealloc dc (bTail := 8) rfl bufPtr cap hdr h48 hbNe ?_
    dsimp only [dc, postSf, matchGprList]
    exact Entails.trans (bupd_sep_pair (bupd_intro _) (uninit_of_dirHdr40 selfPtr _ _ _ _ _)) (bupd_mono (by sep_perm))

/-! ## 4. `drop_glue<IdentityFiles>` (`cliDropGlueIdentityFilesAtom`, `62i`, `80` B) -/

@[expose] def dropGlueIdentityFilesSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr p0 : BitVec 64) (l0 : Nat) (p1 : BitVec 64) (l1 : Nat)
    (ch0 ch1 : List (List (BitVec 8) × List (BitVec 8)))
    (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 48 + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr⌝ ∗ IdentityFilesOwn block selfPtr p0 l0 p1 l1 .full ch0 ch1 ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit selfPtr 80 ∗ heap physAvail slotsAvail

theorem cli_drop_glue_identity_files_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfPtr p0 : BitVec 64) (l0 : Nat) (p1 : BitVec 64) (l1 : Nat)
    (ch0 ch1 : List (List (BitVec 8) × List (BitVec 8))) (physAvail slotsAvail : Nat)
    (hpl : CliStoresDropPlacement pl) (hctx : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliDropGlueIdentityFilesAtom.id) ctx
      (dropGlueIdentityFilesSpec m.Heap m.Block selfPtr p0 l0 p1 l1 ch0 ch1
        physAvail slotsAvail m.freeStackNeed) := by
  let symAddr : SymId → BitVec 64 := fun s =>
    if s == 0 then pl.symAddr rustDeallocSym else pl.atomAddr cliDropGlueIdentityFilesAtom.id
  let stackOf : SymId → Nat := fun s => if s == 0 then m.freeStackNeed else 48 + m.freeStackNeed
  let ext : Arm64EnvCtx :=
    (Arm64EnvCtx.empty symAddr cliStoresDrop2_ccTable).withCall 0 1 (freeAnyV4Spec 1 m.Heap m.Block physAvail slotsAvail)
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (arm64ExtSound_empty symAddr cliStoresDrop2_ccTable stackOf)
      rfl (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (freeAnyNoRefund_abiCallOk m physAvail slotsAvail hpl hrt hm)
  let prog : MidProg := MidProg.add MidProg.empty 1 { fn := cliStoresDrop2_l2, cc := 0 }
  have hCode : ctx ⊢ CodeAtomLoaded cliDropGlueIdentityFilesAtom pl := Entails.trans hctx (by unfold CliStoresDropLoadedCtx; sep_cancel)
  have hVen : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded cliDropGlueIdentityFilesAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers _))
  have hLinked : Arm64ProgLinked onExit ctx prog ext stackOf .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty hExtSound) rfl fun envCtx _ _ _ hCalls =>
      arm64NoTpidr_to_with (cliStoresDrop2_lowerSoundWith onExit pl ctx envCtx m.freeStackNeed
        (fun _ => m.freeStackNeed) hCode hVen (fun _ _ => Nat.le_refl _)
        (fun desc calleeCc sig spec hmem hlu hsig hcall => by
          simp only [cliStoresDrop2_hints, List.mem_singleton] at hmem; subst hmem
          refine ⟨rfl, ?_⟩
          rw [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase,
            show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          exact hCalls 0 1 calleeCc sig spec hlu hsig hcall)).forget
  apply AtomSep.AbiCallOk.elim_post_bupd
  refine abiCallOk_of_wpProgCall_gpr (sym := 1) (ccId := 0) (nArgs := 1) (nRets := 0) (tp := 0#64)
    hLinked rfl (Nat.le_refl _)
    (fun xs => match xs with
      | [p] => ⌜p = selfPtr⌝ ∗ IdentityFilesOwn m.Block selfPtr p0 l0 p1 l1 .full ch0 ch1 ∗ m.Heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun _ _ => |==> (ptsToUninit selfPtr 80 ∗ m.Heap physAvail slotsAvail))
    (fun rb => by dsimp [dropGlueIdentityFilesSpec, aapcs64GprVals]; exact Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hlen; rcases xs with _ | ⟨p, _ | _⟩ <;> simp at hlen
  refine Entails.trans (Entails.trans (sepConj_mono (by sep_cancel : ctx ⊢ emp) Entails.rfl) (by sep_perm)) ?_
  refine pure_sepConj_elim_left fun hp => ?_; subst p
  dsimp only [IdentityFilesOwn]; refine pure_sep_l fun _ => ?_
  prog_inline; intro ab _; dsimp only [List.map]
  let postIf : List Val → SepProp := fun rets => matchGprList 0 rets fun _ => |==> (ptsToUninit selfPtr 80 ∗ m.Heap physAvail slotsAvail)
  let dc : DirCtx := ⟨onExit, prog, ext, { tlsBase := 0#64 }, cliStoresDrop2_l2, ab, postIf, postIf,
    m.Heap, m.Block, physAvail, slotsAvail, 0, 1, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
  have hB9 : (|==> ptsToUninit selfPtr 40 ∗ DirOwn m.Block (selfPtr + 40#64) p1 l1 .full ch1 ∗ m.Heap physAvail slotsAvail) ⊢
      dc.wpBlk 9 [.int .w64 selfPtr] := by
    refine Entails.trans (by sep_perm : _ ⊢
      DirOwn m.Block (selfPtr + 40#64) p1 l1 .full ch1 ∗ (|==> ptsToUninit selfPtr 40 ∗ m.Heap physAvail slotsAvail)) ?_
    refine unpack_dir_l (selfPtr + 40#64) p1 l1 ch1 fun c1 b1 _ hle1 hc1 h48_1 hb1Ne _ hb1Bnd => ?_
    have had48 : (selfPtr + 40#64) + 8#64 = selfPtr + 48#64 := by bv_omega
    have had56 : (selfPtr + 40#64) + 16#64 = selfPtr + 56#64 := by bv_omega
    dsimp only [dc, DirCtx.wpBlk, DirCtx.arch]; prog_enter; rw [had48, had56]; prog_steps_block; rw [← had48, ← had56]
    have hClose : (|==> ptsToUninit (selfPtr + 40#64) 40 ∗ m.Heap physAvail slotsAvail ∗ |==> ptsToUninit selfPtr 40) ⊢ postIf [] := by
      dsimp only [postIf, matchGprList]
      refine Entails.trans (by sep_perm : _ ⊢ (|==> ptsToUninit selfPtr 40 ∗ |==> ptsToUninit (selfPtr + 40#64) 40) ∗ m.Heap physAvail slotsAvail) ?_
      exact Entails.trans (sepConj_mono (bupd_uninit_merge rfl (by decide : 40 + 40 = 80)) Entails.rfl) (bupd_sep_pair Entails.rfl (bupd_intro _))
    exact Entails.trans (by dsimp only [dc]; sep_perm)
      (wp_dir_tail_off dc (bInit := 10) (bLatch := 11) (bBody := 12) (bKcall := 13) (bVchk := 14)
        (bVcall := 15) (bExit := 16) (bTail := 17) (bRet := 18) 40#64
        rfl rfl rfl rfl rfl rfl rfl rfl rfl selfPtr p1 b1 l1 c1 ch1 (|==> ptsToUninit selfPtr 40)
        hle1 hc1 h48_1 hb1Ne hb1Bnd hClose hClose)
  refine Entails.trans (by sep_perm : _ ⊢
    DirOwn m.Block selfPtr p0 l0 .full ch0 ∗ (DirOwn m.Block (selfPtr + 40#64) p1 l1 .full ch1 ∗ m.Heap physAvail slotsAvail)) ?_
  refine unpack_dir_l selfPtr p0 l0 ch0 fun c0 b0 _ hle0 hc0 h48_0 hb0Ne _ hb0Bnd => ?_
  prog_enter; prog_steps_block
  let hdr0 := ptsToU64 selfPtr .full (BitVec.ofNat 64 c0) ∗ ptsToU64 (selfPtr + 8#64) .full b0 ∗
    ptsToU64 (selfPtr + 16#64) .full (BitVec.ofNat 64 ch0.length) ∗
    ptsToU64 (selfPtr + 24#64) .full p0 ∗ ptsToU64 (selfPtr + 32#64) .full (BitVec.ofNat 64 l0)
  refine Entails.trans (by dsimp only [hdr0]; sep_perm : _ ⊢
    (if c0 = 0 then emp else DirEntrySliceOwn m.Block b0 .full ch0 ∗
      ptsToUninit (b0 + BitVec.ofNat 64 (48 * ch0.length)) (48 * (c0 - ch0.length)) ∗ m.Block b0 (48 * c0)) ∗
    m.Heap physAvail slotsAvail ∗ (hdr0 ∗ DirOwn m.Block (selfPtr + 40#64) p1 l1 .full ch1)) ?_
  refine wp_dir_len_to_exit dc false (bInit := 1) (bLatch := 2) (bBody := 3) (bKcall := 4) (bVchk := 5)
    (bVcall := 6) (bExit := 7) rfl rfl rfl rfl rfl rfl selfPtr b0 c0 ch0 _ hle0 hc0 hb0Bnd ?_
  dsimp only [dc, DirCtx.wpBlk, DirCtx.arch, hdr0]; prog_enter; prog_steps_block
  by_cases hc_z : c0 = 0
  · subst hc_z; simp only [↓reduceIte]; prog_branch
    exact Entails.trans (by dsimp only [hdr0]; sep_perm : _ ⊢ hdr0 ∗ (DirOwn m.Block (selfPtr + 40#64) p1 l1 .full ch1 ∗ m.Heap physAvail slotsAvail))
      (Entails.trans (sepConj_mono (uninit_of_dirHdr40 selfPtr _ _ _ _ _) Entails.rfl) hB9)
  · simp only [hc_z, ↓reduceIte]
    have hc_bv : BitVec.ofNat 64 c0 ≠ 0#64 := fun hz => hc_z (ofNat64_eq_zero_of_lt (by omega) hz)
    prog_branch
    refine Entails.trans (by dsimp only [hdr0]; sep_perm : _ ⊢
      |==> ptsToUninit b0 (48 * c0) ∗ m.Block b0 (48 * c0) ∗ m.Heap physAvail slotsAvail ∗
      (hdr0 ∗ DirOwn m.Block (selfPtr + 40#64) p1 l1 .full ch1)) ?_
    refine wp_dir_non_tail_dealloc dc (bDealloc := 8) (bNext := 9) rfl selfPtr b0 c0 _ h48_0 hb0Ne ?_
    exact Entails.trans (by sep_perm : _ ⊢ hdr0 ∗ (DirOwn m.Block (selfPtr + 40#64) p1 l1 .full ch1 ∗ m.Heap physAvail slotsAvail))
      (Entails.trans (sepConj_mono (uninit_of_dirHdr40 selfPtr _ _ _ _ _) Entails.rfl) hB9)

/-! ## 5. `drop_glue<Stores>` (`cliDropGlueStoresAtom`, `115i`, `320` B) -/

private abbrev IdFilesTuple :=
  BitVec 64 × Nat × BitVec 64 × Nat × List (List (BitVec 8) × List (BitVec 8)) × List (List (BitVec 8) × List (BitVec 8))

private def dropIdentityFilesAnySpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail freeSN : Nat) : AbiSpec where
  stackNeed := 48 + freeSN
  pre := fun rb =>
    (∃ₛ t : IdFilesTuple, IdentityFilesOwn block rb.x0 t.1 t.2.1 t.2.2.1 t.2.2.2.1 .full t.2.2.2.2.1 t.2.2.2.2.2) ∗
    heap physAvail slotsAvail
  post := fun rb _ => ptsToUninit rb.x0 80 ∗ heap physAvail slotsAvail

private theorem dropIdentityFilesAny_abiCallOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pa sa : Nat)
    (hpl : CliStoresDropPlacement pl) (hctx : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliDropGlueIdentityFilesAtom.id) ctx
      (dropIdentityFilesAnySpec m.Heap m.Block pa sa m.freeStackNeed) := by
  intro rb0 stackCap hsp0 hcap; dsimp only [dropIdentityFilesAnySpec]
  refine AtomSep.Reaches.mono_pre (by sep_perm : _ ⊢
    (∃ₛ t : IdFilesTuple, IdentityFilesOwn m.Block rb0.x0 t.1 t.2.1 t.2.2.1 t.2.2.2.1 .full t.2.2.2.2.1 t.2.2.2.2.2) ∗
    (ctx ∗ AtomSep.regsOwn rb0 ∗ AtomSep.StackBelow rb0.sp stackCap ∗ m.Heap pa sa)) ?_
  rw [AtomSep.sepExists_sepConj_left]
  refine AtomSep.Reaches.exists_left fun ⟨p0, l0, p1, l1, ch0, ch1⟩ => ?_
  refine AtomSep.Reaches.mono_pre ?_
    (cli_drop_glue_identity_files_atom_ok m rb0.x0 p0 l0 p1 l1 ch0 ch1 pa sa hpl hctx hrt hm rb0 stackCap hsp0 hcap)
  dsimp only [dropGlueIdentityFilesSpec]
  exact Entails.trans (pure_sepConj_intro_left (rfl : rb0.x0 = rb0.x0) Entails.rfl) (by sep_perm)

private def dropIfAnyPre (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pa sa : Nat) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [p] => (∃ₛ t : IdFilesTuple, IdentityFilesOwn block p t.1 t.2.1 t.2.2.1 t.2.2.2.1 .full t.2.2.2.2.1 t.2.2.2.2.2) ∗ heap pa sa
  | _ => ⌜False⌝

private def dropIfAnyPost (heap : Nat → Nat → SepProp) (pa sa : Nat) (xs _ : List (BitVec 64)) : SepProp :=
  match xs with | [p] => ptsToUninit p 80 ∗ heap pa sa | _ => ⌜False⌝

private def dropIfAnyV4Spec (ccId : CallConvId) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (pa sa : Nat) :=
  mkV4GprSpec ccId 1 0 (dropIfAnyPre heap block pa sa) (dropIfAnyPost heap pa sa)

@[expose] def dropGlueStoresSpec (pl : LinkPlacement) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (st : StoresState)
    (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 96 + freeStackNeed
  pre := fun rb => ⌜rb.x0 = selfPtr⌝ ∗ StoresOwn pl block selfPtr .full st ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit selfPtr 320 ∗ heap physAvail slotsAvail

#derive_abi_frames dropGlueStoresSpec

private theorem fold_id_files_exists (block : BitVec 64 → Nat → SepProp)
    (p p0 : BitVec 64) (l0 : Nat) (p1 : BitVec 64) (l1 : Nat)
    (ch0 ch1 : List (List (BitVec 8) × List (BitVec 8))) (hbnd : p.toNat + 80 ≤ 2 ^ 64) :
    (DirOwn block p p0 l0 .full ch0 ∗ DirOwn block (p + 40#64) p1 l1 .full ch1) ⊢
      ∃ₛ t : IdFilesTuple, IdentityFilesOwn block p t.1 t.2.1 t.2.2.1 t.2.2.2.1 .full t.2.2.2.2.1 t.2.2.2.2.2 :=
  Entails.trans (pure_sepConj_intro_left hbnd Entails.rfl)
    (AtomSep.sepExists_intro
      (fun t : IdFilesTuple => IdentityFilesOwn block p t.1 t.2.1 t.2.2.1 t.2.2.2.1 .full t.2.2.2.2.1 t.2.2.2.2.2)
      (p0, l0, p1, l1, ch0, ch1))

theorem cli_drop_glue_stores_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfPtr : BitVec 64) (st : StoresState) (physAvail slotsAvail : Nat)
    (hpl : CliStoresDropPlacement pl) (hctx : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliDropGlueStoresAtom.id) ctx
      (dropGlueStoresSpec pl m.Heap m.Block selfPtr st physAvail slotsAvail m.freeStackNeed) := by
  let symAddr : SymId → BitVec 64 := fun s =>
    if s == 0 then pl.atomAddr cliDropGlueIdentityFilesAtom.id
    else if s == 1 then pl.symAddr rustDeallocSym
    else pl.atomAddr cliDropGlueStoresAtom.id
  let stackOf : SymId → Nat := fun s =>
    if s == 0 then 48 + m.freeStackNeed else if s == 1 then m.freeStackNeed else 96 + m.freeStackNeed
  let ext : Arm64EnvCtx :=
    ((Arm64EnvCtx.empty symAddr cliStoresDrop3_ccTable).withCall 0 1
      (dropIfAnyV4Spec 1 m.Heap m.Block physAvail slotsAvail)).withCall 1 2
      (freeAnyV4Spec 2 m.Heap m.Block physAvail slotsAvail)
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (arm64ExtSound_withCall_abiCallOk_gpr (arm64ExtSound_empty symAddr cliStoresDrop3_ccTable stackOf)
        rfl (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (dropIdentityFilesAny_abiCallOk m physAvail slotsAvail hpl hctx hrt hm))
      rfl (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (freeAnyNoRefund_abiCallOk m physAvail slotsAvail hpl hrt hm)
  let prog : MidProg := MidProg.add MidProg.empty 2 { fn := cliStoresDrop3_l2, cc := 0 }
  have hCode : ctx ⊢ CodeAtomLoaded cliDropGlueStoresAtom pl := Entails.trans hctx (by unfold CliStoresDropLoadedCtx; sep_cancel)
  have hVen : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded cliDropGlueStoresAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers _))
  have hLinked : Arm64ProgLinked onExit ctx prog ext stackOf .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty hExtSound) rfl fun envCtx _ _ _ hCalls => by
      have hlo := arm64NoTpidr_to_with (cliStoresDrop3_lowerSoundWith onExit pl ctx envCtx (48 + m.freeStackNeed)
        (fun d => stackOf d.sym) hCode hVen
        (fun d hd => by simp only [cliStoresDrop3_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
                        rcases hd with rfl | rfl <;> dsimp [stackOf] <;> omega)
        (fun desc calleeCc sig spec hmem hlu hsig hcall => by
          simp only [cliStoresDrop3_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl
          · refine ⟨rfl, ?_⟩
            rw [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase,
              show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero]
            exact hCalls 0 1 calleeCc sig spec hlu hsig hcall
          · refine ⟨rfl, ?_⟩
            rw [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase,
              show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
            exact hCalls 1 2 calleeCc sig spec hlu hsig hcall)).forget
      rwa [show cliStoresDrop3_hints.frameSize + (48 + m.freeStackNeed) = 96 + m.freeStackNeed by
        dsimp [cliStoresDrop3_hints]; omega] at hlo
  apply AtomSep.AbiCallOk.elim_post_bupd
  refine abiCallOk_of_wpProgCall_gpr (sym := 2) (ccId := 0) (nArgs := 1) (nRets := 0) (tp := 0#64)
    hLinked rfl (Nat.le_refl _)
    (fun xs => match xs with
      | [p] => ⌜p = selfPtr⌝ ∗ StoresOwn pl m.Block selfPtr .full st ∗ m.Heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun _ _ => |==> (ptsToUninit selfPtr 320 ∗ m.Heap physAvail slotsAvail))
    (fun rb => by dsimp [dropGlueStoresSpec, aapcs64GprVals]; exact Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hlen; rcases xs with _ | ⟨p, _ | _⟩ <;> simp at hlen
  refine Entails.trans (Entails.trans (sepConj_mono (by sep_cancel : ctx ⊢ emp) Entails.rfl) (by sep_perm)) ?_
  refine pure_sepConj_elim_left fun hp => ?_; subst p
  dsimp only [StoresOwn]; refine pure_sep_l fun hbnd320 => ?_
  prog_inline; intro ab _; dsimp only [List.map]
  let postSt : List Val → SepProp := fun rets => matchGprList 0 rets fun _ => |==> (ptsToUninit selfPtr 320 ∗ m.Heap physAvail slotsAvail)
  have hExtIf : ext.calls 0 1 (dropIfAnyV4Spec 1 m.Heap m.Block physAvail slotsAvail) := Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  let dc : DirCtx := ⟨onExit, prog, ext, { tlsBase := 0#64 }, cliStoresDrop3_l2, ab, postSt, postSt,
    m.Heap, m.Block, physAvail, slotsAvail, 1, 2, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
  let pSig := pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id
  let pKyb0 := pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id
  let pKyb1 := pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id
  let pOt := pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id
  let pSs := pl.atomAddr cst8Atom.id
  let pPub := pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id
  let dSig := DirOwn m.Block (selfPtr + 80#64) pSig 15 .full st.signed
  let dKyb0 := DirOwn m.Block (selfPtr + 120#64) pKyb0 23 .full st.kyberOneTime
  let dKyb1 := DirOwn m.Block (selfPtr + 160#64) pKyb1 26 .full st.kyberLastResort
  let dOt := DirOwn m.Block (selfPtr + 200#64) pOt 17 .full st.oneTime
  let dSs := DirOwn m.Block (selfPtr + 240#64) pSs 8 .full st.sessions
  let dPub := DirOwn m.Block (selfPtr + 280#64) pPub 6 .full st.pubDir
  -- B27: drop `pubDir` (`+280`, tail) -> merge `280 + 40 = 320`
  have hB27 : (|==> ptsToUninit selfPtr 280 ∗ dPub ∗ m.Heap physAvail slotsAvail) ⊢ dc.wpBlk 27 [.int .w64 selfPtr] := by
    refine Entails.trans (by sep_perm : _ ⊢ dPub ∗ (|==> ptsToUninit selfPtr 280 ∗ m.Heap physAvail slotsAvail)) ?_
    refine unpack_dir_l (selfPtr + 280#64) pPub 6 st.pubDir fun c b _ hle hc h48 hbNe _ hbBnd => ?_
    have h1 : (selfPtr + 280#64) + 8#64 = selfPtr + 288#64 := by bv_omega
    have h2 : (selfPtr + 280#64) + 16#64 = selfPtr + 296#64 := by bv_omega
    dsimp only [dc, DirCtx.wpBlk, DirCtx.arch]; prog_enter; rw [h1, h2]; prog_steps_block; rw [← h1, ← h2]
    have hClose : (|==> ptsToUninit (selfPtr + 280#64) 40 ∗ m.Heap physAvail slotsAvail ∗ |==> ptsToUninit selfPtr 280) ⊢ postSt [] := by
      dsimp only [postSt, matchGprList]
      refine Entails.trans (by sep_perm : _ ⊢ (|==> ptsToUninit selfPtr 280 ∗ |==> ptsToUninit (selfPtr + 280#64) 40) ∗ m.Heap physAvail slotsAvail) ?_
      exact Entails.trans (sepConj_mono (bupd_uninit_merge rfl (by decide : 280 + 40 = 320)) Entails.rfl) (bupd_sep_pair Entails.rfl (bupd_intro _))
    exact Entails.trans (by dsimp only [dc]; sep_perm)
      (wp_dir_tail_off dc (bInit := 28) (bLatch := 29) (bBody := 30) (bKcall := 31) (bVchk := 32)
        (bVcall := 33) (bExit := 34) (bTail := 35) (bRet := 36) 280#64
        rfl rfl rfl rfl rfl rfl rfl rfl rfl selfPtr pPub b 6 c st.pubDir (|==> ptsToUninit selfPtr 280)
        hle hc h48 hbNe hbBnd hClose hClose)
  -- B18: drop `sessions` (`+240`, non-tail) -> B27
  have hB18 : (|==> ptsToUninit selfPtr 240 ∗ dSs ∗ dPub ∗ m.Heap physAvail slotsAvail) ⊢ dc.wpBlk 18 [.int .w64 selfPtr] := by
    refine Entails.trans (by sep_perm : _ ⊢ dSs ∗ (|==> ptsToUninit selfPtr 240 ∗ dPub ∗ m.Heap physAvail slotsAvail)) ?_
    refine unpack_dir_l (selfPtr + 240#64) pSs 8 st.sessions fun c b _ hle hc h48 hbNe _ hbBnd => ?_
    have h1 : (selfPtr + 240#64) + 8#64 = selfPtr + 248#64 := by bv_omega
    have h2 : (selfPtr + 240#64) + 16#64 = selfPtr + 256#64 := by bv_omega
    dsimp only [dc, DirCtx.wpBlk, DirCtx.arch]; prog_enter; rw [h1, h2]; prog_steps_block; rw [← h1, ← h2]
    refine Entails.trans (by dsimp only [dc]; sep_perm)
      (wp_dir_non_tail_off dc (bInit := 19) (bLatch := 20) (bBody := 21) (bKcall := 22) (bVchk := 23)
        (bVcall := 24) (bExit := 25) (bDealloc := 26) (bNext := 27) 240#64
        rfl rfl rfl rfl rfl rfl rfl rfl selfPtr pSs b 8 c st.sessions (|==> ptsToUninit selfPtr 240 ∗ dPub)
        hle hc h48 hbNe hbBnd ?_)
    refine Entails.trans (by sep_perm : _ ⊢ (|==> ptsToUninit selfPtr 240 ∗ |==> ptsToUninit (selfPtr + 240#64) 40) ∗ (dPub ∗ m.Heap physAvail slotsAvail)) ?_
    exact Entails.trans (sepConj_mono (bupd_uninit_merge rfl (by decide : 240 + 40 = 280)) Entails.rfl) hB27
  -- B9: call `drop_glue<IdentityFiles>` (`+120`), then drop `oneTime` (`+200`) -> B18
  have hB9 : (|==> ptsToUninit selfPtr 120 ∗ dKyb0 ∗ dKyb1 ∗ dOt ∗ dSs ∗ dPub ∗ m.Heap physAvail slotsAvail) ⊢
      dc.wpBlk 9 [.int .w64 selfPtr] := by
    have hbnd120 : (selfPtr + 120#64).toNat + 80 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, show (120#64 : BitVec 64).toNat = 120 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
    dsimp only [dc, DirCtx.wpBlk, DirCtx.arch]; prog_enter; prog_pure_n 2
    refine wpProgOps_call_ext_gpr0 (xs := [selfPtr + 120#64]) (F := |==> ptsToUninit selfPtr 120 ∗ dOt ∗ dSs ∗ dPub)
      rfl hExtIf rfl rfl ?_ ?_
    · dsimp only [dropIfAnyPre]
      refine Entails.trans (by sep_perm : _ ⊢ (dKyb0 ∗ dKyb1) ∗ (m.Heap physAvail slotsAvail ∗ (|==> ptsToUninit selfPtr 120 ∗ dOt ∗ dSs ∗ dPub))) ?_
      have hfold := fold_id_files_exists m.Block (selfPtr + 120#64) pKyb0 23 pKyb1 26 st.kyberOneTime st.kyberLastResort hbnd120
      rw [show (selfPtr + 120#64) + 40#64 = selfPtr + 160#64 by bv_omega] at hfold
      exact Entails.trans (sepConj_mono hfold Entails.rfl) (by sep_perm)
    · dsimp only [dropIfAnyPost]
      refine Entails.trans (by sep_perm : _ ⊢ dOt ∗ ((|==> ptsToUninit selfPtr 120 ∗ ptsToUninit (selfPtr + 120#64) 80) ∗ dSs ∗ dPub ∗ m.Heap physAvail slotsAvail)) ?_
      refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono (bupd_uninit_merge_r rfl (by decide : 120 + 80 = 200)) Entails.rfl)) ?_
      refine unpack_dir_l (selfPtr + 200#64) pOt 17 st.oneTime fun c b _ hle hc h48 hbNe _ hbBnd => ?_
      have h1 : (selfPtr + 200#64) + 8#64 = selfPtr + 208#64 := by bv_omega
      have h2 : (selfPtr + 200#64) + 16#64 = selfPtr + 216#64 := by bv_omega
      rw [h1, h2]; prog_steps_block; rw [← h2, ← h1]
      refine Entails.trans (by dsimp only [dc]; sep_perm)
        (wp_dir_non_tail_off dc (bInit := 10) (bLatch := 11) (bBody := 12) (bKcall := 13) (bVchk := 14)
          (bVcall := 15) (bExit := 16) (bDealloc := 17) (bNext := 18) 200#64
          rfl rfl rfl rfl rfl rfl rfl rfl selfPtr pOt b 17 c st.oneTime (|==> ptsToUninit selfPtr 200 ∗ dSs ∗ dPub)
          hle hc h48 hbNe hbBnd ?_)
      refine Entails.trans (by sep_perm : _ ⊢ (|==> ptsToUninit selfPtr 200 ∗ |==> ptsToUninit (selfPtr + 200#64) 40) ∗ (dSs ∗ dPub ∗ m.Heap physAvail slotsAvail)) ?_
      exact Entails.trans (sepConj_mono (bupd_uninit_merge rfl (by decide : 200 + 40 = 240)) Entails.rfl) hB18
  -- B0: call `drop_glue<IdentityFiles>` (`+0`), then drop `signed` (`+80`) -> B9
  prog_enter; prog_steps_block
  refine wpProgOps_call_ext_gpr0 (xs := [selfPtr]) (F := dSig ∗ dKyb0 ∗ dKyb1 ∗ dOt ∗ dSs ∗ dPub)
    rfl hExtIf rfl rfl ?_ ?_
  · dsimp only [dropIfAnyPre]
    refine Entails.trans (by dsimp only [dSig, dKyb0, dKyb1, dOt, dSs, dPub, pSig, pKyb0, pKyb1, pOt, pSs, pPub]; sep_perm : _ ⊢
      (DirOwn m.Block selfPtr 1#64 0 .full st.identityOwn ∗
        DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full st.identityPeers) ∗
      (m.Heap physAvail slotsAvail ∗ (dSig ∗ dKyb0 ∗ dKyb1 ∗ dOt ∗ dSs ∗ dPub))) ?_
    exact Entails.trans (sepConj_mono (fold_id_files_exists m.Block selfPtr 1#64 0
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 st.identityOwn st.identityPeers (by omega)) Entails.rfl) (by sep_perm)
  · dsimp only [dropIfAnyPost]
    refine Entails.trans (by sep_perm : _ ⊢ dSig ∗ (ptsToUninit selfPtr 80 ∗ dKyb0 ∗ dKyb1 ∗ dOt ∗ dSs ∗ dPub ∗ m.Heap physAvail slotsAvail)) ?_
    refine unpack_dir_l (selfPtr + 80#64) pSig 15 st.signed fun c b _ hle hc h48 hbNe _ hbBnd => ?_
    have h1 : (selfPtr + 80#64) + 8#64 = selfPtr + 88#64 := by bv_omega
    have h2 : (selfPtr + 80#64) + 16#64 = (selfPtr + 88#64) + 8#64 := by bv_omega
    rw [h1, h2]; prog_steps_block; rw [← h2, ← h1]
    refine Entails.trans (by dsimp only [dc]; sep_perm)
      (wp_dir_non_tail_off dc (bInit := 1) (bLatch := 2) (bBody := 3) (bKcall := 4) (bVchk := 5)
        (bVcall := 6) (bExit := 7) (bDealloc := 8) (bNext := 9) 80#64
        rfl rfl rfl rfl rfl rfl rfl rfl selfPtr pSig b 15 c st.signed
        (ptsToUninit selfPtr 80 ∗ dKyb0 ∗ dKyb1 ∗ dOt ∗ dSs ∗ dPub)
        hle hc h48 hbNe hbBnd ?_)
    refine Entails.trans (by sep_perm : _ ⊢ (|==> ptsToUninit (selfPtr + 80#64) 40 ∗ ptsToUninit selfPtr 80) ∗
      (dKyb0 ∗ dKyb1 ∗ dOt ∗ dSs ∗ dPub ∗ m.Heap physAvail slotsAvail)) ?_
    refine Entails.trans (sepConj_mono (Entails.trans (by sep_perm : _ ⊢ ptsToUninit selfPtr 80 ∗ |==> ptsToUninit (selfPtr + 80#64) 40)
      (Entails.trans (sepConj_mono (bupd_intro _) Entails.rfl) (bupd_uninit_merge rfl (by decide : 80 + 40 = 120)))) Entails.rfl) ?_
    exact hB9

end LibsignalBinary.Proofs.Cli.StoresDrop
