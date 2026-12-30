/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Runtime.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDir1 -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5DirPutString1Decomp
import LibsignalBinary.Proofs.Runtime.AllocShims

/-!
# `libsignal_cli::stores::Dir::put::<String>` & `Dir::get` Scan Helpers (`Cli.StoresDir2`)

Proves `0-sorry` `AbiCallOk` contract `dir_put_string_ok` (`73i`, ProofLib V5) and shared
`Dir::get` scan-loop helpers (`CsAboveX24`, `get_elem_mismatch`, `get_scan_miss`) for
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.StoresDir2

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp SepPersistent
  Entails Reaches ReachesAt regsOwn emp ptsTo ptsToU64 ptsToUninit ptsTo_nil ptsToUninit_add
  emp_sepConj sepConj_mono_right sepExists_mono pure_sepConj_elim_left pure_sepConj_intro_left)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost
  reallocPhysCost reallocSlotsCost freePhysRefund)
open VerifiedLibraries.RustStd (rustDeallocSym)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (unifiedRdlDeallocNoRefundSpec)
open LibsignalBinary.Proofs.Runtime.Defs (bcmpSpec)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_alloc_in_runtime_ctx rust_realloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own ProtoSessionData)
open LibsignalBinary.Proofs.Cli.AutoCliEngine (CliAllocIface)
open LibsignalBinary.Proofs.Cli.ParseDefs (growOneDirEntrySym)
open LibsignalBinary.Proofs.Cli.ParseAlloc (rawVecGrowOneCap
  unifiedRawVecGrowOneFreshSpec unifiedRawVecGrowOneGrowSpec
  ptsToU64_pair_eq reaches_pure_4th)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (DirEntrySliceOwn DirOwn
  pure_eq_true reaches_bind_framed ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.StoresDefs (dirLookup dirUpsert dirPutStringSpec)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresPlacement CliStoresDirPutCtx
  CliStoresLoadedCtx CliStoresExtDeps)
open LibsignalBinary.Proofs.Cli.StoresDir1 (dirUpsert_eq_append_of_lookup_none
  dirUpsert_length_of_lookup_some VecU8Tail rustVecU8Own_open_slice rustVecU8Own_close_slice
  ptsToUninit_48_split fold_dirOwn_nonempty dirEntrySliceOwn_cons dirEntrySliceOwn_append
  dirEntryHdrBytes dirEntryHdrBytes_len dirEntrySliceOwn_to_hdrs dirEntrySliceOwn_of_hdrs
  next_entry_bnd max_malloc_req_lt_pow63
  stores_grow_one_dir_entry_fresh_sym_ok stores_grow_one_dir_entry_grow_sym_ok
  ofNat64_inj sub48_ofNat64 add1_ofNat64)
open LibsignalBinary.Generated.Cli (
  rINvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_3Dir3putNtNtCshlmZ2E5RoO1_5alloc6string6StringEB7Atom
  rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom)

@[local simp] theorem readSlice_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
  unfold AtomSep.Pure.readSlice Arm64.leBytes64; rfl

@[local simp] theorem leBytes128_word128_pair (a b : BitVec 64) :
    Arm64.leBytes128 (Arm64.word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0) = leBytes64 a ++ leBytes64 b :=
  AtomSep.Pure.leBytes128_word128OfBytesLE (xs := leBytes64 a ++ leBytes64 b) (off := 0) (by simp)

theorem leBytes128_append64 (hi lo : BitVec 64) :
    Arm64.leBytes128 (hi ++ lo) = leBytes64 lo ++ leBytes64 hi := by
  unfold Arm64.leBytes128
  have hlo : (hi ++ lo).extractLsb' 0 64 = lo := by
    ext i hi64; rw [BitVec.getElem_extractLsb', Nat.zero_add]
    simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append, hi64, ↓reduceIte]
  have hhi : (hi ++ lo).extractLsb' 64 64 = hi := by
    ext i hi64; rw [BitVec.getElem_extractLsb']
    simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append,
      show ¬ (64 + i < 64) by omega, ↓reduceIte, show 64 + i - 64 = i by omega]
  rw [hlo, hhi]

theorem mul48_shift_simple {n : Nat} (_hbnd : 48 * n < 2 ^ 64) :
    (BitVec.ofNat 64 n + BitVec.ofNat 64 n <<< 1) <<< 4 = BitVec.ofNat 64 (48 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega

theorem reaches_mat_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    (addr : BitVec 64) (len : Nat) {post : BitVec 64 → SepProp} (hperm : P ⊢ ptsToUninit addr len ∗ R)
    (hk : ∀ pad : List (BitVec 8), pad.length = len → Reaches onExit pc (ptsTo addr .full pad ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm (Reaches.materialize_uninit addr len hk)

abbrev dirPutStringAtom :=
  rINvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_3Dir3putNtNtCshlmZ2E5RoO1_5alloc6string6StringEB7Atom
abbrev dirGetAtom := rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom

theorem reaches_finish_tail_dealloc_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P R : SepProp} [SepPersistent ctx] (A : CliAllocIface onExit pl ctx)
    (rb0 rb1 : MachineRegs) (ptr : BitVec 64) (req pa sa stackCap : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hcap : A.freeStackNeed ≤ stackCap)
    (hx30 : rb1.x30 = rb0.x30) (hcs01 : CalleeSavedPreserved rb0 rb1) (hpre : ptr ≠ 0#64 ∧ rb1.x0 = ptr)
    (hframe : P ⊢ ctx ∗ regsOwn rb1 ∗ StackBelow rb0.sp stackCap ∗
      ((ptsToUninit ptr req ∗ A.Block ptr req ∗ A.Heap pa sa) ∗ R)) :
    Reaches onExit (pl.symAddr rustDeallocSym) P
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp stackCap ∗ (R ∗ A.Heap pa sa)) := by
  have hsp1 : rb1.sp = rb0.sp := hcs01.sp_eq
  have hcall := ((A.dealloc_ok ptr req pa sa).frame R) rb1 stackCap (hsp1 ▸ hsp0) hcap
  dsimp only [AtomSep.AbiSpec.frame, unifiedRdlDeallocNoRefundSpec] at hcall
  rw [hsp1, hx30, pure_eq_true ⟨hpre.2, hpre.1⟩] at hcall
  refine Reaches.mono_pre (Entails.trans hframe (by sep_frame)) (Reaches.mono_post ?_ hcall)
  intro pc'; refine sepConj_mono_right _ (sepExists_mono fun rb2 => ?_)
  exact pure_sepConj_elim_left fun hcs12 =>
    pure_sepConj_intro_left (CalleeSavedPreserved.trans hcs01 hcs12) (by sep_perm)

@[expose] def unifiedDirPutStringSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : CliAllocIface onExit pl ctx)
    (dirPtr pathPtr keyStringPtr valVecPtr : BitVec 64) (pathLen : Nat)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes valBytes : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 240 + Nat.max 64 (Nat.max A.allocStackNeed (Nat.max A.reallocStackNeed A.freeStackNeed))
  pre := fun rb =>
    let growReq := 48 * rawVecGrowOneCap changed.length
    ⌜rb.x0 = dirPtr ∧ rb.x1 = keyStringPtr ∧ rb.x2 = valVecPtr ∧
      growReq ≤ A.maxReq ∧
      Nat.max (A.allocPhys 192) (A.reallocPhys growReq) ≤ physAvail ∧
      Nat.max (A.allocSlots 192) (A.reallocSlots growReq) ≤ slotsAvail⌝ ∗
    DirOwn A.Block dirPtr pathPtr pathLen .full changed ∗
    RustVecU8Own A.Block keyStringPtr .full nameBytes ∗
    RustVecU8Own A.Block valVecPtr .full valBytes ∗
    A.Heap physAvail slotsAvail
  post := fun _ _ =>
    let growReq := 48 * rawVecGrowOneCap changed.length
    DirOwn A.Block dirPtr pathPtr pathLen .full (dirUpsert changed nameBytes valBytes) ∗
    ptsToUninit keyStringPtr 24 ∗ ptsToUninit valVecPtr 24 ∗
    A.Heap (physAvail - Nat.max (A.allocPhys 192) (A.reallocPhys growReq))
      (slotsAvail - Nat.max (A.allocSlots 192) (A.reallocSlots growReq))

/-! ## 1. `Dir::put::<String>` (ProofLib V5, `73i`) -/

section PutStrV5

open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V5 ProofLib.Core.V5
open GeneratedLean.VDec.CliV5DirPutString1Decomp (cliDirPutString1_l2 cliDirPutString1_cc
  cliDirPutString1_ccTable cliDirPutString1_hints cliDirPutString1_lowerSoundWith)

private abbrev putStrSym : SymId := 3

private def putStrProg : MidProg :=
  MidProg.empty.add putStrSym
    { fn := cliDirPutString1_l2
      cc := 0
      abPred := FrameChunksAbLayout cliDirPutString1_hints.frameSize cliDirPutString1_hints.chunks }

private def putStrMaxCalleeStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (A : CliAllocIface onExit pl ctx) : Nat :=
  112 + Nat.max 64 (Nat.max A.allocStackNeed (Nat.max A.reallocStackNeed A.freeStackNeed))

private def putStrStackOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (A : CliAllocIface onExit pl ctx) : SymId → Nat
  | 0 => 64
  | 1 => A.freeStackNeed
  | 2 => 112 + Nat.max A.allocStackNeed A.reallocStackNeed
  | _ => cliDirPutString1_hints.frameSize + putStrMaxCalleeStack A

private def bcmpV4Spec (p1 p2 : BitVec 64) (bs1 bs2 : List (BitVec 8)) : V4CallSpec SepProp :=
  Bridges.mkV4GprSpec 1 3 1
    (fun xs => match xs with
      | [x0, x1, x2] =>
        ⌜x0 = p1 ∧ x1 = p2 ∧ x2.toNat = bs1.length ∧ bs1.length = bs2.length ∧
          p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64⌝ ∗
        ptsTo p1 .full bs1 ∗ ptsTo p2 .full bs2
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] => ⌜BitVec.truncate 32 r0 = 0#32 ↔ bs1 = bs2⌝ ∗ ptsTo p1 .full bs1 ∗ ptsTo p2 .full bs2
      | _ => ⌜False⌝)

private def deallocV4Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (A : CliAllocIface onExit pl ctx) (ptr : BitVec 64) (req pa sa : Nat) : V4CallSpec SepProp :=
  Bridges.mkV4GprSpec 2 3 0
    (fun xs => match xs with
      | [x0, _, _] => ⌜x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ A.Block ptr req ∗ A.Heap pa sa
      | _ => ⌜False⌝)
    (fun _ _ => A.Heap pa sa)

private def growFreshV4Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (A : CliAllocIface onExit pl ctx) (selfPtr oldPtr : BitVec 64) (pa sa : Nat) : V4CallSpec SepProp :=
  Bridges.mkV4GprSpec 3 1 0
    (fun xs => match xs with
      | [x0] =>
        let newReq := 48 * 4
        ⌜x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
          newReq ≤ A.maxReq ∧ A.allocPhys newReq ≤ pa ∧ A.allocSlots newReq ≤ sa⌝ ∗
        ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ A.Heap pa sa
      | _ => ⌜False⌝)
    (fun _ _ =>
      let newReq := 48 * 4
      ∃ₛ newPtr : BitVec 64,
        ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
        ptsToU64 selfPtr .full 4#64 ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
        ptsToUninit newPtr newReq ∗ A.Block newPtr newReq ∗
        A.Heap (pa - A.allocPhys newReq) (sa - A.allocSlots newReq))

private def growGrowV4Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (A : CliAllocIface onExit pl ctx) (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (pa sa : Nat) : V4CallSpec SepProp :=
  Bridges.mkV4GprSpec 3 1 0
    (fun xs => match xs with
      | [x0] =>
        let oldReq := 48 * oldCap
        let newCap := rawVecGrowOneCap oldCap
        let newReq := 48 * newCap
        ⌜x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ 1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧
          bs.length ≤ oldReq ∧ newReq ≤ A.maxReq ∧ A.reallocPhys newReq ≤ pa ∧ A.reallocSlots newReq ≤ sa⌝ ∗
        ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
        ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
        A.Block oldPtr oldReq ∗ A.Heap pa sa
      | _ => ⌜False⌝)
    (fun _ _ =>
      let oldReq := 48 * oldCap
      let newCap := rawVecGrowOneCap oldCap
      let newReq := 48 * newCap
      ∃ₛ newPtr : BitVec 64,
        ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
        ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
        ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
        A.Block newPtr newReq ∗ A.Heap (pa - A.reallocPhys newReq + A.freeRefund oldReq) (sa - A.reallocSlots newReq))

private def putStrExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (A : CliAllocIface onExit pl ctx) : Arm64EnvCtx where
  symAddr
    | 0 => pl.symAddr "bcmp"
    | 1 => pl.symAddr rustDeallocSym
    | 2 => pl.symAddr growOneDirEntrySym
    | _ => pl.atomAddr dirPutStringAtom.id
  callConvs := cliDirPutString1_ccTable
  callsInd := fun _ _ _ => False
  calls := fun sym cc spec =>
    (sym = 0 ∧ cc = 1 ∧ ∃ p1 p2 bs1 bs2, spec = bcmpV4Spec p1 p2 bs1 bs2) ∨
    (sym = 1 ∧ cc = 2 ∧ ∃ ptr req pa sa, spec = deallocV4Spec A ptr req pa sa) ∨
    (sym = 2 ∧ cc = 3 ∧ ∃ selfPtr oldPtr pa sa, spec = growFreshV4Spec A selfPtr oldPtr pa sa) ∨
    (sym = 2 ∧ cc = 3 ∧ ∃ selfPtr oldPtr oldCap bs pa sa, spec = growGrowV4Spec A selfPtr oldPtr oldCap bs pa sa)

private theorem putStrExtSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (A : CliAllocIface onExit pl ctx)
    (hbcmp : ∀ p1 p2 dq1 dq2 bs1 bs2, AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpSpec p1 p2 dq1 dq2 bs1 bs2))
    (hgrowFresh : ∀ selfPtr oldPtr pa sa,
      AbiCallOk onExit (pl.symAddr growOneDirEntrySym) ctx (unifiedRawVecGrowOneFreshSpec A selfPtr oldPtr 48 pa sa))
    (hgrowGrow : ∀ selfPtr oldPtr oldCap bs pa sa,
      AbiCallOk onExit (pl.symAddr growOneDirEntrySym) ctx (unifiedRawVecGrowOneGrowSpec A selfPtr oldPtr 48 oldCap bs pa sa)) :
    Arm64ExtSound onExit ctx (putStrExt A) (putStrStackOf A) .sysv := by
  intro sym ccId cc sig spec hcall hcc hsig
  rcases hcall with ⟨rfl, rfl, p1, p2, bs1, bs2, rfl⟩ | ⟨rfl, rfl, ptr, req, pa, sa, rfl⟩ |
    ⟨rfl, rfl, selfPtr, oldPtr, pa, sa, rfl⟩ | ⟨rfl, rfl, selfPtr, oldPtr, oldCap, bs, pa, sa, rfl⟩
  · have hcc_eq : cc = aapcs64CallConv 3 1 0 0 false := by
      have : cliDirPutString1_ccTable.lookup 1 = some (aapcs64CallConv 3 1 0 0 false) := by decide
      exact Option.some.inj (hcc.symm.trans this)
    subst hcc_eq
    have hsig_eq : sig = AtomSep.ABI.V2.CallSig.c 3 1 (putStrStackOf A 0) .sysv := by
      have h1 : callConvToCallSig? (aapcs64CallConv 3 1 0 0 false) (putStrStackOf A 0) .sysv =
          some (AtomSep.ABI.V2.CallSig.c 3 1 (putStrStackOf A 0) .sysv) := rfl
      exact Option.some.inj (hsig.symm.trans h1)
    subst hsig_eq
    exact fnSpecAt_of_abiCallOk_gpr (by simp [bcmpSpec, putStrStackOf])
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hbcmp p1 p2 .full .full bs1 bs2)
  · have hcc_eq : cc = aapcs64CallConv 3 0 0 0 false := by
      have : cliDirPutString1_ccTable.lookup 2 = some (aapcs64CallConv 3 0 0 0 false) := by decide
      exact Option.some.inj (hcc.symm.trans this)
    subst hcc_eq
    have hsig_eq : sig = AtomSep.ABI.V2.CallSig.c 3 0 (putStrStackOf A 1) .sysv := by
      have h1 : callConvToCallSig? (aapcs64CallConv 3 0 0 0 false) (putStrStackOf A 1) .sysv =
          some (AtomSep.ABI.V2.CallSig.c 3 0 (putStrStackOf A 1) .sysv) := rfl
      exact Option.some.inj (hsig.symm.trans h1)
    subst hsig_eq
    exact fnSpecAt_of_abiCallOk_gpr (by simp [unifiedRdlDeallocNoRefundSpec, putStrStackOf])
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (A.dealloc_ok ptr req pa sa)
  · have hcc_eq : cc = aapcs64CallConv 1 0 0 0 false := by
      have : cliDirPutString1_ccTable.lookup 3 = some (aapcs64CallConv 1 0 0 0 false) := by decide
      exact Option.some.inj (hcc.symm.trans this)
    subst hcc_eq
    have hsig_eq : sig = AtomSep.ABI.V2.CallSig.c 1 0 (putStrStackOf A 2) .sysv := by
      have h1 : callConvToCallSig? (aapcs64CallConv 1 0 0 0 false) (putStrStackOf A 2) .sysv =
          some (AtomSep.ABI.V2.CallSig.c 1 0 (putStrStackOf A 2) .sysv) := rfl
      exact Option.some.inj (hsig.symm.trans h1)
    subst hsig_eq
    exact fnSpecAt_of_abiCallOk_gpr (by simp [unifiedRawVecGrowOneFreshSpec, putStrStackOf])
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hgrowFresh selfPtr oldPtr pa sa)
  · have hcc_eq : cc = aapcs64CallConv 1 0 0 0 false := by
      have : cliDirPutString1_ccTable.lookup 3 = some (aapcs64CallConv 1 0 0 0 false) := by decide
      exact Option.some.inj (hcc.symm.trans this)
    subst hcc_eq
    have hsig_eq : sig = AtomSep.ABI.V2.CallSig.c 1 0 (putStrStackOf A 2) .sysv := by
      have h1 : callConvToCallSig? (aapcs64CallConv 1 0 0 0 false) (putStrStackOf A 2) .sysv =
          some (AtomSep.ABI.V2.CallSig.c 1 0 (putStrStackOf A 2) .sysv) := rfl
      exact Option.some.inj (hsig.symm.trans h1)
    subst hsig_eq
    exact fnSpecAt_of_abiCallOk_gpr (by simp [unifiedRawVecGrowOneGrowSpec, putStrStackOf])
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hgrowGrow selfPtr oldPtr oldCap bs pa sa)

private theorem putStrLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (A : CliAllocIface onExit pl ctx)
    (hpl : CliStoresPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded dirPutStringAtom pl)
    (hbcmp : ∀ p1 p2 dq1 dq2 bs1 bs2, AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpSpec p1 p2 dq1 dq2 bs1 bs2))
    (hgrowFresh : ∀ selfPtr oldPtr pa sa,
      AbiCallOk onExit (pl.symAddr growOneDirEntrySym) ctx (unifiedRawVecGrowOneFreshSpec A selfPtr oldPtr 48 pa sa))
    (hgrowGrow : ∀ selfPtr oldPtr oldCap bs pa sa,
      AbiCallOk onExit (pl.symAddr growOneDirEntrySym) ctx (unifiedRawVecGrowOneGrowSpec A selfPtr oldPtr 48 oldCap bs pa sa)) :
    Arm64ProgLinked onExit ctx putStrProg (putStrExt A) (putStrStackOf A) .sysv := by
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded dirPutStringAtom pl :=
    Entails.trans (AtomSep.sepConj_elim_right ctx emp |>.trans Entails.rfl |> fun h => by rwa [AtomSep.sepConj_emp] at h)
      (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers dirPutStringAtom.id))
  refine arm64ProgLinked_add (cc := cliDirPutString1_cc)
    (arm64ProgLinked_empty (putStrExtSound A hbcmp hgrowFresh hgrowGrow))
    (by dsimp only [putStrExt]; decide) ?_
  intro envCtx hSym hInd hConvs hCalls
  refine cliDirPutString1_lowerSoundWith onExit pl ctx envCtx (putStrMaxCalleeStack A)
    (fun d => putStrStackOf A d.sym) hcode hven ?_ ?_
  · intro d hd
    simp only [cliDirPutString1_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · change 64 ≤ 112 + max 64 (max A.allocStackNeed (max A.reallocStackNeed A.freeStackNeed)); omega
    · change A.freeStackNeed ≤ 112 + max 64 (max A.allocStackNeed (max A.reallocStackNeed A.freeStackNeed)); omega
    · change 112 + max A.allocStackNeed A.reallocStackNeed ≤
        112 + max 64 (max A.allocStackNeed (max A.reallocStackNeed A.freeStackNeed)); omega
  · intro desc calleeCc sig spec hmem hcc hsig hcall
    simp only [cliDirPutString1_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · refine ⟨rfl, ?_⟩
      simpa [hSym, putStrExt, LinkPlacement.resolveTarget] using hCalls 0 1 calleeCc sig spec hcc hsig hcall
    · refine ⟨rfl, ?_⟩
      simpa [hSym, putStrExt, LinkPlacement.resolveTarget, rustDeallocSym] using hCalls 1 2 calleeCc sig spec hcc hsig hcall
    · refine ⟨rfl, ?_⟩
      simpa [hSym, putStrExt, LinkPlacement.resolveTarget, growOneDirEntrySym] using hCalls 2 3 calleeCc sig spec hcc hsig hcall

private theorem ptsToU128_pair64 (addr : BitVec 64) (dq : Dfrac) (lo hi : BitVec 64) :
    (ptsToU64 addr dq lo ∗ ptsToU64 (addr + 8#64) dq hi) = AtomSep.ptsToU128 addr dq (hi ++ lo) := by
  have hlo : (hi ++ lo).extractLsb' 0 64 = lo := by
    ext i hi64; rw [BitVec.getElem_extractLsb', Nat.zero_add]
    simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append, hi64, ↓reduceIte]
  have hhi : (hi ++ lo).extractLsb' 64 64 = hi := by
    ext i hi64; rw [BitVec.getElem_extractLsb']
    simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append,
      show ¬ (64 + i < 64) by omega, ↓reduceIte, show 64 + i - 64 = i by omega]
  rw [AtomSep.ptsToU128_split64, hlo, hhi]

private theorem open_vec_entails {block : BitVec 64 → Nat → SepProp} {ptr : BitVec 64}
    {dq : Dfrac} {bs : List (BitVec 8)} {P R Q : SepProp}
    (hperm : P ⊢ RustVecU8Own block ptr dq bs ∗ R)
    (hk : ∀ cap buf,
      ptr.toNat + 24 ≤ 2 ^ 64 → bs.length ≤ cap → cap < 2 ^ 63 → buf ≠ 0#64 →
      buf.toNat + cap ≤ 2 ^ 64 → buf.toNat + bs.length ≤ 2 ^ 64 →
      (ptsToU64 ptr dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) dq buf ∗
       ptsToU64 (ptr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
       ptsTo buf dq bs ∗ VecU8Tail block cap buf dq bs ∗ R) ⊢ Q) :
    P ⊢ Q := by
  refine Entails.trans hperm (Entails.trans (AtomSep.sepConj_mono_left R (rustVecU8Own_open_slice block ptr dq bs)) ?_)
  ipm enter as [⟨cap, buf, hP, hc, hb, hl, hn, ht⟩, hR]
  ipm exit
  simp only [AtomSep.pers_emp, emp_sepConj, AtomSep.sepConj_assoc]
  exact pure_sepConj_elim_left fun ⟨h24, hle, h63, hne, hcb, hsb⟩ => hk cap buf h24 hle h63 hne hcb hsb

private theorem open_dir_entails {block : BitVec 64 → Nat → SepProp} {dirPtr pathPtr : BitVec 64}
    {pathLen : Nat} {changed : List (List (BitVec 8) × List (BitVec 8))} {P R Q : SepProp}
    (hperm : P ⊢ DirOwn block dirPtr pathPtr pathLen .full changed ∗ R)
    (hk : ∀ cap bufPtr,
      dirPtr.toNat + 40 ≤ 2 ^ 64 → changed.length ≤ cap → cap < 2 ^ 63 → 48 * cap < 2 ^ 63 →
      bufPtr ≠ 0#64 → bufPtr.toNat % 8 = 0 → bufPtr.toNat + 48 * cap ≤ 2 ^ 64 →
      (ptsToU64 dirPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (dirPtr + 8#64) .full bufPtr ∗
       ptsToU64 (dirPtr + 16#64) .full (BitVec.ofNat 64 changed.length) ∗
       ptsToU64 (dirPtr + 24#64) .full pathPtr ∗ ptsToU64 (dirPtr + 32#64) .full (BitVec.ofNat 64 pathLen) ∗
       (if cap = 0 then emp else DirEntrySliceOwn block bufPtr .full changed ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * changed.length)) (48 * (cap - changed.length)) ∗
         block bufPtr (48 * cap)) ∗ R) ⊢ Q) :
    P ⊢ Q := by
  refine Entails.trans hperm ?_
  rw [show DirOwn block dirPtr pathPtr pathLen .full changed = _ from by unfold DirOwn; rfl]
  simp only [↓reduceIte]
  ipm enter as [⟨cap, bufPtr, hP, hc, hb, hl, hp, hpl, hrest⟩, hR]
  ipm exit
  simp only [AtomSep.pers_emp, emp_sepConj, AtomSep.sepConj_assoc]
  exact pure_sepConj_elim_left fun ⟨h40, hle, h63, h48, hne, hal, hbnd⟩ => hk cap bufPtr h40 hle h63 h48 hne hal hbnd

private theorem vecHdr24_bupd_uninit (p : BitVec 64) (w0 w1 w2 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ⊢
      |==> ptsToUninit p 24 := by
  refine Entails.trans
    (Entails.trans (AtomSep.sepConj_mono (AtomSep.ptsToU64_to_uninit p w0)
      (Entails.trans (AtomSep.sepConj_mono (AtomSep.ptsToU64_to_uninit (p + 8#64) w1)
        (AtomSep.ptsToU64_to_uninit (p + 16#64) w2)) (AtomSep.bupd_sepConj _ _)))
      (AtomSep.bupd_sepConj _ _))
    (AtomSep.bupd_mono ?_)
  rw [show (24 : Nat) = 8 + 16 by omega, ptsToUninit_add (addr := p) (m := 8) (by decide),
      show p + BitVec.ofNat 64 8 = p + 8#64 from rfl,
      show (16 : Nat) = 8 + 8 by omega, ptsToUninit_add (addr := p + 8#64) (m := 8) (by decide),
      show (p + 8#64) + BitVec.ofNat 64 8 = p + 16#64 by bv_omega]
  exact Entails.rfl

private theorem vecTail_bupd_uninit {block : BitVec 64 → Nat → SepProp} {cap : Nat} {buf : BitVec 64}
    {bs : List (BitVec 8)} (hcap0 : cap ≠ 0) (hle : bs.length ≤ cap) (hbnd : buf.toNat + cap ≤ 2 ^ 64) :
    (ptsTo buf .full bs ∗ VecU8Tail block cap buf .full bs) ⊢ |==> (ptsToUninit buf cap ∗ block buf cap) := by
  simp only [VecU8Tail, hcap0, ↓reduceIte]
  refine Entails.trans
    (Entails.trans (AtomSep.sepConj_mono (AtomSep.ptsTo_uninit_of_full buf bs)
      (Entails.trans (by sep_perm) (AtomSep.bupd_intro _))) (AtomSep.bupd_sepConj _ _))
    (AtomSep.bupd_mono ?_)
  have hsum : bs.length + (cap - bs.length) = cap := by omega
  have hadd := ptsToUninit_add (addr := buf) (m := bs.length) (n := cap - bs.length) (by omega)
  rw [hsum] at hadd; rw [hadd]; sep_perm

private theorem bupd_forget_vecHdr24 {P R Q : SepProp} (p w0 w1 w2 : BitVec 64)
    (hperm : P ⊢ (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ∗ R)
    (hk : (|==> (ptsToUninit p 24 ∗ R)) ⊢ Q) : P ⊢ Q :=
  Entails.trans hperm
    (Entails.trans (AtomSep.sepConj_mono (vecHdr24_bupd_uninit p w0 w1 w2) (AtomSep.bupd_intro R))
      (Entails.trans (AtomSep.bupd_sepConj _ _) hk))

private theorem bupd_forget_vecTail {block : BitVec 64 → Nat → SepProp} {cap : Nat} {buf : BitVec 64}
    {bs : List (BitVec 8)} {P R Q : SepProp}
    (hcap0 : cap ≠ 0) (hle : bs.length ≤ cap) (hbnd : buf.toNat + cap ≤ 2 ^ 64)
    (hperm : P ⊢ (ptsTo buf .full bs ∗ VecU8Tail block cap buf .full bs) ∗ R)
    (hk : (|==> (ptsToUninit buf cap ∗ block buf cap ∗ R)) ⊢ Q) : P ⊢ Q :=
  Entails.trans hperm
    (Entails.trans (AtomSep.sepConj_mono (vecTail_bupd_uninit hcap0 hle hbnd) (AtomSep.bupd_intro R))
      (Entails.trans (AtomSep.bupd_sepConj _ _) (Entails.trans (AtomSep.bupd_mono (by sep_perm)) hk)))

private abbrev putStrWpBlk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (A : CliAllocIface onExit pl ctx) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (b : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (progArch arm64V4Arch .erased putStrProg (putStrExt A) { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased (putStrExt A) { tlsBase := 0#64 } cliDirPutString1_l2 ab post post (fun o _ => onExit o) b args

private theorem putStr_b5_hit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (A : CliAllocIface onExit pl ctx) (ab : AllocaId → BitVec 64)
    (keyBuf valVecPtr elemPtr : BitVec 64) (keyCap pa sa : Nat) (v nameBytes valBytes : List (BitVec 8))
    (hkLe : nameBytes.length ≤ keyCap) (hk63 : keyCap < 2 ^ 63)
    (hkNe0 : keyBuf ≠ 0#64) (hkCapBnd : keyBuf.toNat + keyCap ≤ 2 ^ 64)
    (F : SepProp) (post : List Val → SepProp)
    (hFinish : (|==> (F ∗ RustVecU8Own A.Block (elemPtr + 24#64) .full valBytes ∗ ptsToUninit valVecPtr 24 ∗ A.Heap pa sa)) ⊢ post []) :
    (F ∗ RustVecU8Own A.Block (elemPtr + 24#64) .full v ∗ ptsTo keyBuf .full nameBytes ∗
      VecU8Tail A.Block keyCap keyBuf .full nameBytes ∗ RustVecU8Own A.Block valVecPtr .full valBytes ∗ A.Heap pa sa) ⊢
    putStrWpBlk A ab post 5
      [.int .w64 keyBuf, .int .w64 (BitVec.ofNat 64 keyCap), .int .w64 valVecPtr, .int .w64 (elemPtr + 32#64)] := by
  refine open_vec_entails (ptr := elemPtr + 24#64) (by sep_frame; exact Entails.rfl) fun vCap vBuf hv24 hvLe hv63 hvNe0 hvCapBnd _ => ?_
  refine open_vec_entails (ptr := valVecPtr) (by sep_frame; exact Entails.rfl) fun valCap valBuf _ hvalLe hval63 hvalNe0 hvalCapBnd _ => ?_
  have hB7 :
      (F ∗ ptsToU64 (elemPtr + 24#64) .full (BitVec.ofNat 64 vCap) ∗
        ptsToU64 ((elemPtr + 24#64) + 8#64) .full vBuf ∗
        ptsToU64 ((elemPtr + 24#64) + 16#64) .full (BitVec.ofNat 64 v.length) ∗
        ptsTo keyBuf .full nameBytes ∗ VecU8Tail A.Block keyCap keyBuf .full nameBytes ∗
        ptsToU64 valVecPtr .full (BitVec.ofNat 64 valCap) ∗
        ptsToU64 (valVecPtr + 8#64) .full valBuf ∗
        ptsToU64 (valVecPtr + 16#64) .full (BitVec.ofNat 64 valBytes.length) ∗
        ptsTo valBuf .full valBytes ∗ VecU8Tail A.Block valCap valBuf .full valBytes ∗ A.Heap pa sa) ⊢
      putStrWpBlk A ab post 7
        [.int .w64 keyBuf, .int .w64 (BitVec.ofNat 64 keyCap), .int .w64 valVecPtr, .int .w64 (elemPtr + 24#64)] := by
    prog_enter
    sep_rw [Entails.of_eq (ptsToU128_pair64 valVecPtr .full (BitVec.ofNat 64 valCap) valBuf)]
    sep_rw [Entails.of_eq (ptsToU128_pair64 (elemPtr + 24#64) .full (BitVec.ofNat 64 vCap) vBuf)]
    prog_steps_block
    sep_rw [Entails.of_eq (ptsToU128_pair64 valVecPtr .full (BitVec.ofNat 64 valCap) valBuf).symm]
    sep_rw [Entails.of_eq (ptsToU128_pair64 (elemPtr + 24#64) .full (BitVec.ofNat 64 valCap) valBuf).symm]
    sep_rw [rustVecU8Own_close_slice A.Block hv24 hvalLe hval63 hvalNe0 hvalCapBnd]
    by_cases hkCap0 : keyCap = 0
    · subst hkCap0
      have hn0 : nameBytes = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hn0; simp only [VecU8Tail, ↓reduceIte, ptsTo_nil, beq_self_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block
      refine bupd_forget_vecHdr24 valVecPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
      exact Entails.trans (AtomSep.bupd_mono (by sep_perm)) hFinish
    · have hk_ne0 : (BitVec.ofNat 64 keyCap == 0#64) = false := by
        rw [Bool.eq_false_iff]; intro hz; exact hkCap0 ((ofNat64_eq_zero_iff (by omega)).mp hz)
      simp only [hk_ne0, Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block
      refine wpProgTerm_tailCall_ext_gpr0_bupd (P := putStrProg) (ext := putStrExt A)
        (nArgs := 3) (xs := [keyBuf, BitVec.ofNat 64 keyCap, 1#64])
        (F := F ∗ RustVecU8Own A.Block (elemPtr + 24#64) .full valBytes ∗ ptsToUninit valVecPtr 24)
        rfl (Or.inr <| Or.inl ⟨rfl, rfl, keyBuf, keyCap, pa, sa, rfl⟩) rfl rfl ?_ ?_
      · dsimp only
        refine bupd_forget_vecTail hkCap0 hkLe hkCapBnd (by sep_frame; exact Entails.rfl) ?_
        refine Entails.trans (AtomSep.bupd_mono (bupd_forget_vecHdr24 valVecPtr _ _ _ (by sep_frame; exact Entails.rfl) Entails.rfl)) ?_
        rw [AtomSep.bupd_trans]
        refine AtomSep.bupd_mono ?_
        rw [AtomSep.sepConj_assoc]
        exact pure_sepConj_intro_left ⟨rfl, hkNe0⟩ (by sep_perm)
      · exact Entails.trans (AtomSep.bupd_intro _) (Entails.trans (AtomSep.bupd_mono (by sep_perm)) hFinish)
  prog_enter
  prog_steps_block
  by_cases hvCap0 : vCap = 0
  · subst hvCap0
    have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hv0
    rw [show VecU8Tail A.Block 0 vBuf .full [] = emp from rfl, ptsTo_nil]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact Entails.trans (by sep_perm) hB7
  · have hv_ne0 : (BitVec.ofNat 64 vCap == 0#64) = false := by
      rw [Bool.eq_false_iff]; intro hz; exact hvCap0 ((ofNat64_eq_zero_iff (by omega)).mp hz)
    simp only [hv_ne0, Bool.false_eq_true, ↓reduceIte]
    prog_enter
    have hadd8 : (elemPtr + 24#64) + 8#64 = elemPtr + 32#64 := by bv_omega
    rw [hadd8]
    prog_steps_block
    refine wpProgOps_call_ext_gpr0_bupd (P := putStrProg) (ext := putStrExt A)
      (nArgs := 3) (xs := [vBuf, BitVec.ofNat 64 vCap, 1#64])
      (F := F ∗ ptsToU64 (elemPtr + 24#64) .full (BitVec.ofNat 64 vCap) ∗
        ptsToU64 (elemPtr + 32#64) .full vBuf ∗
        ptsToU64 ((elemPtr + 24#64) + 16#64) .full (BitVec.ofNat 64 v.length) ∗
        ptsTo keyBuf .full nameBytes ∗ VecU8Tail A.Block keyCap keyBuf .full nameBytes ∗
        ptsToU64 valVecPtr .full (BitVec.ofNat 64 valCap) ∗
        ptsToU64 (valVecPtr + 8#64) .full valBuf ∗
        ptsToU64 (valVecPtr + 16#64) .full (BitVec.ofNat 64 valBytes.length) ∗
        ptsTo valBuf .full valBytes ∗ VecU8Tail A.Block valCap valBuf .full valBytes)
      rfl (Or.inr <| Or.inl ⟨rfl, rfl, vBuf, vCap, pa, sa, rfl⟩) rfl rfl ?_ ?_
    · dsimp only
      refine bupd_forget_vecTail hvCap0 hvLe hvCapBnd (by sep_frame; exact Entails.rfl) ?_
      refine AtomSep.bupd_mono ?_
      rw [AtomSep.sepConj_assoc]
      exact pure_sepConj_intro_left ⟨rfl, hvNe0⟩ (by sep_perm)
    · rw [← hadd8]
      simp only [wpOps, wpTerm, envGetList]
      exact Entails.trans (by sep_perm) hB7

private theorem putStr_b3_mismatch {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (A : CliAllocIface onExit pl ctx) (ab : AllocaId → BitVec 64)
    (keyBuf valVecPtr dirPtr bufPtr elemPtr : BitVec 64) (keyCap changedLen remCount : Nat)
    (k nameBytes : List (BitVec 8))
    (hname63 : nameBytes.length < 2 ^ 63) (hk_bnd : keyBuf.toNat + nameBytes.length ≤ 2 ^ 64) (hk_ne : k ≠ nameBytes)
    (F : SepProp) (post : List Val → SepProp)
    (hB2 : (F ∗ RustVecU8Own A.Block elemPtr .full k ∗ ptsTo keyBuf .full nameBytes) ⊢
      putStrWpBlk A ab post 2
        [.int .w64 keyBuf, .int .w64 (BitVec.ofNat 64 keyCap), .int .w64 valVecPtr, .int .w64 dirPtr,
         .int .w64 (BitVec.ofNat 64 nameBytes.length), .int .w64 (BitVec.ofNat 64 changedLen),
         .int .w64 bufPtr, .int .w64 (elemPtr + 32#64), .int .w64 (BitVec.ofNat 64 (48 * remCount))]) :
    (F ∗ RustVecU8Own A.Block elemPtr .full k ∗ ptsTo keyBuf .full nameBytes) ⊢
    putStrWpBlk A ab post 3
      [.int .w64 keyBuf, .int .w64 (BitVec.ofNat 64 keyCap), .int .w64 valVecPtr, .int .w64 dirPtr,
       .int .w64 (BitVec.ofNat 64 nameBytes.length), .int .w64 (BitVec.ofNat 64 changedLen),
       .int .w64 bufPtr, .int .w64 (elemPtr + 32#64), .int .w64 (BitVec.ofNat 64 (48 * remCount))] := by
  refine open_vec_entails (ptr := elemPtr) (by sep_frame; exact Entails.rfl) fun kCap kBuf hk24 hkLe hk63 hkNe0 hkCapBnd hkSliceBnd => ?_
  prog_enter
  have h16 : (elemPtr + 32#64) + 0xfffffffffffffff0#64 = elemPtr + 16#64 := by bv_omega
  have h8 : (elemPtr + 32#64) + 0xffffffffffffffe8#64 = elemPtr + 8#64 := by bv_omega
  prog_steps_block
  by_cases hlen : k.length = nameBytes.length
  · have hne_f : (BitVec.ofNat 64 k.length != BitVec.ofNat 64 nameBytes.length) = false := by
      simp [hlen]
    simp only [hne_f, Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    refine wpProgOps_call_ext_gpr1 (P := putStrProg) (ext := putStrExt A)
      (nArgs := 3) (xs := [kBuf, keyBuf, BitVec.ofNat 64 nameBytes.length])
      (F := F ∗ ptsToU64 elemPtr .full (BitVec.ofNat 64 kCap) ∗
        ptsToU64 (elemPtr + 8#64) .full kBuf ∗
        ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 k.length) ∗
        VecU8Tail A.Block kCap kBuf .full k)
      rfl (Or.inl ⟨rfl, rfl, kBuf, keyBuf, k, nameBytes, rfl⟩) rfl rfl ?_ ?_
    · dsimp only; rw [AtomSep.sepConj_assoc]
      refine pure_sepConj_intro_left ?_ (by sep_perm)
      refine ⟨rfl, rfl, ?_, hlen, hkSliceBnd, hk_bnd⟩
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hlen]
    · intro r0
      dsimp only; rw [AtomSep.sepConj_assoc]
      refine pure_sepConj_elim_left fun hiff => ?_
      have hr0_ne : (r0.truncate 32 != 0#32) = true := by
        rw [bne_iff_ne]; intro hz; exact hk_ne (hiff.mp hz)
      prog_steps_block
      simp only [hr0_ne, ↓reduceIte]
      sep_rw [rustVecU8Own_close_slice A.Block hk24 hkLe hk63 hkNe0 hkCapBnd]
      exact Entails.trans (by sep_perm) hB2
  · have hne_t : (BitVec.ofNat 64 k.length != BitVec.ofNat 64 nameBytes.length) = true := by
      rw [bne_iff_ne]; intro heq; exact hlen ((ofNat64_inj (by omega) (by omega)).mp (beq_iff_eq.mpr heq))
    simp only [hne_t, ↓reduceIte]
    sep_rw [rustVecU8Own_close_slice A.Block hk24 hkLe hk63 hkNe0 hkCapBnd]
    exact Entails.trans (by sep_perm) hB2

private theorem putStr_scan_miss {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (A : CliAllocIface onExit pl ctx) (ab : AllocaId → BitVec 64)
    (keyBuf valVecPtr dirPtr bufPtr : BitVec 64) (keyCap changedLen : Nat) (nameBytes : List (BitVec 8))
    (hname63 : nameBytes.length < 2 ^ 63) (hk_bnd : keyBuf.toNat + nameBytes.length ≤ 2 ^ 64)
    (post : List Val → SepProp) :
    ∀ (kv : List (BitVec 8) × List (BitVec 8)) (rest : List (List (BitVec 8) × List (BitVec 8)))
      (elemPtr : BitVec 64) (F : SepProp),
      dirLookup (kv :: rest) nameBytes = none →
      elemPtr.toNat + 48 * (kv :: rest).length ≤ 2 ^ 64 →
      48 * (kv :: rest).length < 2 ^ 63 →
      ((F ∗ DirEntrySliceOwn A.Block elemPtr .full (kv :: rest) ∗ ptsTo keyBuf .full nameBytes) ⊢
        putStrWpBlk A ab post 9
          [.int .w64 keyBuf, .int .w64 (BitVec.ofNat 64 keyCap), .int .w64 valVecPtr, .int .w64 dirPtr,
           .int .w64 (BitVec.ofNat 64 nameBytes.length), .int .w64 (BitVec.ofNat 64 changedLen), .int .w64 bufPtr]) →
      (F ∗ DirEntrySliceOwn A.Block elemPtr .full (kv :: rest) ∗ ptsTo keyBuf .full nameBytes) ⊢
      putStrWpBlk A ab post 3
        [.int .w64 keyBuf, .int .w64 (BitVec.ofNat 64 keyCap), .int .w64 valVecPtr, .int .w64 dirPtr,
         .int .w64 (BitVec.ofNat 64 nameBytes.length), .int .w64 (BitVec.ofNat 64 changedLen),
         .int .w64 bufPtr, .int .w64 (elemPtr + 32#64), .int .w64 (BitVec.ofNat 64 (48 * (kv :: rest).length))] := by
  intro (k, v) rest
  induction rest generalizing k v with
  | nil =>
    intro elemPtr F hlook _hbnd _hlen63 hB9
    dsimp only [dirLookup] at hlook
    have hk_ne : k ≠ nameBytes := fun h => by simp [h] at hlook
    rw [dirEntrySliceOwn_cons]
    refine Entails.trans (by sep_perm)
      (putStr_b3_mismatch A ab keyBuf valVecPtr dirPtr bufPtr elemPtr keyCap changedLen 1 k nameBytes
        hname63 hk_bnd hk_ne (F ∗ RustVecU8Own A.Block (elemPtr + 24#64) .full v ∗
          DirEntrySliceOwn A.Block (elemPtr + 48#64) .full []) post ?_)
    prog_enter; prog_pure_n 5
    simp only [wpOps, wpTerm, envGet, envGetList]
    refine Entails.trans (by rw [dirEntrySliceOwn_cons] at hB9; exact Entails.trans (by sep_perm) hB9) ?_
    change _ ⊢ emp ∗ _
    rw [emp_sepConj]; exact Entails.rfl
  | cons kv2 rest2 ih =>
    rcases kv2 with ⟨k2, v2⟩
    intro elemPtr F hlook hbnd hlen63 hB9
    rw [show dirLookup ((k, v) :: (k2, v2) :: rest2) nameBytes =
      if k = nameBytes then some v else dirLookup ((k2, v2) :: rest2) nameBytes from rfl] at hlook
    have hk_ne : k ≠ nameBytes := fun h => by simp [h] at hlook
    simp only [hk_ne, ↓reduceIte] at hlook
    rw [dirEntrySliceOwn_cons]
    refine Entails.trans (by sep_perm)
      (putStr_b3_mismatch A ab keyBuf valVecPtr dirPtr bufPtr elemPtr keyCap changedLen
        ((k, v) :: (k2, v2) :: rest2).length k nameBytes hname63 hk_bnd hk_ne
        (F ∗ RustVecU8Own A.Block (elemPtr + 24#64) .full v ∗
          DirEntrySliceOwn A.Block (elemPtr + 48#64) .full ((k2, v2) :: rest2)) post ?_)
    prog_enter; prog_steps_block
    have hneq48 : (BitVec.ofNat 64 (48 * ((k, v) :: (k2, v2) :: rest2).length) == 48#64) = false := by
      rw [Bool.eq_false_iff]; intro heq
      have := (ofNat64_inj (a := 48 * ((k, v) :: (k2, v2) :: rest2).length) (b := 48) (by omega) (by decide)).mp heq
      simp at this
    simp only [hneq48, Bool.false_eq_true, ↓reduceIte]
    rw [show elemPtr + 80#64 = (elemPtr + 48#64) + 32#64 by bv_omega,
        sub48_ofNat64 (by simp) (by omega), show ((k, v) :: (k2, v2) :: rest2).length - 1 = ((k2, v2) :: rest2).length by simp]
    refine Entails.trans (by sep_perm)
      (ih k2 v2 (elemPtr + 48#64)
        (F ∗ RustVecU8Own A.Block elemPtr .full k ∗ RustVecU8Own A.Block (elemPtr + 24#64) .full v)
        hlook (next_entry_bnd hbnd) (by simp only [List.length_cons] at hlen63 ⊢; omega) ?_)
    rw [dirEntrySliceOwn_cons] at hB9
    exact Entails.trans (by sep_perm) hB9

private theorem putStr_b3_hit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (A : CliAllocIface onExit pl ctx) (ab : AllocaId → BitVec 64)
    (keyBuf valVecPtr dirPtr bufPtr elemPtr : BitVec 64) (keyCap changedLen remCount pa sa : Nat)
    (k v valBytes : List (BitVec 8))
    (hkLe : k.length ≤ keyCap) (hk63 : keyCap < 2 ^ 63)
    (hkNe0 : keyBuf ≠ 0#64) (hkCapBnd : keyBuf.toNat + keyCap ≤ 2 ^ 64)
    (hkSliceBnd : keyBuf.toNat + k.length ≤ 2 ^ 64)
    (F : SepProp) (post : List Val → SepProp)
    (hFinish : (|==> (F ∗ RustVecU8Own A.Block elemPtr .full k ∗ RustVecU8Own A.Block (elemPtr + 24#64) .full valBytes ∗
      ptsToUninit valVecPtr 24 ∗ A.Heap pa sa)) ⊢ post []) :
    (F ∗ RustVecU8Own A.Block elemPtr .full k ∗ RustVecU8Own A.Block (elemPtr + 24#64) .full v ∗
      ptsTo keyBuf .full k ∗ VecU8Tail A.Block keyCap keyBuf .full k ∗
      RustVecU8Own A.Block valVecPtr .full valBytes ∗ A.Heap pa sa) ⊢
    putStrWpBlk A ab post 3
      [.int .w64 keyBuf, .int .w64 (BitVec.ofNat 64 keyCap), .int .w64 valVecPtr, .int .w64 dirPtr,
       .int .w64 (BitVec.ofNat 64 k.length), .int .w64 (BitVec.ofNat 64 changedLen),
       .int .w64 bufPtr, .int .w64 (elemPtr + 32#64), .int .w64 (BitVec.ofNat 64 (48 * remCount))] := by
  refine open_vec_entails (ptr := elemPtr) (by sep_frame; exact Entails.rfl)
    fun kCap kBuf hk24 hkLe' hk63' hkNe0' hkCapBnd' hkSliceBnd' => ?_
  prog_enter
  have h16 : (elemPtr + 32#64) + 0xfffffffffffffff0#64 = elemPtr + 16#64 := by bv_omega
  have h8 : (elemPtr + 32#64) + 0xffffffffffffffe8#64 = elemPtr + 8#64 := by bv_omega
  prog_steps_block
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  prog_enter; prog_steps_block
  refine wpProgOps_call_ext_gpr1 (P := putStrProg) (ext := putStrExt A)
    (nArgs := 3) (xs := [kBuf, keyBuf, BitVec.ofNat 64 k.length])
    (F := F ∗ ptsToU64 elemPtr .full (BitVec.ofNat 64 kCap) ∗ ptsToU64 (elemPtr + 8#64) .full kBuf ∗
      ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 k.length) ∗ VecU8Tail A.Block kCap kBuf .full k ∗
      RustVecU8Own A.Block (elemPtr + 24#64) .full v ∗
      VecU8Tail A.Block keyCap keyBuf .full k ∗ RustVecU8Own A.Block valVecPtr .full valBytes ∗ A.Heap pa sa)
    rfl (Or.inl ⟨rfl, rfl, kBuf, keyBuf, k, k, rfl⟩) rfl rfl ?_ ?_
  · dsimp only; rw [AtomSep.sepConj_assoc]
    refine pure_sepConj_intro_left ?_ (by sep_perm)
    exact ⟨rfl, rfl, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], rfl, hkSliceBnd', hkSliceBnd⟩
  · intro r0
    dsimp only; rw [AtomSep.sepConj_assoc]
    refine pure_sepConj_elim_left fun hiff => ?_
    have hr0_z : (r0.truncate 32 != 0#32) = false := by simp [hiff.mpr rfl]
    prog_steps_block; simp only [hr0_z, Bool.false_eq_true, ↓reduceIte]
    sep_rw [rustVecU8Own_close_slice A.Block hk24 hkLe' hk63' hkNe0' hkCapBnd']
    refine Entails.trans (by sep_perm)
      (putStr_b5_hit A ab keyBuf valVecPtr elemPtr keyCap pa sa v k valBytes hkLe hk63 hkNe0 hkCapBnd
        (F ∗ RustVecU8Own A.Block elemPtr .full k) post ?_)
    exact Entails.trans (AtomSep.bupd_mono (by sep_perm)) hFinish

private theorem putStr_scan_hit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (A : CliAllocIface onExit pl ctx) (ab : AllocaId → BitVec 64)
    (keyBuf valVecPtr dirPtr bufPtr : BitVec 64) (keyCap changedLen pa sa : Nat)
    (nameBytes valBytes oldVal : List (BitVec 8))
    (hkLe : nameBytes.length ≤ keyCap) (hk63 : keyCap < 2 ^ 63)
    (hkNe0 : keyBuf ≠ 0#64) (hkCapBnd : keyBuf.toNat + keyCap ≤ 2 ^ 64)
    (hkSliceBnd : keyBuf.toNat + nameBytes.length ≤ 2 ^ 64) (post : List Val → SepProp) :
    ∀ (kv : List (BitVec 8) × List (BitVec 8)) (rest : List (List (BitVec 8) × List (BitVec 8)))
      (elemPtr : BitVec 64) (F : SepProp),
      dirLookup (kv :: rest) nameBytes = some oldVal →
      elemPtr.toNat + 48 * (kv :: rest).length ≤ 2 ^ 64 →
      48 * (kv :: rest).length < 2 ^ 63 →
      ((|==> (F ∗ DirEntrySliceOwn A.Block elemPtr .full (dirUpsert (kv :: rest) nameBytes valBytes) ∗
        ptsToUninit valVecPtr 24 ∗ A.Heap pa sa)) ⊢ post []) →
      (F ∗ DirEntrySliceOwn A.Block elemPtr .full (kv :: rest) ∗ ptsTo keyBuf .full nameBytes ∗
        VecU8Tail A.Block keyCap keyBuf .full nameBytes ∗ RustVecU8Own A.Block valVecPtr .full valBytes ∗ A.Heap pa sa) ⊢
      putStrWpBlk A ab post 3
        [.int .w64 keyBuf, .int .w64 (BitVec.ofNat 64 keyCap), .int .w64 valVecPtr, .int .w64 dirPtr,
         .int .w64 (BitVec.ofNat 64 nameBytes.length), .int .w64 (BitVec.ofNat 64 changedLen),
         .int .w64 bufPtr, .int .w64 (elemPtr + 32#64), .int .w64 (BitVec.ofNat 64 (48 * (kv :: rest).length))] := by
  intro (k, v) rest
  induction rest generalizing k v with
  | nil =>
    intro elemPtr F hlook _hbnd _hlen63 hFinish
    dsimp only [dirLookup] at hlook
    by_cases hk : k = nameBytes
    · subst hk; simp only [dirUpsert, ↓reduceIte] at hFinish
      rw [dirEntrySliceOwn_cons]
      refine Entails.trans (by sep_perm)
        (putStr_b3_hit A ab keyBuf valVecPtr dirPtr bufPtr elemPtr keyCap changedLen 1 pa sa k v valBytes
          hkLe hk63 hkNe0 hkCapBnd hkSliceBnd (F ∗ DirEntrySliceOwn A.Block (elemPtr + 48#64) .full []) post ?_)
      rw [dirEntrySliceOwn_cons] at hFinish
      exact Entails.trans (AtomSep.bupd_mono (by sep_perm)) hFinish
    · simp [hk] at hlook
  | cons kv2 rest2 ih =>
    rcases kv2 with ⟨k2, v2⟩
    intro elemPtr F hlook hbnd hlen63 hFinish
    by_cases hk : k = nameBytes
    · subst hk
      rw [show dirUpsert ((k, v) :: (k2, v2) :: rest2) k valBytes = (k, valBytes) :: (k2, v2) :: rest2 by
        simp [dirUpsert]] at hFinish
      rw [dirEntrySliceOwn_cons]
      refine Entails.trans (by sep_perm)
        (putStr_b3_hit A ab keyBuf valVecPtr dirPtr bufPtr elemPtr keyCap changedLen
          ((k, v) :: (k2, v2) :: rest2).length pa sa k v valBytes hkLe hk63 hkNe0 hkCapBnd hkSliceBnd
          (F ∗ DirEntrySliceOwn A.Block (elemPtr + 48#64) .full ((k2, v2) :: rest2)) post ?_)
      rw [dirEntrySliceOwn_cons] at hFinish
      exact Entails.trans (AtomSep.bupd_mono (by sep_perm)) hFinish
    · rw [show dirLookup ((k, v) :: (k2, v2) :: rest2) nameBytes =
        if k = nameBytes then some v else dirLookup ((k2, v2) :: rest2) nameBytes from rfl] at hlook
      rw [show dirUpsert ((k, v) :: (k2, v2) :: rest2) nameBytes valBytes =
        if k = nameBytes then (k, valBytes) :: (k2, v2) :: rest2
        else (k, v) :: dirUpsert ((k2, v2) :: rest2) nameBytes valBytes from rfl] at hFinish
      simp only [hk, ↓reduceIte] at hlook hFinish
      rw [dirEntrySliceOwn_cons]
      refine Entails.trans (by sep_perm)
        (putStr_b3_mismatch A ab keyBuf valVecPtr dirPtr bufPtr elemPtr keyCap changedLen
          ((k, v) :: (k2, v2) :: rest2).length k nameBytes (by omega) hkSliceBnd hk
          (F ∗ RustVecU8Own A.Block (elemPtr + 24#64) .full v ∗
            DirEntrySliceOwn A.Block (elemPtr + 48#64) .full ((k2, v2) :: rest2) ∗
            VecU8Tail A.Block keyCap keyBuf .full nameBytes ∗
            RustVecU8Own A.Block valVecPtr .full valBytes ∗ A.Heap pa sa) post ?_)
      prog_enter; prog_steps_block
      have hneq48 : (BitVec.ofNat 64 (48 * ((k, v) :: (k2, v2) :: rest2).length) == 48#64) = false := by
        rw [Bool.eq_false_iff]; intro heq
        have := (ofNat64_inj (a := 48 * ((k, v) :: (k2, v2) :: rest2).length) (b := 48) (by omega) (by decide)).mp heq
        simp at this
      simp only [hneq48, Bool.false_eq_true, ↓reduceIte]
      rw [show elemPtr + 80#64 = (elemPtr + 48#64) + 32#64 by bv_omega,
          sub48_ofNat64 (by simp) (by omega), show ((k, v) :: (k2, v2) :: rest2).length - 1 = ((k2, v2) :: rest2).length by simp]
      refine Entails.trans (by sep_perm)
        (ih k2 v2 (elemPtr + 48#64)
          (F ∗ RustVecU8Own A.Block elemPtr .full k ∗ RustVecU8Own A.Block (elemPtr + 24#64) .full v)
          hlook (next_entry_bnd hbnd) (by simp only [List.length_cons] at hlen63 ⊢; omega) ?_)
      rw [dirEntrySliceOwn_cons] at hFinish
      exact Entails.trans (AtomSep.bupd_mono (by sep_perm)) hFinish

private theorem putStr_b10_append {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (A : CliAllocIface onExit pl ctx) (ab : AllocaId → BitVec 64)
    (dirPtr pathPtr valVecPtr keyBuf newBuf : BitVec 64) (pathLen keyCap newCap : Nat)
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes valBytes : List (BitVec 8))
    (hdir40 : dirPtr.toNat + 40 ≤ 2 ^ 64) (hkLe : nameBytes.length ≤ keyCap) (hk63 : keyCap < 2 ^ 63)
    (hkNe0 : keyBuf ≠ 0#64) (hkCapBnd : keyBuf.toNat + keyCap ≤ 2 ^ 64)
    (hcap_ge : changed.length + 1 ≤ newCap) (h48_new63 : 48 * newCap < 2 ^ 63)
    (hnewNe : newBuf ≠ 0#64) (hnewAl8 : newBuf.toNat % 8 = 0) (hnewBnd : newBuf.toNat + 48 * newCap ≤ 2 ^ 64)
    (hlook : dirLookup changed nameBytes = none)
    (F : SepProp) (post : List Val → SepProp)
    (hFinish : (|==> (F ∗ DirOwn A.Block dirPtr pathPtr pathLen .full (dirUpsert changed nameBytes valBytes) ∗
      ptsToUninit valVecPtr 24)) ⊢ post []) :
    (F ∗ ptsToU64 dirPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (dirPtr + 8#64) .full newBuf ∗
      ptsToU64 (dirPtr + 16#64) .full (BitVec.ofNat 64 changed.length) ∗ ptsToU64 (dirPtr + 24#64) .full pathPtr ∗
      ptsToU64 (dirPtr + 32#64) .full (BitVec.ofNat 64 pathLen) ∗ DirEntrySliceOwn A.Block newBuf .full changed ∗
      ptsToUninit (newBuf + BitVec.ofNat 64 (48 * changed.length)) (48 * (newCap - changed.length)) ∗
      A.Block newBuf (48 * newCap) ∗ ptsTo keyBuf .full nameBytes ∗ VecU8Tail A.Block keyCap keyBuf .full nameBytes ∗
      RustVecU8Own A.Block valVecPtr .full valBytes) ⊢
    putStrWpBlk A ab post 10
      [.int .w64 keyBuf, .int .w64 (BitVec.ofNat 64 keyCap), .int .w64 valVecPtr, .int .w64 dirPtr,
       .int .w64 (BitVec.ofNat 64 nameBytes.length), .int .w64 (BitVec.ofNat 64 changed.length), .int .w64 newBuf] := by
  obtain ⟨slotPtr, hslot_def⟩ : ∃ s, newBuf + BitVec.ofNat 64 (48 * changed.length) = s := ⟨_, rfl⟩
  have hslot_eq : slotPtr.toNat = newBuf.toNat + 48 * changed.length := by
    rw [← hslot_def, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 48 * changed.length < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hslot_next : slotPtr + 48#64 = newBuf + BitVec.ofNat 64 (48 * (changed.length + 1)) := by
    rw [← hslot_def, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    change (48 * changed.length % 2 ^ 64 + 48) % 2 ^ 64 = 48 * (changed.length + 1) % 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega : 48 * changed.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 48 * changed.length + 48 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 48 * (changed.length + 1) < 2 ^ 64)]; omega
  have hmul48 : newBuf + BitVec.ofNat 64 changed.length * 48#64 = slotPtr := by
    rw [← hslot_def]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; change (changed.length % 2 ^ 64 * 48) % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt (by omega : changed.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : changed.length * 48 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 48 * changed.length < 2 ^ 64), Nat.mul_comm]
  rw [hslot_def, show 48 * (newCap - changed.length) = 48 + 48 * (newCap - (changed.length + 1)) by omega,
      ptsToUninit_add (addr := slotPtr) (m := 48) (by omega),
      show slotPtr + BitVec.ofNat 64 48 = slotPtr + 48#64 from rfl, hslot_next, ptsToUninit_48_split slotPtr]
  refine open_vec_entails (ptr := valVecPtr) (by sep_frame; exact Entails.rfl) fun valCap valBuf _ hvalLe hval63 hvalNe0 hvalCapBnd _ => ?_
  prog_enter
  sep_rw [Entails.of_eq (ptsToU128_pair64 valVecPtr .full (BitVec.ofNat 64 valCap) valBuf)]
  prog_steps_block
  have h40 : slotPtr + 40#64 = (slotPtr + 24#64) + 16#64 := by bv_omega
  rw [hmul48, add1_ofNat64 (by omega)]
  prog_steps_block; prog_enter; prog_steps_block
  sep_rw [Entails.of_eq (ptsToU128_pair64 valVecPtr .full (BitVec.ofNat 64 valCap) valBuf).symm]
  sep_rw [Entails.of_eq (ptsToU128_pair64 (slotPtr + 24#64) .full (BitVec.ofNat 64 valCap) valBuf).symm]
  rw [h40]
  have hslot24_bnd : (slotPtr + 24#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, hslot_eq, show (24#64 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  sep_rw [rustVecU8Own_close_slice A.Block (by omega : slotPtr.toNat + 24 ≤ 2 ^ 64) hkLe hk63 hkNe0 hkCapBnd]
  sep_rw [rustVecU8Own_close_slice A.Block hslot24_bnd hvalLe hval63 hvalNe0 hvalCapBnd]
  sep_rw [Entails.of_eq (show (RustVecU8Own A.Block slotPtr .full nameBytes ∗ RustVecU8Own A.Block (slotPtr + 24#64) .full valBytes) =
    DirEntrySliceOwn A.Block slotPtr .full [(nameBytes, valBytes)] by simp [DirEntrySliceOwn])]
  rw [← hslot_def]
  sep_rw [Entails.of_eq (dirEntrySliceOwn_append A.Block newBuf .full changed [(nameBytes, valBytes)] (by omega))]
  rw [← dirUpsert_eq_append_of_lookup_none changed nameBytes valBytes hlook]
  have hup_len : (dirUpsert changed nameBytes valBytes).length = changed.length + 1 := by
    rw [dirUpsert_eq_append_of_lookup_none changed nameBytes valBytes hlook, List.length_append, List.length_singleton]
  have hup_le : (dirUpsert changed nameBytes valBytes).length ≤ newCap := by rw [hup_len]; omega
  have hup_pos : newCap ≠ 0 := by omega
  rw [← hup_len]
  sep_rw [fold_dirOwn_nonempty A.Block hdir40 hup_le (by omega) h48_new63 hup_pos hnewNe hnewAl8 hnewBnd]
  refine bupd_forget_vecHdr24 valVecPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
  exact Entails.trans (AtomSep.bupd_mono (by sep_perm)) hFinish

set_option maxHeartbeats 400000 in
theorem dir_put_string_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (A : CliAllocIface onExit pl ctx)
    (dirPtr pathPtr keyStringPtr valVecPtr : BitVec 64) (pathLen : Nat)
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes valBytes : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : CliStoresPlacement pl) (hdirPut : ctx ⊢ CliStoresDirPutCtx pl)
    (hbcmp : ∀ p1 p2 dq1 dq2 bs1 bs2, AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpSpec p1 p2 dq1 dq2 bs1 bs2))
    (hgrowFresh : ∀ selfPtr oldPtr pa sa,
      AbiCallOk onExit (pl.symAddr growOneDirEntrySym) ctx
        (unifiedRawVecGrowOneFreshSpec A selfPtr oldPtr 48 pa sa))
    (hgrowGrow : ∀ selfPtr oldPtr oldCap bs pa sa,
      AbiCallOk onExit (pl.symAddr growOneDirEntrySym) ctx
        (unifiedRawVecGrowOneGrowSpec A selfPtr oldPtr 48 oldCap bs pa sa)) :
    AbiCallOk onExit (pl.atomAddr dirPutStringAtom.id) ctx
      (unifiedDirPutStringSpec A dirPtr pathPtr keyStringPtr valVecPtr pathLen changed nameBytes valBytes physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded dirPutStringAtom pl := Entails.trans hdirPut (by unfold CliStoresDirPutCtx; sep_cancel)
  have h63 := max_malloc_req_lt_pow63
  have hmaxLe := A.maxReq_le
  let growReq := 48 * rawVecGrowOneCap changed.length
  let costP := Nat.max (A.allocPhys 192) (A.reallocPhys growReq)
  let costS := Nat.max (A.allocSlots 192) (A.reallocSlots growReq)
  let postRes : SepProp :=
    DirOwn A.Block dirPtr pathPtr pathLen .full (dirUpsert changed nameBytes valBytes) ∗
    ptsToUninit keyStringPtr 24 ∗ ptsToUninit valVecPtr 24 ∗
    A.Heap (physAvail - costP) (slotsAvail - costS)
  let v4Spec : V4CallSpec SepProp :=
    { cc := 0
      pre := fun args => match args with
        | [.int .w64 x0, .int .w64 x1, .int .w64 x2] =>
          ⌜x0 = dirPtr ∧ x1 = keyStringPtr ∧ x2 = valVecPtr ∧ growReq ≤ A.maxReq ∧
            costP ≤ physAvail ∧ costS ≤ slotsAvail⌝ ∗
          DirOwn A.Block dirPtr pathPtr pathLen .full changed ∗
          RustVecU8Own A.Block keyStringPtr .full nameBytes ∗
          RustVecU8Own A.Block valVecPtr .full valBytes ∗
          A.Heap physAvail slotsAvail
        | _ => ⌜False⌝
      post := fun _ rets => ⌜rets = []⌝ ∗ |==> postRes }
  have hcc0 : (putStrExt A).callConvs.lookup 0 = some cliDirPutString1_cc := by dsimp only [putStrExt]; decide
  have hsig0 : callConvToCallSig? cliDirPutString1_cc (putStrStackOf A putStrSym) .sysv =
      some (AtomSep.ABI.V2.CallSig.c 3 0 (putStrStackOf A putStrSym) .sysv) := rfl
  have hV5 := abiCallOk_of_wpProgCall_noTpidr (tp := 0#64) (sym := putStrSym) (ccId := 0)
    (spec := v4Spec) (putStrLinked A hpl hcode hbcmp hgrowFresh hgrowGrow) hcc0 hsig0 ?_
  · refine AbiCallOk.elim_post_bupd
      (spec := unifiedDirPutStringSpec A dirPtr pathPtr keyStringPtr valVecPtr pathLen changed nameBytes valBytes physAvail slotsAvail)
      (AbiCallOk.conseq ?_ ?_ ?_ hV5)
    · dsimp only [V4CallSpec.toAbiSpec, unifiedDirPutStringSpec, putStrStackOf, putStrMaxCalleeStack, cliDirPutString1_hints]
      change 96 + (112 + max 64 (max A.allocStackNeed (max A.reallocStackNeed A.freeStackNeed))) ≤
        240 + max 64 (max A.allocStackNeed (max A.reallocStackNeed A.freeStackNeed))
      omega
    · intro rb; dsimp only [V4CallSpec.toAbiSpec, unifiedDirPutStringSpec, v4Spec,
        cliDirPutString1_cc, readCallConvArgs, List.map, Arm64Loc.readMachineRegs]; exact Entails.rfl
    · intro _ _; dsimp only [V4CallSpec.toAbiSpec, unifiedDirPutStringSpec, v4Spec,
        cliDirPutString1_cc, readCallConvRets, List.map]
      exact pure_sepConj_elim_left fun _ => Entails.rfl
  · intro args
    have hFalse : ∀ {Q : SepProp}, (⌜False⌝ : SepProp) ⊢ Q := fun {_} => by
      rw [← AtomSep.sepConj_emp ⌜False⌝]; exact pure_sepConj_elim_left False.elim
    dsimp only [v4Spec]
    split
    · rename_i x0 x1 x2
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hgrowMax, hphys, hslots⟩ => ?_
      subst x0 x1 x2
      prog_inline; intro ab _
      prog_enter
      refine open_dir_entails (by sep_frame; exact Entails.rfl) fun cap bufPtr hdir40 hchLe hcap63 h48cap63 hbufNe hbufAl8 hbufBnd => ?_
      refine open_vec_entails (ptr := keyStringPtr) (by sep_frame; exact Entails.rfl) fun keyCap keyBuf _ hkLe hk63 hkNe0 hkCapBnd hkSliceBnd => ?_
      prog_steps_block
      let K_hdr : SepProp := ptsToU64 keyStringPtr .full (BitVec.ofNat 64 keyCap) ∗
        ptsToU64 (keyStringPtr + 8#64) .full keyBuf ∗
        ptsToU64 (keyStringPtr + 16#64) .full (BitVec.ofNat 64 nameBytes.length)
      have hFinishKey : ∀ {R : SepProp},
          (R ∗ ptsToUninit keyStringPtr 24 ⊢ postRes) →
          (|==> (K_hdr ∗ R)) ⊢ ⌜([] : List Val) = []⌝ ∗ |==> postRes := fun {R} hR => by
        refine pure_sepConj_intro_left rfl ?_
        refine Entails.trans (AtomSep.bupd_mono (bupd_forget_vecHdr24 keyStringPtr _ _ _ (by dsimp only [K_hdr]; sep_frame; exact Entails.rfl) Entails.rfl)) ?_
        rw [AtomSep.bupd_trans]
        exact AtomSep.bupd_mono (Entails.trans (by sep_perm) hR)
      cases hlook : dirLookup changed nameBytes with
      | some oldVal =>
        rcases changed with _ | ⟨kv, rest⟩
        · simp [dirLookup] at hlook
        · have h48ch : 48 * (kv :: rest).length < 2 ^ 63 := by omega
          have hcapPos : cap ≠ 0 := by simp at hchLe; omega
          have hch_ne0 : (BitVec.ofNat 64 (rest.length + 1) == 0#64) = false := by
            rw [Bool.eq_false_iff]; intro hz
            have := (ofNat64_eq_zero_iff (by simp at h48ch; omega)).mp hz; omega
          simp only [List.length_cons, hch_ne0, Bool.false_eq_true, ↓reduceIte, hcapPos]
          prog_enter; prog_pure_n 7
          simp only [wpOps, wpTerm, envGetList]
          rw [mul48_shift_simple (by simp only [List.length_cons] at h48ch; omega)]
          refine Entails.trans (by dsimp only [K_hdr, List.length_cons]; sep_perm)
            (putStr_scan_hit A ab keyBuf valVecPtr dirPtr bufPtr keyCap (kv :: rest).length physAvail slotsAvail
              nameBytes valBytes oldVal hkLe hk63 hkNe0 hkCapBnd hkSliceBnd
              (fun rets => ⌜rets = []⌝ ∗ |==> postRes) kv rest bufPtr
              (K_hdr ∗ ptsToU64 dirPtr .full (BitVec.ofNat 64 cap) ∗
                ptsToU64 (dirPtr + 8#64) .full bufPtr ∗ ptsToU64 (dirPtr + 16#64) .full (BitVec.ofNat 64 (kv :: rest).length) ∗
                ptsToU64 (dirPtr + 24#64) .full pathPtr ∗ ptsToU64 (dirPtr + 32#64) .full (BitVec.ofNat 64 pathLen) ∗
                ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * (kv :: rest).length)) (48 * (cap - (kv :: rest).length)) ∗
                A.Block bufPtr (48 * cap))
              hlook (by omega) h48ch ?_)
          refine Entails.trans (AtomSep.bupd_mono (by sep_perm)) (hFinishKey ?_)
          rw [← dirUpsert_length_of_lookup_some (kv :: rest) valBytes hlook]
          sep_rw [fold_dirOwn_nonempty A.Block hdir40
            (by rw [dirUpsert_length_of_lookup_some (kv :: rest) valBytes hlook]; exact hchLe)
            hcap63 h48cap63 hcapPos hbufNe hbufAl8 hbufBnd]
          sep_rw [A.Heap_mono (Nat.sub_le physAvail costP) (Nat.sub_le slotsAvail costS)]
          dsimp only [postRes]; sep_perm
      | none =>
        let P_dir : SepProp := if cap = 0 then emp else
          DirEntrySliceOwn A.Block bufPtr .full changed ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * changed.length)) (48 * (cap - changed.length)) ∗
          A.Block bufPtr (48 * cap)
        have hB9 :
            (K_hdr ∗ ptsToU64 dirPtr .full (BitVec.ofNat 64 cap) ∗
              ptsToU64 (dirPtr + 8#64) .full bufPtr ∗ ptsToU64 (dirPtr + 16#64) .full (BitVec.ofNat 64 changed.length) ∗
              ptsToU64 (dirPtr + 24#64) .full pathPtr ∗ ptsToU64 (dirPtr + 32#64) .full (BitVec.ofNat 64 pathLen) ∗
              P_dir ∗ ptsTo keyBuf .full nameBytes ∗ VecU8Tail A.Block keyCap keyBuf .full nameBytes ∗
              RustVecU8Own A.Block valVecPtr .full valBytes ∗ A.Heap physAvail slotsAvail) ⊢
            putStrWpBlk A ab (fun rets => ⌜rets = []⌝ ∗ |==> postRes) 9
              [.int .w64 keyBuf, .int .w64 (BitVec.ofNat 64 keyCap), .int .w64 valVecPtr, .int .w64 dirPtr,
               .int .w64 (BitVec.ofNat 64 nameBytes.length), .int .w64 (BitVec.ofNat 64 changed.length), .int .w64 bufPtr] := by
          prog_enter; prog_steps_block
          by_cases hfull : changed.length = cap
          · simp only [hfull, beq_self_eq_true, ↓reduceIte]
            by_cases hcap0 : cap = 0
            · subst hcap0; have hnil : changed = [] := List.eq_nil_of_length_eq_zero hfull
              subst hnil; dsimp only [P_dir]; simp only [↓reduceIte]
              prog_enter; prog_steps_block
              refine wpProgOps_call_ext_gpr0 (P := putStrProg) (ext := putStrExt A)
                (nArgs := 1) (xs := [dirPtr])
                (F := K_hdr ∗ ptsToU64 (dirPtr + 16#64) .full 0#64 ∗
                  ptsToU64 (dirPtr + 24#64) .full pathPtr ∗ ptsToU64 (dirPtr + 32#64) .full (BitVec.ofNat 64 pathLen) ∗
                  ptsTo keyBuf .full nameBytes ∗ VecU8Tail A.Block keyCap keyBuf .full nameBytes ∗
                  RustVecU8Own A.Block valVecPtr .full valBytes)
                rfl (Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, dirPtr, bufPtr, physAvail, slotsAvail, rfl⟩) rfl rfl ?_ ?_
              · dsimp only; simp only [AtomSep.sepConj_assoc, emp_sepConj]
                refine pure_sepConj_intro_left ?_ (by sep_perm)
                exact ⟨trivial, by omega, by dsimp [growReq, rawVecGrowOneCap] at hgrowMax; exact hgrowMax,
                  Nat.le_trans (Nat.le_max_left _ _) hphys, Nat.le_trans (Nat.le_max_left _ _) hslots⟩
              · ipm enter as [⟨newBuf, hnewP, hnc, hnb, hnu, hblk, hhp⟩, hF]
                ipm exit
                simp only [AtomSep.pers_emp, emp_sepConj, AtomSep.sepConj_assoc]
                refine pure_sepConj_elim_left fun ⟨hnewNe, hnewAl16, _, hnewBnd⟩ => ?_
                prog_pure_n 2; prog_load
                simp only [wpOps, wpTerm, envGetList]
                have hp_m : physAvail - costP ≤ physAvail - A.allocPhys (48 * 4) := by
                  have : A.allocPhys (48 * 4) ≤ costP := Nat.le_max_left _ _; omega
                have hs_m : slotsAvail - costS ≤ slotsAvail - A.allocSlots (48 * 4) := by
                  have : A.allocSlots (48 * 4) ≤ costS := Nat.le_max_left _ _; omega
                sep_rw [A.Heap_mono hp_m hs_m]
                have happ := putStr_b10_append A ab dirPtr pathPtr valVecPtr keyBuf newBuf
                  pathLen keyCap 4 [] nameBytes valBytes hdir40 hkLe hk63 hkNe0 hkCapBnd (by decide) (by decide)
                  hnewNe (by omega) (by omega) hlook
                  (K_hdr ∗ A.Heap (physAvail - costP) (slotsAvail - costS))
                  (fun rets => ⌜rets = []⌝ ∗ |==> postRes)
                  (Entails.trans (AtomSep.bupd_mono (by sep_perm)) (hFinishKey (by dsimp only [postRes]; sep_perm)))
                simp only [List.length_nil, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero,
                  show DirEntrySliceOwn A.Block newBuf .full [] = emp from rfl, emp_sepConj] at happ
                exact Entails.trans (by sep_perm) happ
            · dsimp only [P_dir]; simp only [hcap0, ↓reduceIte, hfull]
              sep_rw [dirEntrySliceOwn_to_hdrs A.Block bufPtr changed (by omega)]
              ipm enter as [⟨hs, hhsP, hhdr, hbufs⟩, hF]
              ipm exit
              simp only [AtomSep.pers_emp, emp_sepConj, AtomSep.sepConj_assoc]
              refine pure_sepConj_elim_left fun hhs_len => ?_
              have hhdr_len : (dirEntryHdrBytes hs).length = 48 * cap := by rw [dirEntryHdrBytes_len, hhs_len, hfull]
              prog_enter; prog_steps_block
              refine wpProgOps_call_ext_gpr0 (P := putStrProg) (ext := putStrExt A)
                (nArgs := 1) (xs := [dirPtr])
                (F := K_hdr ∗ ptsToU64 (dirPtr + 16#64) .full (BitVec.ofNat 64 cap) ∗
                  ptsToU64 (dirPtr + 24#64) .full pathPtr ∗ ptsToU64 (dirPtr + 32#64) .full (BitVec.ofNat 64 pathLen) ∗
                  LibsignalBinary.Proofs.Cli.StoresDir1.DirEntryBufsOwn A.Block hs changed ∗
                  ptsTo keyBuf .full nameBytes ∗ VecU8Tail A.Block keyCap keyBuf .full nameBytes ∗
                  RustVecU8Own A.Block valVecPtr .full valBytes)
                rfl (Or.inr <| Or.inr <| Or.inr ⟨rfl, rfl, dirPtr, bufPtr, cap, dirEntryHdrBytes hs, physAvail, slotsAvail, rfl⟩)
                rfl rfl ?_ ?_
              · dsimp only; simp only [AtomSep.sepConj_assoc]
                refine pure_sepConj_intro_left ?_ ?_
                · refine ⟨trivial, by omega, by omega, hbufNe, by omega, ?_, ?_, ?_⟩
                  · dsimp only [growReq] at hgrowMax; rwa [hfull] at hgrowMax
                  · dsimp only [costP, growReq] at hphys
                    have := Nat.le_trans (Nat.le_max_right _ _) hphys; rwa [hfull] at this
                  · dsimp only [costS, growReq] at hslots
                    have := Nat.le_trans (Nat.le_max_right _ _) hslots; rwa [hfull] at this
                · rw [show 48 * (cap - cap) = 48 * cap - (dirEntryHdrBytes hs).length by rw [hhdr_len]; omega, ← hhdr_len]
                  sep_perm
              · ipm enter as [⟨newBuf, hnewP, hnc, hnb, hnhdr, hnrem, hnblk, hnhp⟩, hF]
                ipm exit
                simp only [AtomSep.pers_emp, emp_sepConj, AtomSep.sepConj_assoc]
                refine pure_sepConj_elim_left fun ⟨hnewNe, hnewAl16, _, hnewBnd⟩ => ?_
                prog_pure_n 2; prog_load
                simp only [wpOps, wpTerm, envGetList]
                let newCap := rawVecGrowOneCap cap
                have hnewCap_ge : changed.length + 1 ≤ newCap := by
                  dsimp only [newCap, rawVecGrowOneCap]; rw [hfull]; change cap + 1 ≤ max (2 * cap) 4; omega
                rw [hhdr_len, show 48 * newCap - 48 * cap = 48 * (newCap - changed.length) by rw [hfull]; omega]
                sep_rw [dirEntrySliceOwn_of_hdrs A.Block newBuf hs changed hhs_len (by omega)]
                have hp_m : physAvail - costP ≤ physAvail - A.reallocPhys (48 * rawVecGrowOneCap cap) + A.freeRefund (48 * cap) := by
                  have : A.reallocPhys (48 * rawVecGrowOneCap cap) ≤ costP := by
                    dsimp only [costP, growReq]; rw [hfull]; exact Nat.le_max_right _ _
                  omega
                have hs_m : slotsAvail - costS ≤ slotsAvail - A.reallocSlots (48 * rawVecGrowOneCap cap) := by
                  have : A.reallocSlots (48 * rawVecGrowOneCap cap) ≤ costS := by
                    dsimp only [costS, growReq]; rw [hfull]; exact Nat.le_max_right _ _
                  omega
                sep_rw [A.Heap_mono hp_m hs_m]
                have h48_new63 : 48 * newCap < 2 ^ 63 := by
                  dsimp only [newCap]; dsimp only [growReq] at hgrowMax; rw [hfull] at hgrowMax; omega
                have happ := putStr_b10_append A ab dirPtr pathPtr valVecPtr keyBuf newBuf
                  pathLen keyCap newCap changed nameBytes valBytes hdir40 hkLe hk63 hkNe0 hkCapBnd hnewCap_ge
                  h48_new63 hnewNe (by omega) hnewBnd hlook
                  (K_hdr ∗ A.Heap (physAvail - costP) (slotsAvail - costS))
                  (fun rets => ⌜rets = []⌝ ∗ |==> postRes)
                  (Entails.trans (AtomSep.bupd_mono (by sep_perm)) (hFinishKey (by dsimp only [postRes]; sep_perm)))
                dsimp only [newCap] at happ ⊢
                rw [hfull] at happ ⊢
                exact Entails.trans (by sep_perm) happ
          · have hcapPos : cap ≠ 0 := by omega
            have hne_cap : (BitVec.ofNat 64 changed.length == BitVec.ofNat 64 cap) = false := by
              rw [Bool.eq_false_iff]; intro heq; exact hfull ((ofNat64_inj (by omega) (by omega)).mp heq)
            simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
            dsimp only [P_dir]; simp only [hcapPos, ↓reduceIte]
            sep_rw [A.Heap_mono (Nat.sub_le physAvail costP) (Nat.sub_le slotsAvail costS)]
            exact Entails.trans (by sep_perm)
              (putStr_b10_append A ab dirPtr pathPtr valVecPtr keyBuf bufPtr
                pathLen keyCap cap changed nameBytes valBytes hdir40 hkLe hk63 hkNe0 hkCapBnd (by omega)
                h48cap63 hbufNe hbufAl8 hbufBnd hlook
                (K_hdr ∗ A.Heap (physAvail - costP) (slotsAvail - costS))
                (fun rets => ⌜rets = []⌝ ∗ |==> postRes)
                (Entails.trans (AtomSep.bupd_mono (by sep_perm)) (hFinishKey (by dsimp only [postRes]; sep_perm))))
        rcases changed with _ | ⟨kv, rest⟩
        · simp only [List.length_nil, beq_self_eq_true, ↓reduceIte]
          exact Entails.trans (by dsimp only [K_hdr]; sep_perm) hB9
        · have h48ch : 48 * (kv :: rest).length < 2 ^ 63 := by omega
          have hcapPos : cap ≠ 0 := by simp at hchLe; omega
          have hch_ne0 : (BitVec.ofNat 64 (rest.length + 1) == 0#64) = false := by
            rw [Bool.eq_false_iff]; intro hz
            have := (ofNat64_eq_zero_iff (by simp at h48ch; omega)).mp hz; omega
          simp only [List.length_cons, hch_ne0, Bool.false_eq_true, ↓reduceIte]
          prog_enter; prog_pure_n 7
          simp only [wpOps, wpTerm, envGetList]
          rw [mul48_shift_simple (by simp only [List.length_cons] at h48ch; omega)]
          dsimp only [P_dir] at hB9; simp only [hcapPos, ↓reduceIte] at hB9 ⊢
          exact Entails.trans (by dsimp only [K_hdr, List.length_cons]; sep_perm)
            (putStr_scan_miss A ab keyBuf valVecPtr dirPtr bufPtr keyCap (kv :: rest).length nameBytes
              (by omega) hkSliceBnd (fun rets => ⌜rets = []⌝ ∗ |==> postRes) kv rest bufPtr
              (K_hdr ∗ ptsToU64 dirPtr .full (BitVec.ofNat 64 cap) ∗
                ptsToU64 (dirPtr + 8#64) .full bufPtr ∗ ptsToU64 (dirPtr + 16#64) .full (BitVec.ofNat 64 (kv :: rest).length) ∗
                ptsToU64 (dirPtr + 24#64) .full pathPtr ∗ ptsToU64 (dirPtr + 32#64) .full (BitVec.ofNat 64 pathLen) ∗
                ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * (kv :: rest).length)) (48 * (cap - (kv :: rest).length)) ∗
                A.Block bufPtr (48 * cap) ∗ VecU8Tail A.Block keyCap keyBuf .full nameBytes ∗
                RustVecU8Own A.Block valVecPtr .full valBytes ∗ A.Heap physAvail slotsAvail)
              hlook (by omega) h48ch (Entails.trans (by sep_perm) hB9))
    · exact hFalse

end PutStrV5

theorem dir_put_string_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (dirPtr pathPtr keyStringPtr valVecPtr : BitVec 64) (pathLen : Nat)
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes valBytes : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl) (hdirPut : ctx ⊢ CliStoresDirPutCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) :
    AbiCallOk onExit (pl.atomAddr dirPutStringAtom.id) ctx
      (dirPutStringSpec m dirPtr pathPtr keyStringPtr valVecPtr pathLen changed nameBytes valBytes physAvail slotsAvail) := by
  let A := CliAllocIface.ofMallocng m m.mallocStackNeed (Nat.max 64 m.reallocStackNeed) m.freeStackNeed
    (fun pa sa => rust_alloc_in_runtime_ctx m pa sa hpl.runtime hext.runtimeCtx hext.mallocCtx)
    (fun ptr bs o pa sa => rust_realloc_in_runtime_ctx m ptr bs o pa sa hpl.runtime hext.runtimeCtx hext.mallocCtx)
    (fun ptr req pa sa => rust_dealloc_block_in_runtime_ctx m ptr req pa sa hpl.runtime hext.runtimeCtx hext.mallocCtx)
  refine AbiCallOk.conseq
    (spec := unifiedDirPutStringSpec A dirPtr pathPtr keyStringPtr valVecPtr pathLen changed nameBytes valBytes physAvail slotsAvail)
    (by dsimp only [unifiedDirPutStringSpec, dirPutStringSpec, A, CliAllocIface.ofMallocng]
        change 240 + max 64 (max m.mallocStackNeed (max (max 64 m.reallocStackNeed) m.freeStackNeed)) ≤
          240 + max 64 (max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)); omega)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (dir_put_string_gen_ok A dirPtr pathPtr keyStringPtr valVecPtr pathLen changed nameBytes valBytes physAvail slotsAvail hpl hdirPut
      (fun p1 p2 dq1 dq2 bs1 bs2 => hext.runtime.bcmp_ok p1 p2 dq1 dq2 bs1 bs2 hext.runtimeCtx)
      (fun s o pa sa => stores_grow_one_dir_entry_fresh_sym_ok m s o pa sa hpl hctx hext.runtimeCtx hext.mallocCtx)
      (fun s o oc bs pa sa => stores_grow_one_dir_entry_grow_sym_ok m s o oc bs pa sa hpl hctx hext.runtimeCtx hext.mallocCtx))

theorem dir_put_string_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl) (hdirPut : ctx ⊢ CliStoresDirPutCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) :
    ∀ dirPtr pathPtr kPtr vPtr pl_len ch nm v pa sa,
      AbiCallOk onExit (pl.atomAddr dirPutStringAtom.id) ctx
        (dirPutStringSpec m dirPtr pathPtr kPtr vPtr pl_len ch nm v pa sa) :=
  fun dirPtr pathPtr kPtr vPtr pl_len ch nm v pa sa =>
    dir_put_string_atom_ok dirPtr pathPtr kPtr vPtr pl_len ch nm v pa sa hpl hctx hdirPut hext

/-! ## 2. `CsAboveX24` & `Dir::get` Scan-Loop Helpers -/

@[expose] def CsAboveX24 (rb0 rb : MachineRegs) : Prop :=
  CalleeSavedPreserved
    { rb0 with
      x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
      x23 := rb.x23, x24 := rb.x24, x29 := rb.x29, sp := rb.sp } rb

macro "prove_get_cs" : tactic => `(tactic|
  (try dsimp only [CsAboveX24] at *
   repeat cases ‹CalleeSavedPreserved _ _›
   try dsimp only at *
   refine { x19_eq := ?_, x20_eq := ?_, x21_eq := ?_, x22_eq := ?_, x23_eq := ?_, x24_eq := ?_, x25_eq := ?_,
            x26_eq := ?_, x27_eq := ?_, x28_eq := ?_, x29_eq := ?_, sp_eq := ?_, d8_eq := ?_, d9_eq := ?_,
            d10_eq := ?_, d11_eq := ?_, d12_eq := ?_, d13_eq := ?_, d14_eq := ?_, d15_eq := ?_ } <;>
   first | rfl | assumption | exact Eq.trans ‹_› ‹_› | exact Eq.trans ‹_› (Eq.trans ‹_› ‹_›)
         | exact Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› ‹_›)) | simp))

macro "unpack_get_cs" h:ident : tactic => `(tactic|
  (dsimp only [CsAboveX24] at $h:ident;
   rcases $h:ident with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩))

@[expose] def GetLoopRegs (rb0 : MachineRegs) (spFrame sretPtr dirPtr namePtr elemPtr : BitVec 64)
    (remCount nameLen : Nat) (rb : MachineRegs) : Prop :=
  rb.sp = spFrame ∧ rb.x19 = sretPtr ∧ rb.x20 = BitVec.ofNat 64 nameLen ∧ rb.x21 = dirPtr ∧
  rb.x22 = namePtr ∧ rb.x23 = elemPtr + 40#64 ∧ rb.x24 = BitVec.ofNat 64 (48 * remCount) ∧ CsAboveX24 rb0 rb

theorem getLoopRegs_subst {rb0 : MachineRegs} {spFrame sretPtr dirPtr namePtr elemPtr : BitVec 64}
    {remCount nameLen : Nat} {rb : MachineRegs}
    (h : GetLoopRegs rb0 spFrame sretPtr dirPtr namePtr elemPtr remCount nameLen rb) :
    rb =
      { rb with
        sp := spFrame, x19 := sretPtr, x20 := BitVec.ofNat 64 nameLen, x21 := dirPtr,
        x22 := namePtr, x23 := elemPtr + 40#64, x24 := BitVec.ofNat 64 (48 * remCount) } := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, _⟩; cases rb; subst h1 h2 h3 h4 h5 h6 h7; rfl

section GetScanHelpers

set_option maxRecDepth 8192 in
private theorem dirGet_bytes_len : dirGetAtom.bytes.length = 528 := rfl

private theorem dirGet_align : Nat.max dirGetAtom.align 4 % 4 = 0 := rfl

private theorem reaches_conseq_pre {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P P' : SepProp}
    {post : BitVec 64 → SepProp} (hpre : P ⊢ P') (h : Reaches onExit pc P' post) : Reaches onExit pc P post :=
  AtomSep.Reaches.conseq hpre (fun _ => Entails.rfl) h

private theorem reaches_exists_left {α : Sort _} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Φ : α → SepProp} {post : BitVec 64 → SepProp} (h : ∀ x, Reaches onExit pc (Φ x) post) :
    Reaches onExit pc (∃ₛ x, Φ x) post :=
  AtomSep.Reaches.exists_left h

private theorem dirGet_code_noReloc {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {off : Nat} (hcode : ctx ⊢ CodeAtomLoaded dirGetAtom pl)
    (hoff_al : off % 4 = 0) (hoff_le : off + 4 ≤ 528)
    (hnone : AtomSep.ObjLink.relocSiteAt dirGetAtom.relocs off = none) :
    ctx ⊢ ⌜(pl.atomAddr dirGetAtom.id + BitVec.ofNat 64 off).toNat % 4 = 0⌝ ∗
      AtomSep.codeAt (pl.atomAddr dirGetAtom.id + BitVec.ofNat 64 off)
        (Arm64.leBytes32 (Arm64.word32OfBytesLE dirGetAtom.bytes off)) := by
  refine Entails.trans hcode ?_
  apply AtomSep.ObjLink.codeAtomLoaded_word_noReloc
  all_goals first | exact hoff_al | exact (by rw [dirGet_bytes_len]; exact hoff_le) | exact hnone | exact dirGet_align

private theorem dirGet_ctx_with_align {pl : LinkPlacement} {ctx R : SepProp} [SepPersistent ctx]
    {off : Nat} {w : BitVec 32}
    (hcode' : ctx ⊢ ⌜(pl.atomAddr dirGetAtom.id + BitVec.ofNat 64 off).toNat % 4 = 0⌝ ∗
      AtomSep.codeAt (pl.atomAddr dirGetAtom.id + BitVec.ofNat 64 off) (Arm64.leBytes32 w)) :
    ctx ∗ R ⊢ ⌜(pl.atomAddr dirGetAtom.id + BitVec.ofNat 64 off).toNat % 4 = 0⌝ ∗ (ctx ∗ R) := by
  have h1 : ctx ⊢ ⌜(pl.atomAddr dirGetAtom.id + BitVec.ofNat 64 off).toNat % 4 = 0⌝ ∗ ctx := by
    have h2 : ctx ∗ ctx ⊢ ⌜(pl.atomAddr dirGetAtom.id + BitVec.ofNat 64 off).toNat % 4 = 0⌝ ∗ ctx :=
      AtomSep.sepConj_mono (Entails.trans hcode' (AtomSep.sepConj_elim_left _ _)) Entails.rfl
    rwa [← AtomSep.pers_dup ctx] at h2
  exact Entails.trans (AtomSep.sepConj_mono h1 Entails.rfl) (by sep_perm)

private theorem dirGet_step_pure {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {off : Nat} {inst : Instr} {rb rb' : MachineRegs}
    {nextPc : BitVec 64} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded dirGetAtom pl)
    (heval : AtomSep.evalPureInstr? (pl.atomAddr dirGetAtom.id + BitVec.ofNat 64 off) inst rb = some (nextPc, rb'))
    (hcont : Reaches onExit nextPc (ctx ∗ regsOwn rb' ∗ R) post)
    (hoff_al : off % 4 = 0 := by decide) (hoff_le : off + 4 ≤ 528 := by omega)
    (hnone : AtomSep.ObjLink.relocSiteAt dirGetAtom.relocs off = none := by decide)
    (hdec : Arm64.decode (Arm64.word32OfBytesLE dirGetAtom.bytes off) = some inst := by decide)
    (hcpu : AtomSep.instrSupportedBy .baseline inst = true := by rfl) :
    Reaches onExit (pl.atomAddr dirGetAtom.id + BitVec.ofNat 64 off) (ctx ∗ regsOwn rb ∗ R) post := by
  have hcode' := dirGet_code_noReloc hcode hoff_al hoff_le hnone
  refine reaches_conseq_pre (dirGet_ctx_with_align hcode') (AtomSep.Reaches.pure_left fun halign => ?_)
  exact AtomSep.Reaches.step_pure_in_ctx
    (Entails.trans hcode' (AtomSep.sepConj_elim_right _ _)) halign hdec heval hcont hcpu

private theorem decodeMemSizedPure_x64_leBytes64 (v : BitVec 64) :
    AtomSep.decodeMemSizedPure .X64 false (Arm64.leBytes64 v) 0 = v := by
  change (BitVec.extractLsb' 56 8 v ++ BitVec.extractLsb' 48 8 v ++ BitVec.extractLsb' 40 8 v ++ BitVec.extractLsb' 32 8 v) ++
    (BitVec.extractLsb' 24 8 v ++ BitVec.extractLsb' 16 8 v ++ BitVec.extractLsb' 8 8 v ++ BitVec.extractLsb' 0 8 v) = v
  bv_solve

private theorem addSubWithCarry64_sub_z (a b : BitVec 64) :
    (AsmCore.AddWithCarry64 a (~~~b) true).2.z = (a == b) := by
  rw [AtomSep.AddWithCarry64_eq]
  dsimp only [AtomSep.AddWithCarry]
  simp only [↓reduceIte]
  bv_solve

private theorem shiftVal64_lsl0 (v : BitVec 64) : Arm64.shiftVal .W64 v .LSL 0 = v := by
  simp [Arm64.shiftVal]

private theorem evalPure_cmp_x8_x20 (pc : BitVec 64) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.addSubShift .W64 .SUBS .xzr (.gpr 8) (.gpr 20) .LSL 0) rb =
      some (pc + 4#64, { rb with pstate := (AsmCore.AddWithCarry64 rb.x8 (~~~rb.x20) true).2 }) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure, AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState,
    MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.writeReg, MachineRegs.writeReg64,
    MachineRegs.setPState, Arm64.shift64, AtomSep.subPState]
  rw [show rb.readGpr 8 = rb.x8 from rfl, show rb.readGpr 20 = rb.x20 from rfl,
      shiftVal64_lsl0, ← AtomSep.AddWithCarry64_eq]

private theorem evalPure_mov_x1_x22 (pc : BitVec 64) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 22) .LSL 0) rb =
      some (pc + 4#64, { rb with x1 := rb.x22 }) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure, AtomSep.applyOptPState,
    MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.writeReg, MachineRegs.writeReg64, Arm64.shift64]
  rw [show rb.readGpr 22 = rb.x22 from rfl, shiftVal64_lsl0, BitVec.zero_or]
  rfl

private theorem evalPure_mov_x2_x20 (pc : BitVec 64) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.logicalShift .W64 .ORR (.gpr 2) .xzr (.gpr 20) .LSL 0) rb =
      some (pc + 4#64, { rb with x2 := rb.x20 }) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure, AtomSep.applyOptPState,
    MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.writeReg, MachineRegs.writeReg64, Arm64.shift64]
  rw [show rb.readGpr 20 = rb.x20 from rfl, shiftVal64_lsl0, BitVec.zero_or]
  rfl

private theorem evalPure_cbnz_w0 (pc off : BitVec 64) (rb : MachineRegs) (h : (rb.x0.truncate 32 != 0#32) = true) :
    AtomSep.evalPureInstr? pc (.cbz .W32 true (.gpr 0) off) rb = some (pc + off, rb) := by
  dsimp only [AtomSep.evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg32, MachineRegs.readReg64]
  have hne : (BitVec.zeroExtend 64 (rb.x0.truncate 32) == 0#64) = false := by
    simp only [bne_iff_ne, ne_eq] at h
    rw [Bool.eq_false_iff]; intro hz; simp only [beq_iff_eq] at hz; exact h (by bv_omega)
  simp only [show rb.readGpr 0 = rb.x0 from rfl, hne, Bool.bne_true, Bool.not_false, ↓reduceIte]

private theorem evalPure_subs_x24_48 (pc : BitVec 64) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.addSubImm .W64 .SUBS (.gpr 24) (.gpr 24) 48#12 false) rb =
      some (pc + 4#64, { rb with x24 := rb.x24 - 48#64, pstate := (AsmCore.AddWithCarry64 rb.x24 (~~~(48#64)) true).2 }) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState,
    MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.writeReg, MachineRegs.writeReg64,
    MachineRegs.setPState, AtomSep.subPState]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [show rb.readGpr 24 = rb.x24 from rfl, show BitVec.zeroExtend 64 48#12 = 48#64 by decide]
  rfl

private theorem evalPure_add_x23_48 (pc : BitVec 64) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.addSubImm .W64 .ADD (.gpr 23) (.gpr 23) 48#12 false) rb =
      some (pc + 4#64, { rb with x23 := rb.x23 + 48#64 }) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState,
    MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.writeReg, MachineRegs.writeReg64]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [show rb.readGpr 23 = rb.x23 from rfl, show BitVec.zeroExtend 64 48#12 = 48#64 by decide]
  rfl

private theorem dirGet_step_ldur64 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {off : Nat} {rt : Reg} {rnIdx : BitVec 5} {imm : BitVec 64}
    {rb : MachineRegs} {addr val : BitVec 64} {dq : Dfrac} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded dirGetAtom pl)
    (haddr : rb.readReg64 (.gpr rnIdx) + imm = addr)
    (hcont : Reaches onExit (pl.atomAddr dirGetAtom.id + BitVec.ofNat 64 off + 4#64)
      (ctx ∗ regsOwn (rb.writeReg64 rt val) ∗ ptsToU64 addr dq val ∗ R) post)
    (hoff_al : off % 4 = 0 := by decide) (hoff_le : off + 4 ≤ 528 := by omega)
    (hnone : AtomSep.ObjLink.relocSiteAt dirGetAtom.relocs off = none := by decide)
    (hdec : Arm64.decode (Arm64.word32OfBytesLE dirGetAtom.bytes off) =
      some (.ldr .W64 .X64 false rt (.UnscaledOffset (.gpr rnIdx) imm)) := by decide) :
    Reaches onExit (pl.atomAddr dirGetAtom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ ptsToU64 addr dq val ∗ R) post := by
  have hcode' := dirGet_code_noReloc hcode hoff_al hoff_le hnone
  refine reaches_conseq_pre (dirGet_ctx_with_align hcode') (AtomSep.Reaches.pure_left fun halign => ?_)
  change Reaches onExit _ (ctx ∗ regsOwn rb ∗ ptsTo addr dq (Arm64.leBytes64 val) ∗ R) post
  refine AtomSep.Reaches.step_evalMemRead_in_ctx (width := 8)
    (nextPc := pl.atomAddr dirGetAtom.id + BitVec.ofNat 64 off + 4#64) (rb' := rb.writeReg64 rt val)
    (Entails.trans hcode' (AtomSep.sepConj_elim_right _ _)) halign hdec rfl ?_ rfl ?_ hcont
  · dsimp only [AtomSep.evalMemReadAddr?, AtomSep.evalAddrModePure, Arm64.MemWidth.bytes]
    rw [haddr]
  · dsimp only [AtomSep.evalMemReadFinish?, AtomSep.evalAddrModePure, AtomSep.applyAddrWritebackPure,
      MachineRegs.writeReg]
    rw [decodeMemSizedPure_x64_leBytes64]

private theorem dirGet_step_bl_bcmp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {rb : MachineRegs} {cap : Nat} {spec : AbiSpec}
    {post : BitVec 64 → SepProp}
    (hpl : CliStoresPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded dirGetAtom pl)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : spec.stackNeed ≤ cap)
    (hok : AbiCallOk onExit (pl.symAddr "bcmp") ctx spec)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr dirGetAtom.id + 0x6c#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post { rb with x30 := pl.atomAddr dirGetAtom.id + 0x6c#64 } rb' ∗ R) post) :
    Reaches onExit (pl.atomAddr dirGetAtom.id + 0x68#64)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre { rb with x30 := pl.atomAddr dirGetAtom.id + 0x6c#64 } ∗ R) post := by
  have hrel : AtomSep.ObjLink.relocSiteAt dirGetAtom.relocs 0x68 =
      some { offset := 0x68, kind := .call26, target := .sym "bcmp" false, addend := 0 } := rfl
  have hpc6c : pl.atomAddr dirGetAtom.id + 0x68#64 + 4#64 = pl.atomAddr dirGetAtom.id + 0x6c#64 := by bv_omega
  have hct : pl.callTarget dirGetAtom.id 0x68 (.sym "bcmp" false) = pl.symAddr "bcmp" := by
    simp [AtomSep.ObjLink.LinkPlacement.callTarget, hpl.no_veneers dirGetAtom.id 0x68]
  rw [← hpc6c]
  refine AtomSep.ObjLink.step_atom_call26 hcode hrel rfl rfl rfl rfl dirGet_align hsp hcap
    (hct.symm ▸ hok) ?_
  intro rb' hcs
  rw [hpc6c]
  exact hcont rb' hcs

end GetScanHelpers

theorem get_elem_mismatch {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded dirGetAtom pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (spFrame : BitVec 64) (remStack : Nat) (hsp_al : spFrame.toNat % 16 = 0) (dqDir dqName : Dfrac)
    (rb0 rb : MachineRegs) (sretPtr dirPtr namePtr elemPtr : BitVec 64) (remCount : Nat) (k nameBytes : List (BitVec 8))
    (hname63 : nameBytes.length < 2 ^ 63) (hn_bnd : namePtr.toNat + nameBytes.length ≤ 2 ^ 64) (hk_ne : k ≠ nameBytes)
    (hregs : GetLoopRegs rb0 spFrame sretPtr dirPtr namePtr elemPtr remCount nameBytes.length rb) :
    ReachesAt onExit (pl.atomAddr dirGetAtom.id + 0x50#64) (pl.atomAddr dirGetAtom.id + 0x44#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spFrame remStack ∗ RustVecU8Own m.Block elemPtr dqDir k ∗ ptsTo namePtr dqName nameBytes)
      (∃ₛ rb' : MachineRegs, ⌜GetLoopRegs rb0 spFrame sretPtr dirPtr namePtr elemPtr remCount nameBytes.length rb'⌝ ∗
        regsOwn rb' ∗ StackBelow spFrame remStack ∗ RustVecU8Own m.Block elemPtr dqDir k ∗ ptsTo namePtr dqName nameBytes) := by
  unfold ReachesAt
  have _hcs0 := hregs.2.2.2.2.2.2.2
  rw [getLoopRegs_subst hregs]
  let rbS : MachineRegs :=
    { rb with
      sp := spFrame, x19 := sretPtr, x20 := BitVec.ofNat 64 nameBytes.length, x21 := dirPtr,
      x22 := namePtr, x23 := elemPtr + 40#64, x24 := BitVec.ofNat 64 (48 * remCount) }
  change Reaches onExit _ (ctx ∗ regsOwn rbS ∗ StackBelow spFrame remStack ∗
    RustVecU8Own m.Block elemPtr dqDir k ∗ ptsTo namePtr dqName nameBytes) _
  refine reaches_conseq_pre (P' := ∃ₛ kCap : Nat, ∃ₛ kBuf : BitVec 64,
      ⌜elemPtr.toNat + 24 ≤ 2 ^ 64 ∧ k.length ≤ kCap ∧ kCap < 2 ^ 63 ∧ kBuf ≠ 0#64 ∧
        kBuf.toNat + kCap ≤ 2 ^ 64 ∧ kBuf.toNat + k.length ≤ 2 ^ 64⌝ ∗
      ctx ∗ regsOwn rbS ∗ ptsToU64 (elemPtr + 16#64) dqDir (BitVec.ofNat 64 k.length) ∗
      ptsToU64 (elemPtr + 8#64) dqDir kBuf ∗ ptsToU64 elemPtr dqDir (BitVec.ofNat 64 kCap) ∗
      ptsTo kBuf dqDir k ∗ VecU8Tail m.Block kCap kBuf dqDir k ∗
      StackBelow spFrame remStack ∗ ptsTo namePtr dqName nameBytes) ?_ ?_
  · refine Entails.trans (by sep_perm : _ ⊢ RustVecU8Own m.Block elemPtr dqDir k ∗
        (ctx ∗ regsOwn rbS ∗ StackBelow spFrame remStack ∗ ptsTo namePtr dqName nameBytes)) ?_
    refine Entails.trans (AtomSep.sepConj_mono (rustVecU8Own_open_slice m.Block elemPtr dqDir k) Entails.rfl) ?_
    ipm enter as [⟨kCap, kBuf, hkP, h0, h8, h16, hbytes, htail⟩, hrest]
    ipm exit
    simp only [AtomSep.pers_emp, emp_sepConj, AtomSep.sepConj_assoc]
    refine Entails.trans ?_ (AtomSep.sepExists_intro _ kCap)
    refine Entails.trans ?_ (AtomSep.sepExists_intro _ kBuf)
    sep_perm
  refine reaches_exists_left fun kCap => reaches_exists_left fun kBuf =>
    AtomSep.Reaches.pure_left fun ⟨hk24, hkLe, hk63, hkNe0, hkCapBnd, hkSliceBnd⟩ => ?_
  -- 0x50: ldur x8, [x23, #-24]  (elemPtr + 40 - 24 = elemPtr + 16)
  refine dirGet_step_ldur64 hcode (off := 0x50) (rt := .gpr 8) (rnIdx := 23#5) (imm := 0xffffffffffffffe8#64)
    (by dsimp only [rbS, MachineRegs.readReg64, MachineRegs.readGpr]; bv_omega) ?_
  rw [show pl.atomAddr dirGetAtom.id + 0x50#64 + 4#64 = pl.atomAddr dirGetAtom.id + 0x54#64 by bv_omega]
  -- 0x54: cmp x8, x20
  let p58 := (AsmCore.AddWithCarry64 (BitVec.ofNat 64 k.length) (~~~(BitVec.ofNat 64 nameBytes.length)) true).2
  let rb58 : MachineRegs := { rbS with x8 := BitVec.ofNat 64 k.length, pstate := p58 }
  refine dirGet_step_pure hcode (off := 0x54) (inst := .addSubShift .W64 .SUBS .xzr (.gpr 8) (.gpr 20) .LSL 0)
    (nextPc := pl.atomAddr dirGetAtom.id + 0x58#64) (rb' := rb58)
    (by rw [evalPure_cmp_x8_x20, show pl.atomAddr dirGetAtom.id + BitVec.ofNat 64 0x54 + 4#64 = pl.atomAddr dirGetAtom.id + 0x58#64 by bv_omega]; rfl) ?_
  -- 0x58: b.ne -0x14 (0x44)
  refine AtomSep.Reaches.branch_bool (BitVec.ofNat 64 k.length != BitVec.ofNat 64 nameBytes.length) ?_ ?_
  · intro hbne
    have hneq : (BitVec.ofNat 64 k.length == BitVec.ofNat 64 nameBytes.length) = false := by
      simp only [bne_iff_ne, ne_eq] at hbne; exact beq_false_of_ne hbne
    refine dirGet_step_pure hcode (off := 0x58) (inst := .bCond .NE 0xffffffffffffffec#64)
      (nextPc := pl.atomAddr dirGetAtom.id + 0x44#64) (rb' := rb58)
      (by dsimp only [AtomSep.evalPureInstr?, Arm64.ConditionHolds, rb58, p58]
          simp only [addSubWithCarry64_sub_z, hneq, Bool.not_false, ↓reduceIte]
          rw [show pl.atomAddr dirGetAtom.id + BitVec.ofNat 64 0x58 + 0xffffffffffffffec#64 = pl.atomAddr dirGetAtom.id + 0x44#64 by bv_omega]) ?_
    change ReachesAt onExit _ _ _ _
    refine ReachesAt.conseq ?_ Entails.rfl (ReachesAt.refl _ _ _)
    refine Entails.trans ?_ (AtomSep.sepExists_intro _ rb58)
    refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by prove_get_cs⟩ ?_
    sep_rw [rustVecU8Own_close_slice m.Block hk24 hkLe hk63 hkNe0 hkCapBnd]
    exact Entails.trans (by sep_perm : _ ⊢ ctx ∗ _) (AtomSep.sepConj_elim_right _ _)
  · intro hbne
    have heq : (BitVec.ofNat 64 k.length == BitVec.ofNat 64 nameBytes.length) = true := by
      simp only [bne_eq_false_iff_eq] at hbne; exact beq_iff_eq.mpr hbne
    have hlen_eq : k.length = nameBytes.length := (ofNat64_inj (by omega) (by omega)).mp heq
    refine dirGet_step_pure hcode (off := 0x58) (inst := .bCond .NE 0xffffffffffffffec#64)
      (nextPc := pl.atomAddr dirGetAtom.id + 0x5c#64) (rb' := rb58)
      (by dsimp only [AtomSep.evalPureInstr?, Arm64.ConditionHolds, rb58, p58]
          simp only [addSubWithCarry64_sub_z, heq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [show pl.atomAddr dirGetAtom.id + BitVec.ofNat 64 0x58 + 4#64 = pl.atomAddr dirGetAtom.id + 0x5c#64 by bv_omega]) ?_
    -- 0x5c: ldur x0, [x23, #-32]  (elemPtr + 40 - 32 = elemPtr + 8)
    refine reaches_conseq_pre (by sep_perm)
      (dirGet_step_ldur64 hcode (off := 0x5c) (rt := .gpr 0) (rnIdx := 23#5) (imm := 0xffffffffffffffe0#64)
        (rb := rb58) (addr := elemPtr + 8#64) (val := kBuf) (dq := dqDir)
        (R := ptsToU64 (elemPtr + 16#64) dqDir (BitVec.ofNat 64 k.length) ∗
          ptsToU64 elemPtr dqDir (BitVec.ofNat 64 kCap) ∗
          ptsTo kBuf dqDir k ∗ VecU8Tail m.Block kCap kBuf dqDir k ∗
          StackBelow spFrame remStack ∗ ptsTo namePtr dqName nameBytes)
        (by dsimp only [rb58, rbS, MachineRegs.readReg64, MachineRegs.readGpr]; bv_omega) ?_)
    rw [show pl.atomAddr dirGetAtom.id + 0x5c#64 + 4#64 = pl.atomAddr dirGetAtom.id + 0x60#64 by bv_omega]
    -- 0x60: mov x1, x22
    let rb64 : MachineRegs := { rb58 with x0 := kBuf, x1 := namePtr }
    refine dirGet_step_pure hcode (off := 0x60) (inst := .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 22) .LSL 0)
      (nextPc := pl.atomAddr dirGetAtom.id + 0x64#64) (rb' := rb64)
      (by rw [evalPure_mov_x1_x22, show pl.atomAddr dirGetAtom.id + BitVec.ofNat 64 0x60 + 4#64 = pl.atomAddr dirGetAtom.id + 0x64#64 by bv_omega]; rfl) ?_
    -- 0x64: mov x2, x20
    let rb68 : MachineRegs := { rb64 with x2 := BitVec.ofNat 64 nameBytes.length }
    refine dirGet_step_pure hcode (off := 0x64) (inst := .logicalShift .W64 .ORR (.gpr 2) .xzr (.gpr 20) .LSL 0)
      (nextPc := pl.atomAddr dirGetAtom.id + 0x68#64) (rb' := rb68)
      (by rw [evalPure_mov_x2_x20, show pl.atomAddr dirGetAtom.id + BitVec.ofNat 64 0x64 + 4#64 = pl.atomAddr dirGetAtom.id + 0x68#64 by bv_omega]) ?_
    -- 0x68: bl bcmp
    have hbcmp_pre : (BitVec.ofNat 64 nameBytes.length).toNat = k.length ∧ k.length = nameBytes.length ∧
        kBuf.toNat + k.length ≤ 2 ^ 64 ∧ namePtr.toNat + nameBytes.length ≤ 2 ^ 64 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact ⟨hlen_eq.symm, hlen_eq, hkSliceBnd, hn_bnd⟩
    refine reaches_conseq_pre ?_
      (dirGet_step_bl_bcmp (rb := rb68) (cap := remStack)
        (R := ptsToU64 (elemPtr + 8#64) dqDir kBuf ∗
          ptsToU64 (elemPtr + 16#64) dqDir (BitVec.ofNat 64 k.length) ∗
          ptsToU64 elemPtr dqDir (BitVec.ofNat 64 kCap) ∗
          VecU8Tail m.Block kCap kBuf dqDir k)
        hpl hcode hsp_al (by simp [bcmpSpec])
        (hext.runtime.bcmp_ok kBuf namePtr dqDir dqName k nameBytes hext.runtimeCtx) ?_)
    · dsimp only [bcmpSpec]
      refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl
        (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono
          (pure_sepConj_intro_left ⟨rfl, rfl, hbcmp_pre.1, hbcmp_pre.2.1, hbcmp_pre.2.2.1, hbcmp_pre.2.2.2⟩ Entails.rfl) Entails.rfl))))
      sep_perm
    · intro rb1 hcs1
      dsimp only [bcmpSpec]
      refine reaches_conseq_pre (by simp only [AtomSep.sepConj_assoc]; exact Entails.rfl)
        (reaches_pure_4th fun hiff => ?_)
      -- 0x6c: cbnz w0, -0x28 (0x44)
      refine AtomSep.Reaches.branch_bool (rb1.x0.truncate 32 != 0#32) ?_ ?_
      · intro hcbnz
        refine dirGet_step_pure hcode (off := 0x6c) (inst := .cbz .W32 true (.gpr 0) 0xffffffffffffffd8#64)
          (nextPc := pl.atomAddr dirGetAtom.id + 0x44#64) (rb' := rb1)
          (by rw [evalPure_cbnz_w0 _ _ _ hcbnz,
                show pl.atomAddr dirGetAtom.id + BitVec.ofNat 64 0x6c + 0xffffffffffffffd8#64 = pl.atomAddr dirGetAtom.id + 0x44#64 by bv_omega]) ?_
        change ReachesAt onExit _ _ _ _
        refine ReachesAt.conseq ?_ Entails.rfl (ReachesAt.refl _ _ _)
        refine Entails.trans ?_ (AtomSep.sepExists_intro _ rb1)
        refine pure_sepConj_intro_left ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by prove_get_cs⟩ ?_
        · exact hcs1.sp_eq
        · exact hcs1.x19_eq
        · exact hcs1.x20_eq
        · exact hcs1.x21_eq
        · exact hcs1.x22_eq
        · exact hcs1.x23_eq
        · exact hcs1.x24_eq
        · sep_rw [rustVecU8Own_close_slice m.Block hk24 hkLe hk63 hkNe0 hkCapBnd]
          exact Entails.trans (by sep_perm : _ ⊢ ctx ∗ _) (AtomSep.sepConj_elim_right _ _)
      · intro hcbnz
        exfalso; simp only [bne_eq_false_iff_eq] at hcbnz; exact hk_ne (hiff.mp hcbnz)

theorem get_scan_miss {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded dirGetAtom pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (spFrame : BitVec 64) (remStack : Nat) (hsp_al : spFrame.toNat % 16 = 0) (dqDir dqName : Dfrac)
    (rb0 : MachineRegs) (sretPtr dirPtr namePtr : BitVec 64) (nameBytes : List (BitVec 8))
    (hname63 : nameBytes.length < 2 ^ 63) (hn_bnd : namePtr.toNat + nameBytes.length ≤ 2 ^ 64) :
    ∀ (kv : List (BitVec 8) × List (BitVec 8)) (rest : List (List (BitVec 8) × List (BitVec 8))) (elemPtr : BitVec 64) (rb : MachineRegs),
      dirLookup (kv :: rest) nameBytes = none → elemPtr.toNat + 48 * (kv :: rest).length ≤ 2 ^ 64 → 48 * (kv :: rest).length < 2 ^ 63 →
      GetLoopRegs rb0 spFrame sretPtr dirPtr namePtr elemPtr (kv :: rest).length nameBytes.length rb →
      ReachesAt onExit (pl.atomAddr dirGetAtom.id + 0x50#64) (pl.atomAddr dirGetAtom.id + 0xa4#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spFrame remStack ∗ DirEntrySliceOwn m.Block elemPtr dqDir (kv :: rest) ∗ ptsTo namePtr dqName nameBytes)
        (∃ₛ rb' : MachineRegs, ⌜rb'.sp = spFrame ∧ rb'.x19 = sretPtr ∧ rb'.x20 = BitVec.ofNat 64 nameBytes.length ∧
            rb'.x21 = dirPtr ∧ rb'.x22 = namePtr ∧ CsAboveX24 rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow spFrame remStack ∗ DirEntrySliceOwn m.Block elemPtr dqDir (kv :: rest) ∗ ptsTo namePtr dqName nameBytes) := by
  intro (k, v) rest
  induction rest generalizing k v with
  | nil =>
    intro elemPtr rb hlook _hbnd _hlen63 hregs
    unfold ReachesAt; dsimp only [dirLookup] at hlook
    sep_rw [Entails.of_eq (dirEntrySliceOwn_cons m.Block elemPtr dqDir k v [])]
    have hk_ne : k ≠ nameBytes := fun h => by simp [h] at hlook
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (get_elem_mismatch hpl hcode hext spFrame remStack hsp_al dqDir dqName rb0 rb sretPtr dirPtr namePtr elemPtr
        1 k nameBytes hname63 hn_bnd hk_ne hregs) ?_
    refine reaches_conseq_pre (P' := ∃ₛ rb1 : MachineRegs,
        ⌜GetLoopRegs rb0 spFrame sretPtr dirPtr namePtr elemPtr 1 nameBytes.length rb1⌝ ∗
        ctx ∗ regsOwn rb1 ∗ StackBelow spFrame remStack ∗
        DirEntrySliceOwn m.Block elemPtr dqDir [(k, v)] ∗ ptsTo namePtr dqName nameBytes) ?_ ?_
    · ipm enter as [⟨rb1, h1P, hreg1, hstk, hk, hname⟩, hv, hnil]
      ipm exit
      simp only [AtomSep.pers_emp, emp_sepConj, AtomSep.sepConj_assoc]
      refine Entails.trans ?_ (AtomSep.sepExists_intro _ rb1)
      rw [dirEntrySliceOwn_cons]
      sep_perm
    refine reaches_exists_left fun rb1 => AtomSep.Reaches.pure_left fun hregs1 => ?_
    have _hcs1 := hregs1.2.2.2.2.2.2.2
    rw [getLoopRegs_subst hregs1]
    let rbS1 : MachineRegs :=
      { rb1 with sp := spFrame, x19 := sretPtr, x20 := BitVec.ofNat 64 nameBytes.length, x21 := dirPtr,
                 x22 := namePtr, x23 := elemPtr + 40#64, x24 := 48#64 }
    let rb48 : MachineRegs :=
      { rbS1 with x24 := 0#64, pstate := (AsmCore.AddWithCarry64 48#64 (~~~(48#64)) true).2 }
    let rb4c : MachineRegs := { rb48 with x23 := elemPtr + 88#64 }
    -- 0x44: subs x24, x24, #48
    refine dirGet_step_pure hcode (off := 0x44) (inst := .addSubImm .W64 .SUBS (.gpr 24) (.gpr 24) 48#12 false)
      (nextPc := pl.atomAddr dirGetAtom.id + 0x48#64) (rb' := rb48)
      (by rw [evalPure_subs_x24_48, show pl.atomAddr dirGetAtom.id + BitVec.ofNat 64 0x44 + 4#64 = pl.atomAddr dirGetAtom.id + 0x48#64 by bv_omega]
          dsimp only [rb48, rbS1]; rw [show BitVec.ofNat 64 (48 * 1) = 48#64 by decide, show (48#64 - 48#64 : BitVec 64) = 0#64 by decide]) ?_
    -- 0x48: add x23, x23, #48
    refine dirGet_step_pure hcode (off := 0x48) (inst := .addSubImm .W64 .ADD (.gpr 23) (.gpr 23) 48#12 false)
      (nextPc := pl.atomAddr dirGetAtom.id + 0x4c#64) (rb' := rb4c)
      (by rw [evalPure_add_x23_48, show pl.atomAddr dirGetAtom.id + BitVec.ofNat 64 0x48 + 4#64 = pl.atomAddr dirGetAtom.id + 0x4c#64 by bv_omega]
          dsimp only [rb4c, rb48, rbS1]; rw [show (elemPtr + 40#64 + 48#64 : BitVec 64) = elemPtr + 88#64 by bv_omega]) ?_
    -- 0x4c: b.eq +0x58 (0xa4)
    refine dirGet_step_pure hcode (off := 0x4c) (inst := .bCond .EQ 0x58#64)
      (nextPc := pl.atomAddr dirGetAtom.id + 0xa4#64) (rb' := rb4c)
      (by dsimp only [AtomSep.evalPureInstr?, Arm64.ConditionHolds, rb4c, rb48]
          simp only [addSubWithCarry64_sub_z, beq_self_eq_true, ↓reduceIte]
          rw [show pl.atomAddr dirGetAtom.id + BitVec.ofNat 64 0x4c + 0x58#64 = pl.atomAddr dirGetAtom.id + 0xa4#64 by bv_omega]) ?_
    change ReachesAt onExit _ _ _ _
    refine ReachesAt.conseq ?_ Entails.rfl (ReachesAt.refl _ _ _)
    refine Entails.trans ?_ (AtomSep.sepExists_intro _ rb4c)
    refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, by prove_get_cs⟩ ?_
    exact Entails.trans (by sep_perm : _ ⊢ ctx ∗ _) (AtomSep.sepConj_elim_right _ _)
  | cons kv2 rest2 ih =>
    rcases kv2 with ⟨k2, v2⟩
    intro elemPtr rb hlook hbnd hlen63 hregs
    unfold ReachesAt
    rw [show dirLookup ((k, v) :: (k2, v2) :: rest2) nameBytes =
      if k = nameBytes then some v else dirLookup ((k2, v2) :: rest2) nameBytes from rfl] at hlook
    sep_rw [Entails.of_eq (dirEntrySliceOwn_cons m.Block elemPtr dqDir k v ((k2, v2) :: rest2))]
    have hk_ne : k ≠ nameBytes := fun h => by simp [h] at hlook
    simp only [hk_ne, ↓reduceIte] at hlook
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (get_elem_mismatch hpl hcode hext spFrame remStack hsp_al dqDir dqName rb0 rb sretPtr dirPtr namePtr elemPtr
        ((k, v) :: (k2, v2) :: rest2).length k nameBytes hname63 hn_bnd hk_ne hregs) ?_
    refine reaches_conseq_pre (P' := ∃ₛ rb1 : MachineRegs,
        ⌜GetLoopRegs rb0 spFrame sretPtr dirPtr namePtr elemPtr ((k, v) :: (k2, v2) :: rest2).length nameBytes.length rb1⌝ ∗
        ctx ∗ regsOwn rb1 ∗ StackBelow spFrame remStack ∗
        RustVecU8Own m.Block elemPtr dqDir k ∗ RustVecU8Own m.Block (elemPtr + 24#64) dqDir v ∗
        DirEntrySliceOwn m.Block (elemPtr + 48#64) dqDir ((k2, v2) :: rest2) ∗ ptsTo namePtr dqName nameBytes) ?_ ?_
    · ipm enter as [⟨rb1, h1P, hreg1, hstk, hk, hname⟩, hv, hrest]
      ipm exit
      simp only [AtomSep.pers_emp, emp_sepConj, AtomSep.sepConj_assoc]
      exact Entails.trans (by sep_perm) (AtomSep.sepExists_intro _ rb1)
    refine reaches_exists_left fun rb1 => AtomSep.Reaches.pure_left fun hregs1 => ?_
    have _hcs1 := hregs1.2.2.2.2.2.2.2
    rw [getLoopRegs_subst hregs1]
    have hneq48 : (BitVec.ofNat 64 (48 * ((k, v) :: (k2, v2) :: rest2).length) == 48#64) = false := by
      rw [Bool.eq_false_iff]; intro hbeq
      simp only [List.length_cons] at hlen63 hbeq
      have := (ofNat64_inj (a := 48 * (rest2.length + 1 + 1)) (b := 48) (by omega) (by decide)).mp hbeq
      omega
    have hsub := sub48_ofNat64 (n := ((k, v) :: (k2, v2) :: rest2).length) (by simp) (by omega)
    let remBv := BitVec.ofNat 64 (48 * ((k, v) :: (k2, v2) :: rest2).length)
    let rbS1 : MachineRegs :=
      { rb1 with sp := spFrame, x19 := sretPtr, x20 := BitVec.ofNat 64 nameBytes.length, x21 := dirPtr,
                 x22 := namePtr, x23 := elemPtr + 40#64, x24 := remBv }
    let rb48 : MachineRegs :=
      { rbS1 with x24 := remBv - 48#64, pstate := (AsmCore.AddWithCarry64 remBv (~~~(48#64)) true).2 }
    let rbNext : MachineRegs := { rb48 with x23 := (elemPtr + 48#64) + 40#64 }
    -- 0x44: subs x24, x24, #48
    refine dirGet_step_pure hcode (off := 0x44) (inst := .addSubImm .W64 .SUBS (.gpr 24) (.gpr 24) 48#12 false)
      (nextPc := pl.atomAddr dirGetAtom.id + 0x48#64) (rb' := rb48)
      (by rw [evalPure_subs_x24_48, show pl.atomAddr dirGetAtom.id + BitVec.ofNat 64 0x44 + 4#64 = pl.atomAddr dirGetAtom.id + 0x48#64 by bv_omega]) ?_
    -- 0x48: add x23, x23, #48
    refine dirGet_step_pure hcode (off := 0x48) (inst := .addSubImm .W64 .ADD (.gpr 23) (.gpr 23) 48#12 false)
      (nextPc := pl.atomAddr dirGetAtom.id + 0x4c#64) (rb' := rbNext)
      (by rw [evalPure_add_x23_48, show pl.atomAddr dirGetAtom.id + BitVec.ofNat 64 0x48 + 4#64 = pl.atomAddr dirGetAtom.id + 0x4c#64 by bv_omega]
          dsimp only [rbNext, rb48, rbS1]; rw [show (elemPtr + 40#64 + 48#64 : BitVec 64) = elemPtr + 48#64 + 40#64 by bv_omega]) ?_
    -- 0x4c: b.eq +0x58 (not taken since remCount ≥ 2)
    refine dirGet_step_pure hcode (off := 0x4c) (inst := .bCond .EQ 0x58#64)
      (nextPc := pl.atomAddr dirGetAtom.id + 0x50#64) (rb' := rbNext)
      (by dsimp only [AtomSep.evalPureInstr?, Arm64.ConditionHolds, rbNext, rb48, remBv]
          simp only [addSubWithCarry64_sub_z, hneq48, Bool.false_eq_true, ↓reduceIte]
          rw [show pl.atomAddr dirGetAtom.id + BitVec.ofNat 64 0x4c + 4#64 = pl.atomAddr dirGetAtom.id + 0x50#64 by bv_omega]) ?_
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (ih k2 v2 (elemPtr + 48#64) rbNext hlook (next_entry_bnd hbnd)
        (by simp only [List.length_cons] at hlen63 ⊢; omega)
        ⟨rfl, rfl, rfl, rfl, rfl, rfl,
          by dsimp only [rbNext, rb48, remBv]; simpa [List.length_cons] using hsub,
          by prove_get_cs⟩) ?_
    change ReachesAt onExit _ _ _ _
    refine ReachesAt.conseq ?_ Entails.rfl (ReachesAt.refl _ _ _)
    ipm enter as [⟨rb', hP', hreg', hstk, hrest, hname⟩, hctx', hk, hv]
    ipm exit
    simp only [AtomSep.pers_emp, emp_sepConj, AtomSep.sepConj_assoc]
    refine Entails.trans ?_ (AtomSep.sepExists_intro _ rb')
    rw [dirEntrySliceOwn_cons m.Block elemPtr dqDir k v ((k2, v2) :: rest2)]
    exact Entails.trans (by sep_perm : _ ⊢ ctx ∗ _) (AtomSep.sepConj_elim_right _ _)

end LibsignalBinary.Proofs.Cli.StoresDir2
