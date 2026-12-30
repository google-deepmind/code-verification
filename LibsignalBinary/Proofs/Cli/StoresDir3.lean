/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.StoresDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDir1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDir2 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Runtime.AllocShims
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5DirPutStrDecomp
import GeneratedLean.VDec.CliV5DirGetDecomp
import LibsignalBinary.Proofs.Common.FastSep

/-! # `libsignal_cli::stores::Dir::put::<&str>` & `Dir::get` Hit (`Cli.StoresDir3`)
Contracts `dir_put_str_ok` and `dir_get_hit_ok` in [LibsignalBinary](../../../README.md). -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.StoresDir3

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk Dfrac MachineRegs SepProp SepPersistent Entails emp ptsTo ptsToU64 ptsToUninit
  ptsTo_nil ptsToUninit_zero ptsToUninit_add sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyAtom memcpyUninitSpec memcpy_uninit_sym_ok)
open VerifiedLibraries.RustStd (rustNoAllocShimSym rustAllocSym rustDeallocSym rustNoAllocShimSpec rdlAllocSpec)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (unifiedRdlAllocSpec unifiedRdlDeallocNoRefundSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.Defs (bcmpSpec)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
  rust_realloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (resultOkNeg2Word ResultNeg2AnyErrOwn RustVecU8Own ProtoSessionData)
open LibsignalBinary.Proofs.Cli.AutoCliEngine (CliAllocIface)
open LibsignalBinary.Proofs.Cli.ParseDefs (growOneDirEntrySym)
open LibsignalBinary.Proofs.Cli.ParseAlloc (rawVecGrowOneCap ptsToU64_pair_eq
  unifiedRawVecGrowOneFreshSpec unifiedRawVecGrowOneGrowSpec)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (optAllocPhysCost optAllocSlotsCost)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (DirEntrySliceOwn DirOwn ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.StoresDefs (dirLookup dirUpsert dirGetHitSpec dirPutStrSpec)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresPlacement CliStoresCodeCtxPart1 CliStoresDirPutCtx CliStoresLoadedCtx CliStoresExtDeps)
open LibsignalBinary.Proofs.Cli.StoresDir1 (dirUpsert_eq_append_of_lookup_none dirUpsert_length_of_lookup_some
  VecU8Tail rustVecU8Own_open_slice rustVecU8Own_close_slice
  ptsToUninit_48_split fold_dirOwn_nonempty dirEntrySliceOwn_cons dirEntrySliceOwn_append
  DirEntryBufsOwn dirEntryHdrBytes dirEntryHdrBytes_len dirEntrySliceOwn_to_hdrs dirEntrySliceOwn_of_hdrs
  next_entry_bnd max_malloc_req_lt_pow63
  stores_grow_one_dir_entry_fresh_sym_ok stores_grow_one_dir_entry_grow_sym_ok
  ofNat64_inj sub48_ofNat64 madd48_eq add1_ofNat64)
open LibsignalBinary.Proofs.Cli.StoresDir2 (leBytes128_word128_pair mul48_shift_simple dirGetAtom)
open LibsignalBinary.Generated.Cli (rINvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_3Dir3putReEB7Atom)
open ProofLib.V4 (SymId CallConvId Val V4CallSpec wpBlockTerm wpFnTerm wpOps wpTerm)
open ProofLib.Arm64.V4 (Arm64Loc Arm64EnvCtx Arm64CallCfg arm64V4Arch aapcs64CallConv FrameChunksAbLayout)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg wpProgCall wpProgCall_unfold)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall_gpr fnSpecAt_of_abiCallOk_gpr aapcs64GprVals
  wpProgOps_call_ext_gpr0 wpProgOps_call_ext_gpr1 wpProgOps_call_ext_gpr0_bupd
  wpProgTerm_tailCall_ext_gpr0 wpProgTerm_tailCall_ext_gpr0_bupd)
open GeneratedLean.VDec.CliV5DirPutStrDecomp (cliDirPutStr_l2 cliDirPutStr_cc cliDirPutStr_ccTable
  cliDirPutStr_hints cliDirPutStr_lowerSoundWith)
open GeneratedLean.VDec.CliV5DirGetDecomp (cliDirGet_l2 cliDirGet_cc cliDirGet_ccTable
  cliDirGet_hints cliDirGet_lowerSoundWith)
open scoped LibsignalBinary.Proofs.Common.FastSep

abbrev dirPutStrAtom := rINvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_3Dir3putReEB7Atom

@[expose] def unifiedDirPutStrSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : CliAllocIface onExit pl ctx)
    (dirPtr pathPtr keyPtr valVecPtr : BitVec 64) (pathLen : Nat) (dqKey : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes valBytes : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 224 + Nat.max 64 (Nat.max A.allocStackNeed (Nat.max A.reallocStackNeed A.freeStackNeed))
  pre := fun rb =>
    let growReq := 48 * rawVecGrowOneCap changed.length
    let keyCost := A.optAllocPhys nameBytes.length
    let keySlots := A.optAllocSlots nameBytes.length
    ⌜rb.x0 = dirPtr ∧ rb.x1 = keyPtr ∧ rb.x2 = BitVec.ofNat 64 nameBytes.length ∧
      rb.x3 = valVecPtr ∧ keyPtr.toNat + nameBytes.length ≤ 2 ^ 64 ∧
      nameBytes.length ≤ A.maxReq ∧ growReq ≤ A.maxReq ∧
      keyCost + Nat.max (A.allocPhys 192) (A.reallocPhys growReq) ≤ physAvail ∧
      keySlots + Nat.max (A.allocSlots 192) (A.reallocSlots growReq) ≤ slotsAvail⌝ ∗
    DirOwn A.Block dirPtr pathPtr pathLen .full changed ∗
    ptsTo keyPtr dqKey nameBytes ∗
    RustVecU8Own A.Block valVecPtr .full valBytes ∗
    A.Heap physAvail slotsAvail
  post := fun _ _ =>
    let growReq := 48 * rawVecGrowOneCap changed.length
    let keyCost := A.optAllocPhys nameBytes.length
    let keySlots := A.optAllocSlots nameBytes.length
    DirOwn A.Block dirPtr pathPtr pathLen .full (dirUpsert changed nameBytes valBytes) ∗
    ptsTo keyPtr dqKey nameBytes ∗
    ptsToUninit valVecPtr 24 ∗
    A.Heap (physAvail - (keyCost + Nat.max (A.allocPhys 192) (A.reallocPhys growReq)))
      (slotsAvail - (keySlots + Nat.max (A.allocSlots 192) (A.reallocSlots growReq)))

/-! ## Shared V5 Helpers -/

private abbrev regsOfGprList : List (BitVec 64) → MachineRegs
  | [] => default
  | [x0] => { (default : MachineRegs) with x0 }
  | [x0, x1] => { (default : MachineRegs) with x0, x1 }
  | [x0, x1, x2] => { (default : MachineRegs) with x0, x1, x2 }
  | [x0, x1, x2, x3] => { (default : MachineRegs) with x0, x1, x2, x3 }
  | _ => default

private abbrev abiGprPre (abi : AbiSpec) (xs : List (BitVec 64)) : SepProp :=
  abi.pre (regsOfGprList xs)

private abbrev abiGprPost (abi : AbiSpec) (xs rs : List (BitVec 64)) : SepProp :=
  abi.post (regsOfGprList xs) (regsOfGprList rs)

private abbrev abiToV4Gpr (ccId nArgs nRets : Nat) (abi : AbiSpec) : V4CallSpec SepProp :=
  mkV4GprSpec ccId nArgs nRets (abiGprPre abi) (abiGprPost abi)

private theorem ctx_entails_emp {ctx : SepProp} [SepPersistent ctx] : ctx ⊢ emp := by
  sep_cancel

private theorem ctx_entails_no_veneers {ctx : SepProp} [SepPersistent ctx]
    {atom : AtomSep.ObjLink.CodeAtom} {pl : LinkPlacement}
    (hno : ∀ off, pl.veneerAt atom.id off = none) : ctx ⊢ AtomVeneersLoaded atom pl :=
  Entails.trans ctx_entails_emp (atomVeneersLoaded_of_noVeneers hno)

private def symAddrOfHints (hints : ProofLib.Arm64.V4.Arm64AtomHints) (pl : LinkPlacement)
    (entry : BitVec 64) (s : SymId) : BitVec 64 :=
  match hints.callees.find? (·.sym == s) with
  | some d => pl.resolveTarget d.target d.addend
  | none =>
    match hints.syms.find? (·.sym == s) with
    | some d => pl.resolveTarget d.target d.addend
    | none =>
      match hints.dataRefs.find? (·.sym == s) with
      | some d => pl.resolveTarget d.target d.addend
      | none => entry

private theorem open_dirOwn {block : BitVec 64 → Nat → SepProp} {dirPtr pathPtr : BitVec 64} {pathLen : Nat} {dq : Dfrac}
    {changed : List (List (BitVec 8) × List (BitVec 8))} {R Q : SepProp}
    (h : ∀ (cap : Nat) (bufPtr : BitVec 64),
      dirPtr.toNat + 40 ≤ 2 ^ 64 → changed.length ≤ cap → cap < 2 ^ 63 → 48 * cap < 2 ^ 63 →
      bufPtr ≠ 0#64 → bufPtr.toNat % 8 = 0 → bufPtr.toNat + 48 * cap ≤ 2 ^ 64 →
      ((ptsToU64 dirPtr dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (dirPtr + 8#64) dq bufPtr ∗
        ptsToU64 (dirPtr + 16#64) dq (BitVec.ofNat 64 changed.length) ∗ ptsToU64 (dirPtr + 24#64) dq pathPtr ∗
        ptsToU64 (dirPtr + 32#64) dq (BitVec.ofNat 64 pathLen) ∗
        (if cap = 0 then emp else DirEntrySliceOwn block bufPtr dq changed ∗
          (if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * changed.length)) (48 * (cap - changed.length)) ∗ block bufPtr (48 * cap) else emp))) ∗ R) ⊢ Q) :
    (DirOwn block dirPtr pathPtr pathLen dq changed ∗ R) ⊢ Q := by
  unfold DirOwn; v5_ipm_unpack; rename_i cap
  rw [AtomSep.sepConj_assoc]; apply pure_sepConj_elim_left; intro hp
  exact h cap _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2

private theorem open_vec_slice {block : BitVec 64 → Nat → SepProp} {hdrPtr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} {R Q : SepProp}
    (h : ∀ (cap : Nat) (bufPtr : BitVec 64),
      hdrPtr.toNat + 24 ≤ 2 ^ 64 → bs.length ≤ cap → cap < 2 ^ 63 → bufPtr ≠ 0#64 →
      bufPtr.toNat + cap ≤ 2 ^ 64 → bufPtr.toNat + bs.length ≤ 2 ^ 64 →
      ((ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
        ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗ ptsTo bufPtr dq bs ∗
        VecU8Tail block cap bufPtr dq bs) ∗ R) ⊢ Q) :
    (RustVecU8Own block hdrPtr dq bs ∗ R) ⊢ Q := by
  refine Entails.trans (AtomSep.sepConj_mono (rustVecU8Own_open_slice block hdrPtr dq bs) Entails.rfl) ?_
  v5_ipm_unpack; rename_i cap
  rw [AtomSep.sepConj_assoc]; apply pure_sepConj_elim_left; intro hp
  exact h cap _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2

private theorem ptsToUninit_32_split (p : BitVec 64) :
    ptsToUninit p 32 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
      ptsToUninit (p + 24#64) 8) := by
  have h1 := ptsToUninit_add (addr := p) (m := 8) (n := 24) (by decide)
  have h2 := ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 16) (by decide)
  have h3 := ptsToUninit_add (addr := p + 16#64) (m := 8) (n := 8) (by decide)
  change ptsToUninit p (8 + 24) = _
  rw [h1, show p + BitVec.ofNat 64 8 = p + 8#64 from rfl]
  rw [show (24 : Nat) = 8 + 16 from rfl, h2, show (p + 8#64) + BitVec.ofNat 64 8 = p + 16#64 by bv_omega]
  rw [show (16 : Nat) = 8 + 8 from rfl, h3, show (p + 16#64) + BitVec.ofNat 64 8 = p + 24#64 by bv_omega]

private theorem ptsToU64_pair_w128 (p a b : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) =
      ptsTo p .full (Val.encodeLE .w128 (.v128 (b ++ a))) := by
  rw [ptsToU64_pair_eq, ProofLib.V4.L2.encodeLE_w128_append]; rfl

private theorem vec_hdr24_to_uninit (p : BitVec 64) (w : BitVec 128) (c : BitVec 64) :
    (ptsTo p .full (Val.encodeLE .w128 (.v128 w)) ∗ ptsToU64 (p + 16#64) .full c) ⊢
      |==> ptsToUninit p 24 := by
  have h1 : ptsTo p .full (Val.encodeLE .w128 (.v128 w)) ⊢ |==> ptsToUninit p 16 :=
    AtomSep.IPM.ptsToU128_to_uninit p w
  have h2 : ptsToU64 (p + 16#64) .full c ⊢ |==> ptsToUninit (p + 16#64) 8 :=
    AtomSep.IPM.ptsToU64_to_uninit (p + 16#64) c
  refine Entails.trans (AtomSep.sepConj_mono h1 h2) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
  refine Entails.trans (AtomSep.bupd_mono (AtomSep.bupd_frame_l _ _)) ?_
  rw [AtomSep.bupd_trans]
  refine AtomSep.bupd_mono ?_
  have ha := ptsToUninit_add (addr := p) (m := 16) (n := 8) (by decide)
  change _ ⊢ ptsToUninit p (16 + 8)
  rw [ha, show p + BitVec.ofNat 64 16 = p + 16#64 from rfl]
  exact Entails.rfl

private theorem vec_tail_to_uninit (block : BitVec 64 → Nat → SepProp) {cap : Nat} {bufPtr : BitVec 64}
    {bs : List (BitVec 8)} (hcap : cap ≠ 0) (hle : bs.length ≤ cap) (hbnd : cap ≤ 2 ^ 64) :
    (ptsTo bufPtr .full bs ∗ VecU8Tail block cap bufPtr .full bs) ⊢
      |==> (ptsToUninit bufPtr cap ∗ block bufPtr cap) := by
  unfold VecU8Tail; simp only [hcap, ↓reduceIte]
  refine Entails.trans (by sep_perm : _ ⊢ (ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ∗ block bufPtr cap) ?_
  refine Entails.trans (AtomSep.sepConj_mono (AtomSep.IPM.ptsTo_reclaim_vec_prefix hle hbnd) Entails.rfl) ?_
  exact AtomSep.bupd_frame_r _ _

private theorem ptsToUninit_48_slot_split (p : BitVec 64) :
    ptsToUninit p 48 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
      ptsToUninit (p + 24#64) 16 ∗ ptsToUninit (p + 40#64) 8) := by
  have h1 := ptsToUninit_add (addr := p) (m := 8) (n := 40) (by decide)
  have h2 := ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 32) (by decide)
  have h3 := ptsToUninit_add (addr := p + 16#64) (m := 8) (n := 24) (by decide)
  have h4 := ptsToUninit_add (addr := p + 24#64) (m := 16) (n := 8) (by decide)
  change ptsToUninit p (8 + 40) = _
  rw [h1, show p + BitVec.ofNat 64 8 = p + 8#64 from rfl]
  rw [show (40 : Nat) = 8 + 32 from rfl, h2, show (p + 8#64) + BitVec.ofNat 64 8 = p + 16#64 by bv_omega]
  rw [show (32 : Nat) = 8 + 24 from rfl, h3, show (p + 16#64) + BitVec.ofNat 64 8 = p + 24#64 by bv_omega]
  rw [show (24 : Nat) = 16 + 8 from rfl, h4, show (p + 24#64) + BitVec.ofNat 64 16 = p + 40#64 by bv_omega]

section
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]

/-! ## 1. `Dir::put::<&str>` (`dir_put_str_ok`, V5) -/

private abbrev dirPutStrSymAddr (pl : LinkPlacement) : SymId → BitVec 64 :=
  symAddrOfHints cliDirPutStr_hints pl (pl.atomAddr dirPutStrAtom.id)

private abbrev dirPutStrMaxCalleeStack (A : CliAllocIface onExit pl ctx) : Nat :=
  144 + max 64 (max A.allocStackNeed (max A.reallocStackNeed A.freeStackNeed))

private abbrev dirPutStrStackOf (A : CliAllocIface onExit pl ctx) : SymId → Nat
  | 1 => A.allocStackNeed
  | 4 => A.freeStackNeed
  | 5 => dirPutStrMaxCalleeStack A
  | 99 => 80 + dirPutStrMaxCalleeStack A
  | _ => 0

private def dirPutStrExt (A : CliAllocIface onExit pl ctx) : Arm64EnvCtx where
  symAddr := dirPutStrSymAddr pl
  callConvs := cliDirPutStr_ccTable
  callsInd := fun _ _ _ => False
  calls s cId sp :=
    (s = 0 ∧ cId = 1 ∧ sp = abiToV4Gpr 1 0 0 rustNoAllocShimSpec) ∨
    (s = 1 ∧ cId = 2 ∧ ∃ pa sa, sp = abiToV4Gpr 2 2 1 (unifiedRdlAllocSpec A.Heap A.Block A.maxReq A.allocPhys A.allocSlots pa sa A.allocStackNeed)) ∨
    (s = 2 ∧ cId = 3 ∧ ∃ dq srcBs, sp = abiToV4Gpr 3 3 1 (memcpyUninitSpec dq srcBs)) ∨
    (s = 3 ∧ cId = 3 ∧ ∃ p1 p2 dq1 dq2 bs1 bs2, sp = abiToV4Gpr 3 3 1 (bcmpSpec p1 p2 dq1 dq2 bs1 bs2)) ∨
    (s = 4 ∧ cId = 4 ∧ ∃ ptr req pa sa, sp = abiToV4Gpr 4 3 0 (unifiedRdlDeallocNoRefundSpec A.Heap A.Block ptr req pa sa A.freeStackNeed)) ∨
    (s = 5 ∧ cId = 5 ∧ ∃ selfPtr oldPtr pa sa, sp = abiToV4Gpr 5 1 0 (unifiedRawVecGrowOneFreshSpec A selfPtr oldPtr 48 pa sa)) ∨
    (s = 5 ∧ cId = 5 ∧ ∃ selfPtr oldPtr oldCap bs pa sa, sp = abiToV4Gpr 5 1 0 (unifiedRawVecGrowOneGrowSpec A selfPtr oldPtr 48 oldCap bs pa sa))

private abbrev dirPutStrProg : MidProg :=
  MidProg.add MidProg.empty 99
    { fn := cliDirPutStr_l2, cc := 0, abPred := FrameChunksAbLayout cliDirPutStr_hints.frameSize cliDirPutStr_hints.chunks }

private theorem dirPutStr_linked (A : CliAllocIface onExit pl ctx)
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl) (hdirPut : ctx ⊢ CliStoresDirPutCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hbcmp : ∀ p1 p2 dq1 dq2 bs1 bs2, AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpSpec p1 p2 dq1 dq2 bs1 bs2))
    (hgrowFresh : ∀ selfPtr oldPtr pa sa,
      AbiCallOk onExit (pl.symAddr growOneDirEntrySym) ctx
        (unifiedRawVecGrowOneFreshSpec A selfPtr oldPtr 48 pa sa))
    (hgrowGrow : ∀ selfPtr oldPtr oldCap bs pa sa,
      AbiCallOk onExit (pl.symAddr growOneDirEntrySym) ctx
        (unifiedRawVecGrowOneGrowSpec A selfPtr oldPtr 48 oldCap bs pa sa)) :
    Arm64ProgLinked onExit ctx dirPutStrProg (dirPutStrExt A) (dirPutStrStackOf A) .sysv := by
  have hcode : ctx ⊢ CodeAtomLoaded dirPutStrAtom pl := Entails.trans hdirPut (by unfold CliStoresDirPutCtx; sep_cancel)
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl := Entails.trans hctx (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded dirPutStrAtom pl := ctx_entails_no_veneers (hpl.no_veneers dirPutStrAtom.id)
  have hExt : Arm64ExtSound onExit ctx (dirPutStrExt A) (dirPutStrStackOf A) .sysv := by
    intro s cId c sig sp hcall hcc hsig
    rcases hcall with ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, pa, sa, rfl⟩ |
      ⟨rfl, rfl, dq, srcBs, rfl⟩ |
      ⟨rfl, rfl, p1, p2, dq1, dq2, bs1, bs2, rfl⟩ |
      ⟨rfl, rfl, ptr, req, pa, sa, rfl⟩ |
      ⟨rfl, rfl, selfPtr, oldPtr, pa, sa, rfl⟩ |
      ⟨rfl, rfl, selfPtr, oldPtr, oldCap, bs, pa, sa, rfl⟩
    · have hlu : cliDirPutStr_ccTable.lookup 1 = some (aapcs64CallConv 0 0 0 0 false) := by decide
      change cliDirPutStr_ccTable.lookup 1 = some c at hcc; rw [hlu] at hcc; injection hcc with hc; subst hc
      have hs : sig = AtomSep.ABI.V2.CallSig.c 0 0 0 .sysv := (Option.some.inj (by rw [← hsig]; rfl)).symm
      subst hs
      have haddr : (dirPutStrExt A).symAddr 0 = pl.symAddr rustNoAllocShimSym := by
        change pl.symAddr rustNoAllocShimSym + 0#64 = _; exact BitVec.add_zero _
      rw [haddr]
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (rust_no_alloc_shim_in_runtime_ctx hpl.runtime hrt)
    · have hlu : cliDirPutStr_ccTable.lookup 2 = some (aapcs64CallConv 2 1 0 0 false) := by decide
      change cliDirPutStr_ccTable.lookup 2 = some c at hcc; rw [hlu] at hcc; injection hcc with hc; subst hc
      have hs : sig = AtomSep.ABI.V2.CallSig.c 2 1 A.allocStackNeed .sysv := (Option.some.inj (by rw [← hsig]; rfl)).symm
      subst hs
      have haddr : (dirPutStrExt A).symAddr 1 = pl.symAddr rustAllocSym := by
        change pl.symAddr rustAllocSym + 0#64 = _; exact BitVec.add_zero _
      rw [haddr]
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (A.alloc_ok pa sa)
    · have hlu : cliDirPutStr_ccTable.lookup 3 = some (aapcs64CallConv 3 1 0 0 false) := by decide
      change cliDirPutStr_ccTable.lookup 3 = some c at hcc; rw [hlu] at hcc; injection hcc with hc; subst hc
      have hs : sig = AtomSep.ABI.V2.CallSig.c 3 1 0 .sysv := (Option.some.inj (by rw [← hsig]; rfl)).symm
      subst hs
      have haddr : (dirPutStrExt A).symAddr 2 = pl.symAddr "memcpy" := by
        change pl.symAddr "memcpy" + 0#64 = _; exact BitVec.add_zero _
      rw [haddr]
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (AtomSep.AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dq srcBs hpl.runtime.sym_memcpy))
    · have hlu : cliDirPutStr_ccTable.lookup 3 = some (aapcs64CallConv 3 1 0 0 false) := by decide
      change cliDirPutStr_ccTable.lookup 3 = some c at hcc; rw [hlu] at hcc; injection hcc with hc; subst hc
      have hs : sig = AtomSep.ABI.V2.CallSig.c 3 1 0 .sysv := (Option.some.inj (by rw [← hsig]; rfl)).symm
      subst hs
      have haddr : (dirPutStrExt A).symAddr 3 = pl.symAddr "bcmp" := by
        change pl.symAddr "bcmp" + 0#64 = _; exact BitVec.add_zero _
      rw [haddr]
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (hbcmp p1 p2 dq1 dq2 bs1 bs2)
    · have hlu : cliDirPutStr_ccTable.lookup 4 = some (aapcs64CallConv 3 0 0 0 false) := by decide
      change cliDirPutStr_ccTable.lookup 4 = some c at hcc; rw [hlu] at hcc; injection hcc with hc; subst hc
      have hs : sig = AtomSep.ABI.V2.CallSig.c 3 0 A.freeStackNeed .sysv := (Option.some.inj (by rw [← hsig]; rfl)).symm
      subst hs
      have haddr : (dirPutStrExt A).symAddr 4 = pl.symAddr rustDeallocSym := by
        change pl.symAddr rustDeallocSym + 0#64 = _; exact BitVec.add_zero _
      rw [haddr]
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (A.dealloc_ok ptr req pa sa)
    · have hlu : cliDirPutStr_ccTable.lookup 5 = some (aapcs64CallConv 1 0 0 0 false) := by decide
      change cliDirPutStr_ccTable.lookup 5 = some c at hcc; rw [hlu] at hcc; injection hcc with hc; subst hc
      have hs : sig = AtomSep.ABI.V2.CallSig.c 1 0 (dirPutStrMaxCalleeStack A) .sysv := (Option.some.inj (by rw [← hsig]; rfl)).symm
      subst hs
      have haddr : (dirPutStrExt A).symAddr 5 = pl.symAddr growOneDirEntrySym := by
        change pl.symAddr growOneDirEntrySym + 0#64 = _; exact BitVec.add_zero _
      rw [haddr]
      exact fnSpecAt_of_abiCallOk_gpr (by dsimp [unifiedRawVecGrowOneFreshSpec, dirPutStrMaxCalleeStack]; omega)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (hgrowFresh selfPtr oldPtr pa sa)
    · have hlu : cliDirPutStr_ccTable.lookup 5 = some (aapcs64CallConv 1 0 0 0 false) := by decide
      change cliDirPutStr_ccTable.lookup 5 = some c at hcc; rw [hlu] at hcc; injection hcc with hc; subst hc
      have hs : sig = AtomSep.ABI.V2.CallSig.c 1 0 (dirPutStrMaxCalleeStack A) .sysv := (Option.some.inj (by rw [← hsig]; rfl)).symm
      subst hs
      have haddr : (dirPutStrExt A).symAddr 5 = pl.symAddr growOneDirEntrySym := by
        change pl.symAddr growOneDirEntrySym + 0#64 = _; exact BitVec.add_zero _
      rw [haddr]
      exact fnSpecAt_of_abiCallOk_gpr (by dsimp [unifiedRawVecGrowOneGrowSpec, dirPutStrMaxCalleeStack]; omega)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (hgrowGrow selfPtr oldPtr oldCap bs pa sa)
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) (cc := cliDirPutStr_cc)
    (show cliDirPutStr_ccTable.lookup 0 = some cliDirPutStr_cc by decide) ?_
  intro envCtx hSym _ hConv hCalls
  refine cliDirPutStr_lowerSoundWith onExit pl ctx envCtx (dirPutStrMaxCalleeStack A)
    (fun d => dirPutStrStackOf A d.sym) hcode hven ?_ ?_
  · intro d hd
    simp [cliDirPutStr_hints] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [dirPutStrStackOf, dirPutStrMaxCalleeStack] <;> omega
  · intro desc calleeCc sig spec hmem hcc hsig hcall
    have hsym_eq : pl.resolveTarget desc.target desc.addend = (dirPutStrExt A).symAddr desc.sym := by
      simp [cliDirPutStr_hints] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hfl : desc.flavor = .sysv := by
      simp [cliDirPutStr_hints] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [hsym_eq]; rw [hfl] at hsig
    refine ⟨?_, hCalls desc.sym desc.ccId calleeCc sig spec (by simpa [dirPutStrExt] using hcc) hsig hcall⟩
    simp [cliDirPutStr_hints] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

omit [SepPersistent ctx] in
private theorem dirPutStr_elem_mismatch (A : CliAllocIface onExit pl ctx)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (post : List Val → SepProp)
    (valVecPtr dirPtr keyBuf bufPtr elemPtr : BitVec 64) (changedLen remCount : Nat)
    (k nameBytes : List (BitVec 8)) (F : SepProp)
    (hname63 : nameBytes.length < 2 ^ 63) (hk_bnd : keyBuf.toNat + nameBytes.length ≤ 2 ^ 64)
    (hk_ne : k ≠ nameBytes)
    (hCont : (RustVecU8Own A.Block elemPtr .full k ∗ ptsTo keyBuf .full nameBytes ∗ F) ⊢
      wpBlockTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased dirPutStrProg (dirPutStrExt A) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (dirPutStrExt A) { tlsBase := 0#64 } cliDirPutStr_l2 ab
        post post (fun o _ => onExit o)
        6 [.int .w64 (BitVec.ofNat 64 nameBytes.length), .int .w64 valVecPtr, .int .w64 dirPtr,
           .int .w64 keyBuf, .int .w64 (BitVec.ofNat 64 changedLen), .int .w64 bufPtr,
           .int .w64 (elemPtr + 32#64), .int .w64 (BitVec.ofNat 64 (48 * remCount))]) :
    (RustVecU8Own A.Block elemPtr .full k ∗ ptsTo keyBuf .full nameBytes ∗ F) ⊢
      wpBlockTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased dirPutStrProg (dirPutStrExt A) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (dirPutStrExt A) { tlsBase := 0#64 } cliDirPutStr_l2 ab
        post post (fun o _ => onExit o)
        7 [.int .w64 (BitVec.ofNat 64 nameBytes.length), .int .w64 valVecPtr, .int .w64 dirPtr,
           .int .w64 keyBuf, .int .w64 (BitVec.ofNat 64 changedLen), .int .w64 bufPtr,
           .int .w64 (elemPtr + 32#64), .int .w64 (BitVec.ofNat 64 (48 * remCount))] := by
  refine open_vec_slice fun kCap kBuf hk24 hkLe hk63 hkNe hkBnd hkLenBnd => ?_
  have hcloseK : (ptsToU64 elemPtr .full (BitVec.ofNat 64 kCap) ∗
      ptsToU64 (elemPtr + 8#64) .full kBuf ∗ ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 k.length) ∗
      ptsTo kBuf .full k ∗ VecU8Tail A.Block kCap kBuf .full k) ⊢ RustVecU8Own A.Block elemPtr .full k :=
    rustVecU8Own_close_slice A.Block hk24 hkLe hk63 hkNe hkBnd
  wp_erased_enter_l2
  prog_steps_block
  by_cases hlenEq : k.length = nameBytes.length
  · have hbvEq : BitVec.ofNat 64 k.length = BitVec.ofNat 64 nameBytes.length := by rw [hlenEq]
    prog_branch_false
    wp_erased_enter_l2
    prog_steps_block
    let Fb : SepProp :=
      ptsToU64 elemPtr .full (BitVec.ofNat 64 kCap) ∗
      ptsToU64 (elemPtr + 8#64) .full kBuf ∗
      ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 k.length) ∗
      VecU8Tail A.Block kCap kBuf .full k ∗ F
    refine wpProgOps_call_ext_gpr1 (P := dirPutStrProg) (ext := dirPutStrExt A) (sym := 3) (cc := 3)
      (nArgs := 3) (xs := [kBuf, keyBuf, BitVec.ofNat 64 nameBytes.length])
      (preFn := abiGprPre (bcmpSpec kBuf keyBuf .full .full k nameBytes))
      (postFn := abiGprPost (bcmpSpec kBuf keyBuf .full .full k nameBytes))
      (F := Fb) rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, kBuf, keyBuf, .full, .full, k, nameBytes, rfl⟩)))) rfl rfl
      (by
        dsimp [abiGprPre, bcmpSpec, regsOfGprList, Fb]
        refine Entails.trans ?_ (AtomSep.sepConj_mono (pure_sepConj_intro_left ?_ Entails.rfl) Entails.rfl)
        · sep_perm
        · exact ⟨rfl, rfl, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega, hlenEq, hkLenBnd, hk_bnd⟩) ?_
    intro rv
    dsimp only [abiGprPost, bcmpSpec, regsOfGprList, Fb]
    rw [AtomSep.sepConj_assoc]
    apply pure_sepConj_elim_left; intro hrv
    prog_steps_block
    have hrvNe : rv.truncate 32 ≠ 0#32 := fun h0 => hk_ne (hrv.mp h0)
    prog_branch_true
    refine Entails.trans ?_ hCont
    sep_rw [hcloseK]; sep_perm
  · have hbvNe : BitVec.ofNat 64 k.length ≠ BitVec.ofNat 64 nameBytes.length := fun h => by
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : nameBytes.length < 2 ^ 64)] at this
      exact hlenEq this
    prog_branch_true
    refine Entails.trans ?_ hCont
    sep_rw [hcloseK]; sep_perm

omit [SepPersistent ctx] in
private theorem dirPutStr_hit_finish (A : CliAllocIface onExit pl ctx)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (post : List Val → SepProp)
    (valVecPtr keyBuf elemPtr : BitVec 64) (pa sa : Nat)
    (v nameBytes valBytes : List (BitVec 8)) (F : SepProp)
    (hname63 : nameBytes.length < 2 ^ 63) (hkNe0 : keyBuf ≠ 0#64)
    (hDone : (|==> (RustVecU8Own A.Block (elemPtr + 24#64) .full valBytes ∗ ptsToUninit valVecPtr 24 ∗
        A.Heap pa sa ∗ F)) ⊢ post []) :
    (RustVecU8Own A.Block (elemPtr + 24#64) .full v ∗ RustVecU8Own A.Block valVecPtr .full valBytes ∗
      ptsTo keyBuf .full nameBytes ∗ (if nameBytes.length = 0 then emp else A.Block keyBuf nameBytes.length) ∗
      A.Heap pa sa ∗ F) ⊢
      wpBlockTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased dirPutStrProg (dirPutStrExt A) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (dirPutStrExt A) { tlsBase := 0#64 } cliDirPutStr_l2 ab
        post post (fun o _ => onExit o)
        9 [.int .w64 (BitVec.ofNat 64 nameBytes.length), .int .w64 valVecPtr, .int .w64 keyBuf,
           .int .w64 (elemPtr + 32#64)] := by
  refine open_vec_slice fun vCap vBuf hv24 hvLe hv63 hvNe hvBnd _ => ?_
  have hblock11 :
      (ptsToU64 (elemPtr + 24#64) .full (BitVec.ofNat 64 vCap) ∗
        ptsToU64 (elemPtr + 32#64) .full vBuf ∗
        ptsToU64 (elemPtr + 40#64) .full (BitVec.ofNat 64 v.length) ∗
        RustVecU8Own A.Block valVecPtr .full valBytes ∗ ptsTo keyBuf .full nameBytes ∗
        (if nameBytes.length = 0 then emp else A.Block keyBuf nameBytes.length) ∗ A.Heap pa sa ∗ F) ⊢
        wpBlockTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased dirPutStrProg (dirPutStrExt A) { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (dirPutStrExt A) { tlsBase := 0#64 } cliDirPutStr_l2 ab
          post post (fun o _ => onExit o)
          11 [.int .w64 (BitVec.ofNat 64 nameBytes.length), .int .w64 valVecPtr,
              .int .w64 (elemPtr + 24#64), .int .w64 keyBuf] := by
    refine Entails.trans (by sep_perm : _ ⊢ RustVecU8Own A.Block valVecPtr .full valBytes ∗ _) ?_
    refine open_vec_slice fun valCap valBuf hval24 hvalLe hval63 hvalNe hvalBnd _ => ?_
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 valVecPtr .full (BitVec.ofNat 64 valCap) ∗ ptsToU64 (valVecPtr + 8#64) .full valBuf) ∗
      (ptsToU64 (elemPtr + 24#64) .full (BitVec.ofNat 64 vCap) ∗ ptsToU64 (elemPtr + 32#64) .full vBuf) ∗
      ptsToU64 (valVecPtr + 16#64) .full (BitVec.ofNat 64 valBytes.length) ∗
      ptsTo valBuf .full valBytes ∗ VecU8Tail A.Block valCap valBuf .full valBytes ∗
      ptsToU64 (elemPtr + 40#64) .full (BitVec.ofNat 64 v.length) ∗
      ptsTo keyBuf .full nameBytes ∗
      (if nameBytes.length = 0 then emp else A.Block keyBuf nameBytes.length) ∗ A.Heap pa sa ∗ F) ?_
    rw [ptsToU64_pair_w128 valVecPtr (BitVec.ofNat 64 valCap) valBuf,
        show elemPtr + 32#64 = (elemPtr + 24#64) + 8#64 by bv_omega,
        ptsToU64_pair_w128 (elemPtr + 24#64) (BitVec.ofNat 64 vCap) vBuf]
    wp_erased_enter_l2
    prog_steps_block
    have hvalClose : (ptsTo (elemPtr + 24#64) .full (Val.encodeLE .w128 (.v128 (valBuf ++ BitVec.ofNat 64 valCap))) ∗
        ptsToU64 (elemPtr + 40#64) .full (BitVec.ofNat 64 valBytes.length) ∗
        ptsTo valBuf .full valBytes ∗ VecU8Tail A.Block valCap valBuf .full valBytes) ⊢
        RustVecU8Own A.Block (elemPtr + 24#64) .full valBytes := by
      rw [← ptsToU64_pair_w128 (elemPtr + 24#64) (BitVec.ofNat 64 valCap) valBuf,
          show elemPtr + 40#64 = (elemPtr + 24#64) + 16#64 by bv_omega]
      exact Entails.trans (by sep_perm) (rustVecU8Own_close_slice A.Block hv24 hvalLe hval63 hvalNe hvalBnd)
    have hu64 : ∀ a x, ptsTo a .full (Val.encodeLE .w64 (.int .w64 x)) = ptsToU64 a .full x := fun _ _ => rfl
    simp only [hu64]
    by_cases hk0 : nameBytes.length = 0
    · have hknil : nameBytes = [] := List.eq_nil_of_length_eq_zero hk0
      subst hknil
      prog_branch_true
      wp_erased_enter_l2
      prog_steps_block
      simp only [List.length_nil, ↓reduceIte, ptsTo_nil]
      refine Entails.trans ?_ hDone
      have hrecl2 := vec_hdr24_to_uninit valVecPtr (valBuf ++ BitVec.ofNat 64 valCap) (BitVec.ofNat 64 valBytes.length)
      refine Entails.trans (by sep_rw [hvalClose]; sep_perm : _ ⊢
        (ptsTo valVecPtr .full (Val.encodeLE .w128 (.v128 (valBuf ++ BitVec.ofNat 64 valCap))) ∗
          ptsToU64 (valVecPtr + 16#64) .full (BitVec.ofNat 64 valBytes.length)) ∗
        (RustVecU8Own A.Block (elemPtr + 24#64) .full valBytes ∗ A.Heap pa sa ∗ F)) ?_
      refine Entails.trans (AtomSep.sepConj_mono hrecl2 Entails.rfl) ?_
      refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
      exact AtomSep.bupd_mono (by sep_perm)
    · have hk_ne0 : (BitVec.ofNat 64 nameBytes.length == 0#64) = false := by
        rw [Bool.eq_false_iff]; intro hz; have := (ofNat64_eq_zero_iff (by omega)).mp hz; omega
      prog_branch_false
      wp_erased_enter_l2
      prog_steps_block
      simp only [hk0, ↓reduceIte]
      let Ft : SepProp :=
        ptsTo valVecPtr .full (Val.encodeLE .w128 (.v128 (valBuf ++ BitVec.ofNat 64 valCap))) ∗
        ptsToU64 (valVecPtr + 16#64) .full (BitVec.ofNat 64 valBytes.length) ∗
        RustVecU8Own A.Block (elemPtr + 24#64) .full valBytes ∗ F
      refine wpProgTerm_tailCall_ext_gpr0_bupd (P := dirPutStrProg) (ext := dirPutStrExt A) (sym := 4) (cc := 4)
        (nArgs := 3) (xs := [keyBuf, BitVec.ofNat 64 nameBytes.length, 1#64])
        (preFn := abiGprPre (unifiedRdlDeallocNoRefundSpec A.Heap A.Block keyBuf nameBytes.length pa sa A.freeStackNeed))
        (postFn := abiGprPost (unifiedRdlDeallocNoRefundSpec A.Heap A.Block keyBuf nameBytes.length pa sa A.freeStackNeed))
        (F := Ft) rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, keyBuf, nameBytes.length, pa, sa, rfl⟩))))) rfl rfl ?_ ?_
      · dsimp [abiGprPre, unifiedRdlDeallocNoRefundSpec, regsOfGprList, Ft]
        have hku : ptsTo keyBuf .full nameBytes ⊢ |==> ptsToUninit keyBuf nameBytes.length :=
          AtomSep.IPM.ptsTo_to_uninit keyBuf nameBytes
        refine Entails.trans (by sep_rw [hvalClose]; sep_perm : _ ⊢ ptsTo keyBuf .full nameBytes ∗ _) ?_
        refine Entails.trans (AtomSep.sepConj_mono hku Entails.rfl) ?_
        refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
        refine AtomSep.bupd_mono ?_
        refine Entails.trans ?_ (AtomSep.sepConj_mono (pure_sepConj_intro_left ?_ Entails.rfl) Entails.rfl)
        · sep_perm
        · exact ⟨rfl, hkNe0⟩
      · dsimp only [abiGprPost, unifiedRdlDeallocNoRefundSpec, regsOfGprList, Ft]
        have hrecl2 := vec_hdr24_to_uninit valVecPtr (valBuf ++ BitVec.ofNat 64 valCap) (BitVec.ofNat 64 valBytes.length)
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo valVecPtr .full (Val.encodeLE .w128 (.v128 (valBuf ++ BitVec.ofNat 64 valCap))) ∗
            ptsToU64 (valVecPtr + 16#64) .full (BitVec.ofNat 64 valBytes.length)) ∗
          (RustVecU8Own A.Block (elemPtr + 24#64) .full valBytes ∗ A.Heap pa sa ∗ F)) ?_
        refine Entails.trans (AtomSep.sepConj_mono hrecl2 Entails.rfl) ?_
        refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
        exact Entails.trans (AtomSep.bupd_mono (by sep_perm)) hDone
  rw [show (elemPtr + 24#64) + 8#64 = elemPtr + 32#64 by bv_omega,
      show (elemPtr + 24#64) + 16#64 = elemPtr + 40#64 by bv_omega]
  wp_erased_enter_l2
  prog_steps_block
  by_cases hvc0 : vCap = 0
  · subst hvc0
    have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hv0
    prog_branch_true
    refine Entails.trans ?_ hblock11
    rw [ptsTo_nil]; unfold VecU8Tail; simp only [↓reduceIte]; sep_perm
  · have hvc_ne0 : (BitVec.ofNat 64 vCap == 0#64) = false := by
      rw [Bool.eq_false_iff]; intro hz; have := (ofNat64_eq_zero_iff (by omega)).mp hz; omega
    prog_branch_false
    wp_erased_enter_l2
    prog_steps_block
    let Fd : SepProp :=
      ptsToU64 (elemPtr + 24#64) .full (BitVec.ofNat 64 vCap) ∗
      ptsToU64 (elemPtr + 32#64) .full vBuf ∗
      ptsToU64 (elemPtr + 40#64) .full (BitVec.ofNat 64 v.length) ∗
      RustVecU8Own A.Block valVecPtr .full valBytes ∗ ptsTo keyBuf .full nameBytes ∗
      (if nameBytes.length = 0 then emp else A.Block keyBuf nameBytes.length) ∗ F
    refine wpProgOps_call_ext_gpr0_bupd (P := dirPutStrProg) (ext := dirPutStrExt A) (sym := 4) (cc := 4)
      (nArgs := 3) (xs := [vBuf, BitVec.ofNat 64 vCap, 1#64])
      (preFn := abiGprPre (unifiedRdlDeallocNoRefundSpec A.Heap A.Block vBuf vCap pa sa A.freeStackNeed))
      (postFn := abiGprPost (unifiedRdlDeallocNoRefundSpec A.Heap A.Block vBuf vCap pa sa A.freeStackNeed))
      (F := Fd) rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, vBuf, vCap, pa, sa, rfl⟩))))) rfl rfl ?_ ?_
    · dsimp [abiGprPre, unifiedRdlDeallocNoRefundSpec, regsOfGprList, Fd]
      have hvtail := vec_tail_to_uninit A.Block (bufPtr := vBuf) hvc0 hvLe (by omega)
      refine Entails.trans (by sep_perm : _ ⊢ (ptsTo vBuf .full v ∗ VecU8Tail A.Block vCap vBuf .full v) ∗ _) ?_
      refine Entails.trans (AtomSep.sepConj_mono hvtail Entails.rfl) ?_
      refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
      refine AtomSep.bupd_mono ?_
      refine Entails.trans ?_ (AtomSep.sepConj_mono (pure_sepConj_intro_left ?_ Entails.rfl) Entails.rfl)
      · sep_perm
      · exact ⟨rfl, hvNe⟩
    · dsimp only [abiGprPost, unifiedRdlDeallocNoRefundSpec, regsOfGprList, Fd]
      refine ProofLib.V4.Tactics.wpOps_nil_erased
        (A := ProofLib.Core.V5.progArch arm64V4Arch .erased dirPutStrProg (dirPutStrExt A) { tlsBase := 0#64 } (fun o _ => onExit o))
        (ProofLib.V4.Tactics.wpTerm_br_erased_eq
          (A := ProofLib.Core.V5.progArch arm64V4Arch .erased dirPutStrProg (dirPutStrExt A) { tlsBase := 0#64 } (fun o _ => onExit o)) rfl ?_)
      refine Entails.trans (by sep_perm) hblock11

omit [SepPersistent ctx] in
private theorem dirPutStr_scan_hit (A : CliAllocIface onExit pl ctx)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (post : List Val → SepProp)
    (valVecPtr dirPtr keyBuf bufPtr : BitVec 64) (changedLen pa sa : Nat)
    (nameBytes valBytes oldVal : List (BitVec 8))
    (hname63 : nameBytes.length < 2 ^ 63) (hkNe0 : keyBuf ≠ 0#64)
    (hk_bnd : keyBuf.toNat + nameBytes.length ≤ 2 ^ 64) :
    ∀ (xs : List (List (BitVec 8) × List (BitVec 8))) (elemPtr : BitVec 64) (F : SepProp),
      dirLookup xs nameBytes = some oldVal →
      elemPtr.toNat + 48 * xs.length ≤ 2 ^ 64 →
      48 * xs.length < 2 ^ 63 →
      ((|==> (DirEntrySliceOwn A.Block elemPtr .full (dirUpsert xs nameBytes valBytes) ∗
        ptsToUninit valVecPtr 24 ∗ A.Heap pa sa ∗ F)) ⊢ post []) →
      (DirEntrySliceOwn A.Block elemPtr .full xs ∗ RustVecU8Own A.Block valVecPtr .full valBytes ∗
        ptsTo keyBuf .full nameBytes ∗ (if nameBytes.length = 0 then emp else A.Block keyBuf nameBytes.length) ∗
        A.Heap pa sa ∗ F) ⊢
        wpBlockTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased dirPutStrProg (dirPutStrExt A) { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (dirPutStrExt A) { tlsBase := 0#64 } cliDirPutStr_l2 ab
          post post (fun o _ => onExit o)
          7 [.int .w64 (BitVec.ofNat 64 nameBytes.length), .int .w64 valVecPtr, .int .w64 dirPtr,
             .int .w64 keyBuf, .int .w64 (BitVec.ofNat 64 changedLen), .int .w64 bufPtr,
             .int .w64 (elemPtr + 32#64), .int .w64 (BitVec.ofNat 64 (48 * xs.length))] := by
  intro xs; induction xs with
  | nil => intro _ _ h; simp [dirLookup] at h
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    intro elemPtr F hlook heBnd h48 hDone
    rw [dirEntrySliceOwn_cons]
    by_cases hkeq : k = nameBytes
    · subst hkeq
      rw [show dirUpsert ((k, v) :: rest) k valBytes = (k, valBytes) :: rest by simp [dirUpsert],
          dirEntrySliceOwn_cons] at hDone
      rw [AtomSep.sepConj_assoc]
      refine open_vec_slice fun kCap kBuf hk24 hkLe hk63 hkNe hkBnd hkLenBnd => ?_
      have hcloseK : (ptsToU64 elemPtr .full (BitVec.ofNat 64 kCap) ∗
          ptsToU64 (elemPtr + 8#64) .full kBuf ∗ ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 k.length) ∗
          ptsTo kBuf .full k ∗ VecU8Tail A.Block kCap kBuf .full k) ⊢ RustVecU8Own A.Block elemPtr .full k :=
        rustVecU8Own_close_slice A.Block hk24 hkLe hk63 hkNe hkBnd
      wp_erased_enter_l2
      prog_steps_block
      prog_branch_false
      wp_erased_enter_l2
      prog_steps_block
      let Fb : SepProp :=
        ptsToU64 elemPtr .full (BitVec.ofNat 64 kCap) ∗
        ptsToU64 (elemPtr + 8#64) .full kBuf ∗
        ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 k.length) ∗
        VecU8Tail A.Block kCap kBuf .full k ∗
        RustVecU8Own A.Block (elemPtr + 24#64) .full v ∗
        DirEntrySliceOwn A.Block (elemPtr + 48#64) .full rest ∗
        RustVecU8Own A.Block valVecPtr .full valBytes ∗
        (if k.length = 0 then emp else A.Block keyBuf k.length) ∗ A.Heap pa sa ∗ F
      refine wpProgOps_call_ext_gpr1 (P := dirPutStrProg) (ext := dirPutStrExt A) (sym := 3) (cc := 3)
        (nArgs := 3) (xs := [kBuf, keyBuf, BitVec.ofNat 64 k.length])
        (preFn := abiGprPre (bcmpSpec kBuf keyBuf .full .full k k))
        (postFn := abiGprPost (bcmpSpec kBuf keyBuf .full .full k k))
        (F := Fb) rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, kBuf, keyBuf, .full, .full, k, k, rfl⟩)))) rfl rfl
        (by
          dsimp [abiGprPre, bcmpSpec, regsOfGprList, Fb]
          refine Entails.trans ?_ (AtomSep.sepConj_mono (pure_sepConj_intro_left ?_ Entails.rfl) Entails.rfl)
          · sep_perm
          · exact ⟨rfl, rfl, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], rfl, hkLenBnd, hk_bnd⟩) ?_
      intro rv
      dsimp only [abiGprPost, bcmpSpec, regsOfGprList, Fb]
      rw [AtomSep.sepConj_assoc]
      apply pure_sepConj_elim_left; intro hrv
      prog_steps_block
      have hrv0 : rv.truncate 32 = 0#32 := hrv.mpr rfl
      prog_branch_false
      refine Entails.trans ?_ (dirPutStr_hit_finish A ab post valVecPtr keyBuf elemPtr pa sa v k valBytes
        (RustVecU8Own A.Block elemPtr .full k ∗ DirEntrySliceOwn A.Block (elemPtr + 48#64) .full rest ∗ F)
        hname63 hkNe0 (Entails.trans (AtomSep.bupd_mono (by sep_perm)) hDone))
      sep_rw [hcloseK]; sep_perm
    · rw [show dirUpsert ((k, v) :: rest) nameBytes valBytes = (k, v) :: dirUpsert rest nameBytes valBytes by simp [dirUpsert, hkeq],
          dirEntrySliceOwn_cons] at hDone
      have hlookR : dirLookup rest nameBytes = some oldVal := by simpa [dirLookup, hkeq] using hlook
      have hrestPos : rest.length ≠ 0 := by
        intro h0; have := List.eq_nil_of_length_eq_zero h0; subst this; simp [dirLookup] at hlookR
      refine Entails.trans (by sep_perm : _ ⊢ RustVecU8Own A.Block elemPtr .full k ∗ ptsTo keyBuf .full nameBytes ∗ _) ?_
      refine dirPutStr_elem_mismatch A ab post valVecPtr dirPtr keyBuf bufPtr elemPtr changedLen ((k, v) :: rest).length
        k nameBytes _ hname63 hk_bnd hkeq ?_
      wp_erased_enter_l2
      prog_steps_block
      have hsub : BitVec.ofNat 64 (48 * ((k, v) :: rest).length) - 48#64 = BitVec.ofNat 64 (48 * rest.length) := by
        have := sub48_ofNat64 (n := ((k, v) :: rest).length) (by simp) (by omega)
        simpa [List.length_cons] using this
      have hne48 : (BitVec.ofNat 64 (48 * ((k, v) :: rest).length) == 48#64) = false := by
        rw [Bool.eq_false_iff]; intro hz
        have hz' : BitVec.ofNat 64 (48 * ((k, v) :: rest).length) = 48#64 := by simpa using hz
        have h1 : 48 * ((k, v) :: rest).length = 48 := by
          have := congrArg BitVec.toNat hz'
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 48 * ((k, v) :: rest).length < 2 ^ 64)] at this
          simpa using this
        simp at h1; subst h1; exact hrestPos rfl
      prog_branch_false
      rw [hsub, show elemPtr + 80#64 = (elemPtr + 48#64) + 32#64 by bv_omega]
      have hnext := next_entry_bnd (by simp at heBnd; omega : elemPtr.toNat + 48 * (rest.length + 1) ≤ 2 ^ 64)
      refine Entails.trans (by sep_perm) (ih (elemPtr + 48#64)
        (RustVecU8Own A.Block elemPtr .full k ∗ RustVecU8Own A.Block (elemPtr + 24#64) .full v ∗ F)
        hlookR hnext (by simp at h48; omega) (Entails.trans (AtomSep.bupd_mono (by sep_perm)) hDone))

omit [SepPersistent ctx] in
private theorem dirPutStr_scan_miss (A : CliAllocIface onExit pl ctx)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (post : List Val → SepProp)
    (valVecPtr dirPtr keyBuf bufPtr : BitVec 64) (changedLen : Nat)
    (nameBytes : List (BitVec 8))
    (hname63 : nameBytes.length < 2 ^ 63) (hk_bnd : keyBuf.toNat + nameBytes.length ≤ 2 ^ 64) :
    ∀ (xs : List (List (BitVec 8) × List (BitVec 8))) (elemPtr : BitVec 64) (F : SepProp),
      xs ≠ [] →
      dirLookup xs nameBytes = none →
      elemPtr.toNat + 48 * xs.length ≤ 2 ^ 64 →
      48 * xs.length < 2 ^ 63 →
      ((DirEntrySliceOwn A.Block elemPtr .full xs ∗ ptsTo keyBuf .full nameBytes ∗ F) ⊢
        wpBlockTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased dirPutStrProg (dirPutStrExt A) { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (dirPutStrExt A) { tlsBase := 0#64 } cliDirPutStr_l2 ab
          post post (fun o _ => onExit o)
          13 [.int .w64 (BitVec.ofNat 64 nameBytes.length), .int .w64 valVecPtr, .int .w64 dirPtr,
              .int .w64 keyBuf, .int .w64 (BitVec.ofNat 64 changedLen), .int .w64 bufPtr]) →
      (DirEntrySliceOwn A.Block elemPtr .full xs ∗ ptsTo keyBuf .full nameBytes ∗ F) ⊢
        wpBlockTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased dirPutStrProg (dirPutStrExt A) { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (dirPutStrExt A) { tlsBase := 0#64 } cliDirPutStr_l2 ab
          post post (fun o _ => onExit o)
          7 [.int .w64 (BitVec.ofNat 64 nameBytes.length), .int .w64 valVecPtr, .int .w64 dirPtr,
             .int .w64 keyBuf, .int .w64 (BitVec.ofNat 64 changedLen), .int .w64 bufPtr,
             .int .w64 (elemPtr + 32#64), .int .w64 (BitVec.ofNat 64 (48 * xs.length))] := by
  intro xs; induction xs with
  | nil => intro _ _ hne; exact False.elim (hne rfl)
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    intro elemPtr F _ hlook heBnd h48 hMiss
    have hkne : k ≠ nameBytes := by
      intro heq; subst heq; simp [dirLookup] at hlook
    have hlookR : dirLookup rest nameBytes = none := by simpa [dirLookup, hkne] using hlook
    rw [dirEntrySliceOwn_cons] at hMiss ⊢
    refine Entails.trans (by sep_perm : _ ⊢ RustVecU8Own A.Block elemPtr .full k ∗ ptsTo keyBuf .full nameBytes ∗ _) ?_
    refine dirPutStr_elem_mismatch A ab post valVecPtr dirPtr keyBuf bufPtr elemPtr changedLen ((k, v) :: rest).length
      k nameBytes _ hname63 hk_bnd hkne ?_
    wp_erased_enter_l2
    prog_steps_block
    cases rest with
    | nil =>
      prog_branch_true
      exact Entails.trans (by sep_perm) hMiss
    | cons kv2 rest2 =>
      have hsub : BitVec.ofNat 64 (48 * ((k, v) :: kv2 :: rest2).length) - 48#64 = BitVec.ofNat 64 (48 * (kv2 :: rest2).length) := by
        have := sub48_ofNat64 (n := ((k, v) :: kv2 :: rest2).length) (by simp) (by omega)
        simpa [List.length_cons] using this
      have hne48 : (BitVec.ofNat 64 (48 * ((k, v) :: kv2 :: rest2).length) == 48#64) = false := by
        rw [Bool.eq_false_iff]; intro hz
        have hz' : BitVec.ofNat 64 (48 * ((k, v) :: kv2 :: rest2).length) = 48#64 := by simpa using hz
        have h1 : 48 * ((k, v) :: kv2 :: rest2).length = 48 := by
          have := congrArg BitVec.toNat hz'
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 48 * ((k, v) :: kv2 :: rest2).length < 2 ^ 64)] at this
          exact this
        simp only [List.length_cons] at h1; omega
      prog_branch_false
      rw [hsub, show elemPtr + 80#64 = (elemPtr + 48#64) + 32#64 by bv_omega]
      have hnext := next_entry_bnd (by simp at heBnd; omega : elemPtr.toNat + 48 * ((kv2 :: rest2).length + 1) ≤ 2 ^ 64)
      refine Entails.trans (by sep_perm) (ih (elemPtr + 48#64)
        (RustVecU8Own A.Block elemPtr .full k ∗ RustVecU8Own A.Block (elemPtr + 24#64) .full v ∗ F)
        (by simp) hlookR hnext (by simp only [List.length_cons] at h48 ⊢; omega) (Entails.trans (by sep_perm) hMiss))

omit [SepPersistent ctx] in
private theorem dirPutStr_append_at_14 (A : CliAllocIface onExit pl ctx)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (post : List Val → SepProp)
    (dirPtr pathPtr valVecPtr keyBuf newBuf : BitVec 64) (pathLen newCap : Nat)
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes valBytes : List (BitVec 8)) (F : SepProp)
    (hdir40 : dirPtr.toNat + 40 ≤ 2 ^ 64) (hk63 : nameBytes.length < 2 ^ 63)
    (hkNe0 : keyBuf ≠ 0#64) (hkCapBnd : keyBuf.toNat + nameBytes.length ≤ 2 ^ 64)
    (hcap_ge : changed.length + 1 ≤ newCap) (h48_new63 : 48 * newCap < 2 ^ 63)
    (hnewNe : newBuf ≠ 0#64) (hnewAl8 : newBuf.toNat % 8 = 0) (hnewBnd : newBuf.toNat + 48 * newCap ≤ 2 ^ 64)
    (hlook : dirLookup changed nameBytes = none)
    (hDone : (|==> (DirOwn A.Block dirPtr pathPtr pathLen .full (dirUpsert changed nameBytes valBytes) ∗
        ptsToUninit valVecPtr 24 ∗ F)) ⊢ post []) :
    (ptsToU64 dirPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (dirPtr + 8#64) .full newBuf ∗
      ptsToU64 (dirPtr + 16#64) .full (BitVec.ofNat 64 changed.length) ∗
      ptsToU64 (dirPtr + 24#64) .full pathPtr ∗
      ptsToU64 (dirPtr + 32#64) .full (BitVec.ofNat 64 pathLen) ∗
      DirEntrySliceOwn A.Block newBuf .full changed ∗
      ptsToUninit (newBuf + BitVec.ofNat 64 (48 * changed.length)) (48 * (newCap - changed.length)) ∗
      A.Block newBuf (48 * newCap) ∗
      ptsTo keyBuf .full nameBytes ∗
      (if nameBytes.length = 0 then emp else A.Block keyBuf nameBytes.length) ∗
      RustVecU8Own A.Block valVecPtr .full valBytes ∗ F) ⊢
      wpBlockTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased dirPutStrProg (dirPutStrExt A) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (dirPutStrExt A) { tlsBase := 0#64 } cliDirPutStr_l2 ab
        post post (fun o _ => onExit o)
        14 [.int .w64 (BitVec.ofNat 64 nameBytes.length), .int .w64 valVecPtr, .int .w64 dirPtr,
            .int .w64 keyBuf, .int .w64 (BitVec.ofNat 64 changed.length), .int .w64 newBuf] := by
  refine Entails.trans (by sep_perm : _ ⊢ RustVecU8Own A.Block valVecPtr .full valBytes ∗ _) ?_
  refine open_vec_slice fun valCap valBuf hval24 hvalLe hval63 hvalNe hvalBnd _ => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 valVecPtr .full (BitVec.ofNat 64 valCap) ∗ ptsToU64 (valVecPtr + 8#64) .full valBuf) ∗
    ptsToU64 (valVecPtr + 16#64) .full (BitVec.ofNat 64 valBytes.length) ∗
    ptsTo valBuf .full valBytes ∗ VecU8Tail A.Block valCap valBuf .full valBytes ∗
    ptsToU64 dirPtr .full (BitVec.ofNat 64 newCap) ∗
    ptsToU64 (dirPtr + 8#64) .full newBuf ∗
    ptsToU64 (dirPtr + 16#64) .full (BitVec.ofNat 64 changed.length) ∗
    ptsToU64 (dirPtr + 24#64) .full pathPtr ∗
    ptsToU64 (dirPtr + 32#64) .full (BitVec.ofNat 64 pathLen) ∗
    DirEntrySliceOwn A.Block newBuf .full changed ∗
    ptsToUninit (newBuf + BitVec.ofNat 64 (48 * changed.length)) (48 * (newCap - changed.length)) ∗
    A.Block newBuf (48 * newCap) ∗
    ptsTo keyBuf .full nameBytes ∗
    (if nameBytes.length = 0 then emp else A.Block keyBuf nameBytes.length) ∗ F) ?_
  rw [ptsToU64_pair_w128 valVecPtr (BitVec.ofNat 64 valCap) valBuf]
  let slot := newBuf + BitVec.ofNat 64 (48 * changed.length)
  have hslot_uninit : ptsToUninit slot (48 * (newCap - changed.length)) =
      (ptsToUninit slot 48 ∗ ptsToUninit (newBuf + BitVec.ofNat 64 (48 * (changed.length + 1))) (48 * (newCap - (changed.length + 1)))) := by
    have h := ptsToUninit_add (addr := slot) (m := 48) (n := 48 * (newCap - (changed.length + 1))) (by omega)
    rw [show 48 * (newCap - changed.length) = 48 + 48 * (newCap - (changed.length + 1)) by omega, h]
    congr 1; congr 1
    dsimp only [slot]; rw [BitVec.add_assoc]; congr 1; bv_omega
  rw [show ptsToUninit (newBuf + BitVec.ofNat 64 (48 * changed.length)) (48 * (newCap - changed.length)) =
      ptsToUninit slot (48 * (newCap - changed.length)) from rfl, hslot_uninit, ptsToUninit_48_slot_split slot]
  wp_erased_enter_l2
  -- Step ops 0..10 (pure + load) before stores so we can rewrite madd48_eq and add1_ofNat64
  prog_steps 11
  rw [show newBuf + BitVec.ofNat 64 changed.length * 48#64 = slot from madd48_eq newBuf (by omega),
      add1_ofNat64 (by omega)]
  prog_steps_block; prog_enter; prog_steps_block
  have hu64 : ∀ a x, ptsTo a .full (Val.encodeLE .w64 (.int .w64 x)) = ptsToU64 a .full x := fun _ _ => rfl
  simp only [hu64]
  have hslot_tn : slot.toNat = newBuf.toNat + 48 * changed.length := by
    dsimp only [slot]; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hslot24 : slot.toNat + 24 ≤ 2 ^ 64 := by omega
  have hslot24_24 : (slot + 24#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hkeyTail : (if nameBytes.length = 0 then emp else A.Block keyBuf nameBytes.length) ⊢
      VecU8Tail A.Block nameBytes.length keyBuf .full nameBytes := by
    unfold VecU8Tail; by_cases hk0 : nameBytes.length = 0
    · simp only [hk0, ↓reduceIte]; exact Entails.rfl
    · simp only [hk0, ↓reduceIte, Nat.sub_self, ptsToUninit_zero]; sep_perm
  have hkeyVec : (ptsToU64 slot .full (BitVec.ofNat 64 nameBytes.length) ∗
      ptsToU64 (slot + 8#64) .full keyBuf ∗ ptsToU64 (slot + 16#64) .full (BitVec.ofNat 64 nameBytes.length) ∗
      ptsTo keyBuf .full nameBytes ∗ (if nameBytes.length = 0 then emp else A.Block keyBuf nameBytes.length)) ⊢
      RustVecU8Own A.Block slot .full nameBytes := by
    sep_rw [hkeyTail]
    exact Entails.trans (by sep_perm) (rustVecU8Own_close_slice A.Block hslot24 (Nat.le_refl _) hk63 hkNe0 hkCapBnd)
  have hvalVec : (ptsTo (slot + 24#64) .full (Val.encodeLE .w128 (.v128 (valBuf ++ BitVec.ofNat 64 valCap))) ∗
      ptsToU64 (slot + 40#64) .full (BitVec.ofNat 64 valBytes.length) ∗
      ptsTo valBuf .full valBytes ∗ VecU8Tail A.Block valCap valBuf .full valBytes) ⊢
      RustVecU8Own A.Block (slot + 24#64) .full valBytes := by
    rw [← ptsToU64_pair_w128 (slot + 24#64) (BitVec.ofNat 64 valCap) valBuf,
        show slot + 40#64 = (slot + 24#64) + 16#64 by bv_omega]
    exact Entails.trans (by sep_perm) (rustVecU8Own_close_slice A.Block hslot24_24 hvalLe hval63 hvalNe hvalBnd)
  have hnewEntry : (RustVecU8Own A.Block slot .full nameBytes ∗ RustVecU8Own A.Block (slot + 24#64) .full valBytes) ⊢
      DirEntrySliceOwn A.Block slot .full [(nameBytes, valBytes)] := by
    rw [dirEntrySliceOwn_cons]; dsimp [DirEntrySliceOwn]; sep_perm
  have hdirFold : (ptsToU64 dirPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (dirPtr + 8#64) .full newBuf ∗
      ptsToU64 (dirPtr + 16#64) .full (BitVec.ofNat 64 (changed.length + 1)) ∗
      ptsToU64 (dirPtr + 24#64) .full pathPtr ∗
      ptsToU64 (dirPtr + 32#64) .full (BitVec.ofNat 64 pathLen) ∗
      DirEntrySliceOwn A.Block newBuf .full changed ∗
      DirEntrySliceOwn A.Block slot .full [(nameBytes, valBytes)] ∗
      ptsToUninit (newBuf + BitVec.ofNat 64 (48 * (changed.length + 1))) (48 * (newCap - (changed.length + 1))) ∗
      A.Block newBuf (48 * newCap)) ⊢
      DirOwn A.Block dirPtr pathPtr pathLen .full (dirUpsert changed nameBytes valBytes) := by
    have happ := dirEntrySliceOwn_append A.Block newBuf .full changed [(nameBytes, valBytes)] (by omega)
    have hup := dirUpsert_eq_append_of_lookup_none changed nameBytes valBytes hlook
    have hlenUp : (dirUpsert changed nameBytes valBytes).length = changed.length + 1 := by
      rw [hup, List.length_append, List.length_singleton]
    refine Entails.trans (by sep_perm : _ ⊢ (DirEntrySliceOwn A.Block newBuf .full changed ∗ DirEntrySliceOwn A.Block (newBuf + BitVec.ofNat 64 (48 * changed.length)) .full [(nameBytes, valBytes)]) ∗ _) ?_
    rw [happ, ← hup, ← hlenUp]
    refine Entails.trans (by sep_perm) (fold_dirOwn_nonempty A.Block hdir40 (by omega) (by omega) h48_new63 (by omega) hnewNe hnewAl8 hnewBnd)
  have hrecl2 := vec_hdr24_to_uninit valVecPtr (valBuf ++ BitVec.ofNat 64 valCap) (BitVec.ofNat 64 valBytes.length)
  refine Entails.trans (by sep_rw [hkeyVec]; sep_rw [hvalVec]; sep_rw [hnewEntry]; sep_rw [hdirFold]; sep_perm : _ ⊢
    (ptsTo valVecPtr .full (Val.encodeLE .w128 (.v128 (valBuf ++ BitVec.ofNat 64 valCap))) ∗
      ptsToU64 (valVecPtr + 16#64) .full (BitVec.ofNat 64 valBytes.length)) ∗
    (DirOwn A.Block dirPtr pathPtr pathLen .full (dirUpsert changed nameBytes valBytes) ∗ F)) ?_
  refine Entails.trans (AtomSep.sepConj_mono hrecl2 Entails.rfl) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
  exact Entails.trans (AtomSep.bupd_mono (by sep_perm)) hDone

omit [SepPersistent ctx] in
private theorem dirPutStr_miss_at_13 (A : CliAllocIface onExit pl ctx)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (post : List Val → SepProp)
    (dirPtr pathPtr valVecPtr keyBuf bufPtr : BitVec 64) (pathLen cap pa1 sa1 : Nat)
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes valBytes : List (BitVec 8)) (F : SepProp)
    (hdir40 : dirPtr.toNat + 40 ≤ 2 ^ 64) (hcapLe : changed.length ≤ cap)
    (hcap63 : cap < 2 ^ 63) (h48cap63 : 48 * cap < 2 ^ 63)
    (hbufNe : bufPtr ≠ 0#64) (hbufAl8 : bufPtr.toNat % 8 = 0) (hbufBnd : bufPtr.toNat + 48 * cap ≤ 2 ^ 64)
    (hk63 : nameBytes.length < 2 ^ 63) (hkNe0 : keyBuf ≠ 0#64) (hkCapBnd : keyBuf.toNat + nameBytes.length ≤ 2 ^ 64)
    (hgrowMax : 48 * rawVecGrowOneCap changed.length ≤ A.maxReq)
    (hpa : Nat.max (A.allocPhys 192) (A.reallocPhys (48 * rawVecGrowOneCap changed.length)) ≤ pa1)
    (hsa : Nat.max (A.allocSlots 192) (A.reallocSlots (48 * rawVecGrowOneCap changed.length)) ≤ sa1)
    (hlook : dirLookup changed nameBytes = none)
    (hDone : (|==> (DirOwn A.Block dirPtr pathPtr pathLen .full (dirUpsert changed nameBytes valBytes) ∗
        ptsToUninit valVecPtr 24 ∗
        A.Heap (pa1 - Nat.max (A.allocPhys 192) (A.reallocPhys (48 * rawVecGrowOneCap changed.length)))
          (sa1 - Nat.max (A.allocSlots 192) (A.reallocSlots (48 * rawVecGrowOneCap changed.length))) ∗ F)) ⊢ post []) :
    (ptsToU64 dirPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (dirPtr + 8#64) .full bufPtr ∗
      ptsToU64 (dirPtr + 16#64) .full (BitVec.ofNat 64 changed.length) ∗
      ptsToU64 (dirPtr + 24#64) .full pathPtr ∗
      ptsToU64 (dirPtr + 32#64) .full (BitVec.ofNat 64 pathLen) ∗
      (if cap = 0 then emp else
        DirEntrySliceOwn A.Block bufPtr .full changed ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * changed.length)) (48 * (cap - changed.length)) ∗
        A.Block bufPtr (48 * cap)) ∗
      ptsTo keyBuf .full nameBytes ∗
      (if nameBytes.length = 0 then emp else A.Block keyBuf nameBytes.length) ∗
      RustVecU8Own A.Block valVecPtr .full valBytes ∗ A.Heap pa1 sa1 ∗ F) ⊢
      wpBlockTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased dirPutStrProg (dirPutStrExt A) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (dirPutStrExt A) { tlsBase := 0#64 } cliDirPutStr_l2 ab
        post post (fun o _ => onExit o)
        13 [.int .w64 (BitVec.ofNat 64 nameBytes.length), .int .w64 valVecPtr, .int .w64 dirPtr,
            .int .w64 keyBuf, .int .w64 (BitVec.ofNat 64 changed.length), .int .w64 bufPtr] := by
  have h63 := max_malloc_req_lt_pow63
  have hmaxLe := A.maxReq_le
  wp_erased_enter_l2
  prog_steps_block
  by_cases hfull : changed.length = cap
  · have hceq : (BitVec.ofNat 64 changed.length == BitVec.ofNat 64 cap) = true := by
      rw [hfull]; simp
    prog_branch_true
    wp_erased_enter_l2
    prog_steps_block
    by_cases hcap0 : cap = 0
    · have hnil : changed = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil; subst hcap0
      simp only [↓reduceIte, List.length_nil]
      let Fg : SepProp :=
        ptsToU64 (dirPtr + 16#64) .full 0#64 ∗
        ptsToU64 (dirPtr + 24#64) .full pathPtr ∗
        ptsToU64 (dirPtr + 32#64) .full (BitVec.ofNat 64 pathLen) ∗
        ptsTo keyBuf .full nameBytes ∗
        (if nameBytes.length = 0 then emp else A.Block keyBuf nameBytes.length) ∗
        RustVecU8Own A.Block valVecPtr .full valBytes ∗ F
      refine wpProgOps_call_ext_gpr0 (P := dirPutStrProg) (ext := dirPutStrExt A) (sym := 5) (cc := 5)
        (nArgs := 1) (xs := [dirPtr])
        (preFn := abiGprPre (unifiedRawVecGrowOneFreshSpec A dirPtr bufPtr 48 pa1 sa1))
        (postFn := abiGprPost (unifiedRawVecGrowOneFreshSpec A dirPtr bufPtr 48 pa1 sa1))
        (F := Fg) rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, dirPtr, bufPtr, pa1, sa1, rfl⟩)))))) rfl rfl ?_ ?_
      · dsimp [abiGprPre, unifiedRawVecGrowOneFreshSpec, regsOfGprList, Fg]
        refine Entails.trans ?_ (AtomSep.sepConj_mono (pure_sepConj_intro_left ?_ Entails.rfl) Entails.rfl)
        · sep_perm
        · have h192 : 48 * rawVecGrowOneCap 0 = 192 := by decide
          rw [List.length_nil, h192] at hgrowMax hpa hsa
          exact ⟨rfl, by omega, hgrowMax, Nat.le_trans (Nat.le_max_left _ _) hpa, Nat.le_trans (Nat.le_max_left _ _) hsa⟩
      · dsimp only [abiGprPost, unifiedRawVecGrowOneFreshSpec, regsOfGprList, Fg]
        v5_ipm_unpack; revert x; intro newBuf
        rw [AtomSep.sepConj_assoc]
        apply pure_sepConj_elim_left
        rintro ⟨hnewNe, hnewAl16, _, hnewBnd⟩
        prog_steps 3
        refine ProofLib.V4.Tactics.wpTerm_br_erased_eq
          (A := ProofLib.Core.V5.progArch arm64V4Arch .erased dirPutStrProg (dirPutStrExt A) { tlsBase := 0#64 } (fun o _ => onExit o)) rfl ?_
        refine Entails.trans ?_ (dirPutStr_append_at_14 A ab post dirPtr pathPtr valVecPtr keyBuf newBuf pathLen 4 [] nameBytes valBytes
          (A.Heap (pa1 - A.allocPhys 192) (sa1 - A.allocSlots 192) ∗ F)
          hdir40 hk63 hkNe0 hkCapBnd (by omega) (by omega) hnewNe (by omega) (by omega) hlook ?_)
        · simp only [List.length_nil, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
          dsimp [DirEntrySliceOwn]; sep_perm
        · refine Entails.trans (AtomSep.bupd_mono ?_) hDone
          refine Entails.trans (by sep_perm : _ ⊢ A.Heap (pa1 - A.allocPhys 192) (sa1 - A.allocSlots 192) ∗ _) ?_
          refine Entails.trans (AtomSep.sepConj_mono
            (A.Heap_mono
              (pa' := pa1 - Nat.max (A.allocPhys 192) (A.reallocPhys (48 * rawVecGrowOneCap 0)))
              (sa' := sa1 - Nat.max (A.allocSlots 192) (A.reallocSlots (48 * rawVecGrowOneCap 0)))
              (Nat.sub_le_sub_left (Nat.le_max_left _ _) _)
              (Nat.sub_le_sub_left (Nat.le_max_left _ _) _)) Entails.rfl) ?_
          sep_perm
    · simp only [hcap0, ↓reduceIte]
      rw [show cap - changed.length = 0 by omega, Nat.mul_zero, ptsToUninit_zero]
      refine Entails.trans (by sep_perm : _ ⊢ DirEntrySliceOwn A.Block bufPtr .full changed ∗ _) ?_
      refine Entails.trans (AtomSep.sepConj_mono (dirEntrySliceOwn_to_hdrs A.Block bufPtr changed (by omega)) Entails.rfl) ?_
      v5_ipm_unpack; revert x; intro hs
      rw [AtomSep.sepConj_assoc]
      apply pure_sepConj_elim_left; intro hhsLen
      have hhsBytesLen : (dirEntryHdrBytes hs).length = 48 * cap := by
        rw [dirEntryHdrBytes_len, hhsLen, hfull]
      let newCap := rawVecGrowOneCap cap
      have hnewCapEq : rawVecGrowOneCap changed.length = newCap := by dsimp [newCap]; rw [hfull]
      have hnewCapGe : changed.length + 1 ≤ newCap := by
        dsimp [newCap]; unfold rawVecGrowOneCap
        exact Nat.le_trans (by omega : changed.length + 1 ≤ 2 * cap) (Nat.le_max_left _ _)
      let Fg : SepProp :=
        ptsToU64 (dirPtr + 16#64) .full (BitVec.ofNat 64 changed.length) ∗
        ptsToU64 (dirPtr + 24#64) .full pathPtr ∗
        ptsToU64 (dirPtr + 32#64) .full (BitVec.ofNat 64 pathLen) ∗
        DirEntryBufsOwn A.Block hs changed ∗
        ptsTo keyBuf .full nameBytes ∗
        (if nameBytes.length = 0 then emp else A.Block keyBuf nameBytes.length) ∗
        RustVecU8Own A.Block valVecPtr .full valBytes ∗ F
      refine wpProgOps_call_ext_gpr0 (P := dirPutStrProg) (ext := dirPutStrExt A) (sym := 5) (cc := 5)
        (nArgs := 1) (xs := [dirPtr])
        (preFn := abiGprPre (unifiedRawVecGrowOneGrowSpec A dirPtr bufPtr 48 cap (dirEntryHdrBytes hs) pa1 sa1))
        (postFn := abiGprPost (unifiedRawVecGrowOneGrowSpec A dirPtr bufPtr 48 cap (dirEntryHdrBytes hs) pa1 sa1))
        (F := Fg) rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, dirPtr, bufPtr, cap, dirEntryHdrBytes hs, pa1, sa1, rfl⟩)))))) rfl rfl ?_ ?_
      · dsimp [abiGprPre, unifiedRawVecGrowOneGrowSpec, regsOfGprList, Fg]
        rw [hhsBytesLen, Nat.sub_self, ptsToUninit_zero]
        refine Entails.trans ?_ (AtomSep.sepConj_mono (pure_sepConj_intro_left ?_ Entails.rfl) Entails.rfl)
        · sep_perm
        · rw [hnewCapEq] at hgrowMax hpa hsa
          exact ⟨rfl, by omega, by omega, hbufNe, by omega, hgrowMax,
            Nat.le_trans (Nat.le_max_right _ _) hpa, Nat.le_trans (Nat.le_max_right _ _) hsa⟩
      · dsimp only [abiGprPost, unifiedRawVecGrowOneGrowSpec, regsOfGprList, Fg]
        v5_ipm_unpack; revert x; intro newBuf
        rw [AtomSep.sepConj_assoc]
        apply pure_sepConj_elim_left
        rintro ⟨hnewNe, hnewAl16, _, hnewBnd⟩
        prog_steps 3
        refine ProofLib.V4.Tactics.wpTerm_br_erased_eq
          (A := ProofLib.Core.V5.progArch arm64V4Arch .erased dirPutStrProg (dirPutStrExt A) { tlsBase := 0#64 } (fun o _ => onExit o)) rfl ?_
        have hback := dirEntrySliceOwn_of_hdrs A.Block newBuf hs changed hhsLen (by omega)
        refine Entails.trans ?_ (dirPutStr_append_at_14 A ab post dirPtr pathPtr valVecPtr keyBuf newBuf pathLen newCap changed nameBytes valBytes
          (A.Heap (pa1 - A.reallocPhys (48 * newCap) + A.freeRefund (48 * cap)) (sa1 - A.reallocSlots (48 * newCap)) ∗ F)
          hdir40 hk63 hkNe0 hkCapBnd hnewCapGe (by rw [← hnewCapEq]; omega) hnewNe (by omega) (by omega) hlook ?_)
        · rw [hhsBytesLen, ← hfull, hnewCapEq, show 48 * newCap - 48 * changed.length = 48 * (newCap - changed.length) by omega]
          sep_rw [hback]; sep_perm
        · refine Entails.trans (AtomSep.bupd_mono ?_) hDone
          refine Entails.trans (by sep_perm : _ ⊢ A.Heap (pa1 - A.reallocPhys (48 * newCap) + A.freeRefund (48 * cap)) (sa1 - A.reallocSlots (48 * newCap)) ∗ _) ?_
          refine Entails.trans (AtomSep.sepConj_mono
            (A.Heap_mono
              (pa' := pa1 - Nat.max (A.allocPhys 192) (A.reallocPhys (48 * rawVecGrowOneCap changed.length)))
              (sa' := sa1 - Nat.max (A.allocSlots 192) (A.reallocSlots (48 * rawVecGrowOneCap changed.length)))
              (by rw [hnewCapEq]; exact Nat.le_trans (Nat.sub_le_sub_left (Nat.le_max_right _ _) _) (Nat.le_add_right _ _))
              (by rw [hnewCapEq]; exact Nat.sub_le_sub_left (Nat.le_max_right _ _) _)) Entails.rfl) ?_
          sep_perm
  · have hcap0 : cap ≠ 0 := by omega
    simp only [hcap0, ↓reduceIte]
    have hcne : (BitVec.ofNat 64 changed.length == BitVec.ofNat 64 cap) = false := by
      rw [Bool.eq_false_iff]; intro hz
      have := (ofNat64_inj (by omega) (by omega)).mp hz; omega
    prog_branch_false
    refine Entails.trans ?_ (dirPutStr_append_at_14 A ab post dirPtr pathPtr valVecPtr keyBuf bufPtr pathLen cap changed nameBytes valBytes
      (A.Heap pa1 sa1 ∗ F)
      hdir40 hk63 hkNe0 hkCapBnd (by omega) h48cap63 hbufNe hbufAl8 hbufBnd hlook ?_)
    · sep_perm
    · refine Entails.trans (AtomSep.bupd_mono ?_) hDone
      refine Entails.trans (by sep_perm : _ ⊢ A.Heap pa1 sa1 ∗ _) ?_
      refine Entails.trans (AtomSep.sepConj_mono
        (A.Heap_mono
          (pa' := pa1 - Nat.max (A.allocPhys 192) (A.reallocPhys (48 * rawVecGrowOneCap changed.length)))
          (sa' := sa1 - Nat.max (A.allocSlots 192) (A.reallocSlots (48 * rawVecGrowOneCap changed.length)))
          (Nat.sub_le _ _) (Nat.sub_le _ _)) Entails.rfl) ?_
      sep_perm

theorem dir_put_str_gen_ok (A : CliAllocIface onExit pl ctx)
    (dirPtr pathPtr keyPtr valVecPtr : BitVec 64) (pathLen : Nat) (dqKey : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes valBytes : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl) (hdirPut : ctx ⊢ CliStoresDirPutCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hbcmp : ∀ p1 p2 dq1 dq2 bs1 bs2, AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpSpec p1 p2 dq1 dq2 bs1 bs2))
    (hgrowFresh : ∀ selfPtr oldPtr pa sa,
      AbiCallOk onExit (pl.symAddr growOneDirEntrySym) ctx
        (unifiedRawVecGrowOneFreshSpec A selfPtr oldPtr 48 pa sa))
    (hgrowGrow : ∀ selfPtr oldPtr oldCap bs pa sa,
      AbiCallOk onExit (pl.symAddr growOneDirEntrySym) ctx
        (unifiedRawVecGrowOneGrowSpec A selfPtr oldPtr 48 oldCap bs pa sa)) :
    AbiCallOk onExit (pl.atomAddr dirPutStrAtom.id) ctx
      (unifiedDirPutStrSpec A dirPtr pathPtr keyPtr valVecPtr pathLen dqKey changed nameBytes valBytes physAvail slotsAvail) := by
  refine AtomSep.AbiCallOk.elim_post_bupd ?_
  refine abiCallOk_of_wpProgCall_gpr (P := dirPutStrProg) (ext := dirPutStrExt A) (tp := 0#64)
    (stackOf := dirPutStrStackOf A) (flavor := .sysv) (sym := 99) (ccId := 0) (nArgs := 4) (nRets := 0)
    (dirPutStr_linked A hpl hctx hdirPut hrt hbcmp hgrowFresh hgrowGrow)
    (show cliDirPutStr_ccTable.lookup 0 = some (aapcs64CallConv 4 0 0 0 false) by decide)
    (by dsimp only [dirPutStrStackOf, dirPutStrMaxCalleeStack, unifiedDirPutStrSpec]
        change 80 + (144 + max 64 (max A.allocStackNeed (max A.reallocStackNeed A.freeStackNeed))) ≤
          224 + max 64 (max A.allocStackNeed (max A.reallocStackNeed A.freeStackNeed)); omega)
    (abiGprPre (unifiedDirPutStrSpec A dirPtr pathPtr keyPtr valVecPtr pathLen dqKey changed nameBytes valBytes physAvail slotsAvail))
    (fun xs rs => |==> abiGprPost (unifiedDirPutStrSpec A dirPtr pathPtr keyPtr valVecPtr pathLen dqKey changed nameBytes valBytes physAvail slotsAvail) xs rs)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hLen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hLen
  dsimp only [abiGprPre, unifiedDirPutStrSpec, regsOfGprList]
  rw [AtomSep.sepConj_comm ctx, AtomSep.sepConj_assoc]
  apply pure_sepConj_elim_left
  rintro ⟨rfl, rfl, rfl, rfl, hkeyBnd, hnameMax, hgrowMax, hphys, hslots⟩
  have h63 := max_malloc_req_lt_pow63
  have hmaxLe := A.maxReq_le
  have hname63 : nameBytes.length < 2 ^ 63 := by omega
  prog_inline
  intro ab _
  refine Entails.trans (by sep_perm : _ ⊢ DirOwn A.Block x0 pathPtr pathLen .full changed ∗
    (ptsTo x1 dqKey nameBytes ∗ RustVecU8Own A.Block x3 .full valBytes ∗ A.Heap physAvail slotsAvail ∗ ctx)) ?_
  refine open_dirOwn fun cap bufPtr hdir40 hcapLe hcap63 h48cap63 hbufNe hbufAl8 hbufBnd => ?_
  simp only [↓reduceIte]
  let postGoal : List Val → SepProp := fun rets =>
    ProofLib.Arm64.V4.Bridges.matchGprList 0 rets
      (fun rs => |==> abiGprPost (unifiedDirPutStrSpec A x0 pathPtr x1 x3 pathLen dqKey changed nameBytes valBytes physAvail slotsAvail)
        [x0, x1, BitVec.ofNat 64 nameBytes.length, x3] rs)
  let pa1 := physAvail - A.optAllocPhys nameBytes.length
  let sa1 := slotsAvail - A.optAllocSlots nameBytes.length
  have hDonePost :
      (|==> (DirOwn A.Block x0 pathPtr pathLen .full (dirUpsert changed nameBytes valBytes) ∗
        ptsToUninit x3 24 ∗
        A.Heap (pa1 - Nat.max (A.allocPhys 192) (A.reallocPhys (48 * rawVecGrowOneCap changed.length)))
          (sa1 - Nat.max (A.allocSlots 192) (A.reallocSlots (48 * rawVecGrowOneCap changed.length))) ∗
        (ptsTo x1 dqKey nameBytes ∗ ctx))) ⊢ postGoal [] := by
    dsimp only [postGoal, ProofLib.Arm64.V4.Bridges.matchGprList, abiGprPost, unifiedDirPutStrSpec, regsOfGprList, pa1, sa1]
    refine AtomSep.bupd_mono ?_
    rw [Nat.sub_sub, Nat.sub_sub]; sep_cancel
  have hAt13 : ∀ (keyBuf : BitVec 64), keyBuf ≠ 0#64 → keyBuf.toNat + nameBytes.length ≤ 2 ^ 64 →
      dirLookup changed nameBytes = none →
      (ptsToU64 x0 .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (x0 + 8#64) .full bufPtr ∗
        ptsToU64 (x0 + 16#64) .full (BitVec.ofNat 64 changed.length) ∗
        ptsToU64 (x0 + 24#64) .full pathPtr ∗ ptsToU64 (x0 + 32#64) .full (BitVec.ofNat 64 pathLen) ∗
        (if cap = 0 then emp else
          DirEntrySliceOwn A.Block bufPtr .full changed ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * changed.length)) (48 * (cap - changed.length)) ∗
          A.Block bufPtr (48 * cap)) ∗
        ptsTo keyBuf .full nameBytes ∗
        (if nameBytes.length = 0 then emp else A.Block keyBuf nameBytes.length) ∗
        RustVecU8Own A.Block x3 .full valBytes ∗ A.Heap pa1 sa1 ∗
        ptsTo x1 dqKey nameBytes ∗ ctx) ⊢
        wpBlockTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased dirPutStrProg (dirPutStrExt A) { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (dirPutStrExt A) { tlsBase := 0#64 } cliDirPutStr_l2 ab
          postGoal postGoal (fun o _ => onExit o)
          13 [.int .w64 (BitVec.ofNat 64 nameBytes.length), .int .w64 x3, .int .w64 x0,
              .int .w64 keyBuf, .int .w64 (BitVec.ofNat 64 changed.length), .int .w64 bufPtr] := by
    intro keyBuf hkNe0 hkCapBnd hlook
    exact Entails.trans (by sep_perm)
      (dirPutStr_miss_at_13 A ab postGoal x0 pathPtr x3 keyBuf bufPtr pathLen cap pa1 sa1 changed nameBytes valBytes
        (ptsTo x1 dqKey nameBytes ∗ ctx)
        hdir40 hcapLe hcap63 h48cap63 hbufNe hbufAl8 hbufBnd hname63 hkNe0 hkCapBnd hgrowMax
        (by dsimp [pa1]; omega) (by dsimp [sa1]; omega) hlook hDonePost)
  have hAt5 : ∀ (keyBuf : BitVec 64), keyBuf ≠ 0#64 → keyBuf.toNat + nameBytes.length ≤ 2 ^ 64 →
      changed ≠ [] →
      (ptsToU64 x0 .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (x0 + 8#64) .full bufPtr ∗
        ptsToU64 (x0 + 16#64) .full (BitVec.ofNat 64 changed.length) ∗
        ptsToU64 (x0 + 24#64) .full pathPtr ∗ ptsToU64 (x0 + 32#64) .full (BitVec.ofNat 64 pathLen) ∗
        (if cap = 0 then emp else
          DirEntrySliceOwn A.Block bufPtr .full changed ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * changed.length)) (48 * (cap - changed.length)) ∗
          A.Block bufPtr (48 * cap)) ∗
        ptsTo keyBuf .full nameBytes ∗
        (if nameBytes.length = 0 then emp else A.Block keyBuf nameBytes.length) ∗
        RustVecU8Own A.Block x3 .full valBytes ∗ A.Heap pa1 sa1 ∗
        ptsTo x1 dqKey nameBytes ∗ ctx) ⊢
        wpBlockTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased dirPutStrProg (dirPutStrExt A) { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (dirPutStrExt A) { tlsBase := 0#64 } cliDirPutStr_l2 ab
          postGoal postGoal (fun o _ => onExit o)
          5 [.int .w64 (BitVec.ofNat 64 nameBytes.length), .int .w64 x3, .int .w64 x0,
             .int .w64 keyBuf, .int .w64 (BitVec.ofNat 64 changed.length), .int .w64 bufPtr] := by
    intro keyBuf hkNe0 hkCapBnd hchNe
    have hcapPos : cap ≠ 0 := by cases changed with | nil => exact False.elim (hchNe rfl) | cons _ _ => simp at hcapLe; omega
    simp only [hcapPos, ↓reduceIte]
    wp_erased_enter_l2
    prog_pure_n 7
    refine ProofLib.V4.Tactics.wpOps_nil_erased
      (A := ProofLib.Core.V5.progArch arm64V4Arch .erased dirPutStrProg (dirPutStrExt A) { tlsBase := 0#64 } (fun o _ => onExit o))
      (ProofLib.V4.Tactics.wpTerm_br_erased_eq
        (A := ProofLib.Core.V5.progArch arm64V4Arch .erased dirPutStrProg (dirPutStrExt A) { tlsBase := 0#64 } (fun o _ => onExit o)) rfl ?_)
    rw [mul48_shift_simple (by omega)]
    cases hlook : dirLookup changed nameBytes with
    | some oldVal =>
      have hlenUp := dirUpsert_length_of_lookup_some changed valBytes hlook
      refine Entails.trans (by sep_perm) (dirPutStr_scan_hit A ab postGoal x3 x0 keyBuf bufPtr changed.length pa1 sa1
        nameBytes valBytes oldVal hname63 hkNe0 hkCapBnd changed bufPtr
        (ptsToU64 x0 .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (x0 + 8#64) .full bufPtr ∗
          ptsToU64 (x0 + 16#64) .full (BitVec.ofNat 64 changed.length) ∗
          ptsToU64 (x0 + 24#64) .full pathPtr ∗ ptsToU64 (x0 + 32#64) .full (BitVec.ofNat 64 pathLen) ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * changed.length)) (48 * (cap - changed.length)) ∗
          A.Block bufPtr (48 * cap) ∗
          ptsTo x1 dqKey nameBytes ∗ ctx)
        hlook (by omega) (by omega) ?_)
      have hfold : (ptsToU64 x0 .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (x0 + 8#64) .full bufPtr ∗
          ptsToU64 (x0 + 16#64) .full (BitVec.ofNat 64 changed.length) ∗
          ptsToU64 (x0 + 24#64) .full pathPtr ∗ ptsToU64 (x0 + 32#64) .full (BitVec.ofNat 64 pathLen) ∗
          DirEntrySliceOwn A.Block bufPtr .full (dirUpsert changed nameBytes valBytes) ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * changed.length)) (48 * (cap - changed.length)) ∗
          A.Block bufPtr (48 * cap)) ⊢ DirOwn A.Block x0 pathPtr pathLen .full (dirUpsert changed nameBytes valBytes) := by
        rw [← hlenUp]
        exact fold_dirOwn_nonempty A.Block hdir40 (by omega) hcap63 h48cap63 hcapPos hbufNe hbufAl8 hbufBnd
      refine Entails.trans (AtomSep.bupd_mono ?_) hDonePost
      refine Entails.trans (by sep_rw [hfold]; sep_perm : _ ⊢ A.Heap pa1 sa1 ∗ _) ?_
      refine Entails.trans (AtomSep.sepConj_mono
        (A.Heap_mono
          (pa' := pa1 - Nat.max (A.allocPhys 192) (A.reallocPhys (48 * rawVecGrowOneCap changed.length)))
          (sa' := sa1 - Nat.max (A.allocSlots 192) (A.reallocSlots (48 * rawVecGrowOneCap changed.length)))
          (Nat.sub_le _ _) (Nat.sub_le _ _)) Entails.rfl) ?_
      sep_perm
    | none =>
      refine Entails.trans (by sep_perm) (dirPutStr_scan_miss A ab postGoal x3 x0 keyBuf bufPtr changed.length nameBytes
        hname63 hkCapBnd changed bufPtr
        (ptsToU64 x0 .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (x0 + 8#64) .full bufPtr ∗
          ptsToU64 (x0 + 16#64) .full (BitVec.ofNat 64 changed.length) ∗
          ptsToU64 (x0 + 24#64) .full pathPtr ∗ ptsToU64 (x0 + 32#64) .full (BitVec.ofNat 64 pathLen) ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * changed.length)) (48 * (cap - changed.length)) ∗
          A.Block bufPtr (48 * cap) ∗
          (if nameBytes.length = 0 then emp else A.Block keyBuf nameBytes.length) ∗
          RustVecU8Own A.Block x3 .full valBytes ∗ A.Heap pa1 sa1 ∗
          ptsTo x1 dqKey nameBytes ∗ ctx)
        hchNe hlook (by omega) (by omega) ?_)
      have h13 := hAt13 keyBuf hkNe0 hkCapBnd hlook
      simp only [hcapPos, ↓reduceIte] at h13
      exact Entails.trans (by sep_perm) h13
  wp_erased_enter_l2
  prog_steps_block
  by_cases hk0 : nameBytes.length = 0
  · have hnil : nameBytes = [] := List.eq_nil_of_length_eq_zero hk0
    subst hnil
    prog_branch_true
    wp_erased_enter_l2
    prog_steps_block
    have hpa1 : pa1 = physAvail := by dsimp [pa1]; unfold CliAllocIface.optAllocPhys; simp
    have hsa1 : sa1 = slotsAvail := by dsimp [sa1]; unfold CliAllocIface.optAllocSlots; simp
    cases hch : changed with
    | nil =>
      subst hch
      prog_branch_true
      refine Entails.trans ?_ (hAt13 1#64 (by decide) (by decide) (by simp [dirLookup]))
      rw [hpa1, hsa1]; simp only [ptsTo_nil, List.length_nil, ↓reduceIte]; sep_perm
    | cons kv rest =>
      subst hch
      have hch_ne0 : (BitVec.ofNat 64 (kv :: rest).length == 0#64) = false := by
        rw [Bool.eq_false_iff]; intro hz
        have := (ofNat64_eq_zero_iff (by omega)).mp hz; simp at this
      prog_branch_false
      refine Entails.trans ?_ (hAt5 1#64 (by decide) (by decide) (by simp))
      rw [hpa1, hsa1]; simp only [ptsTo_nil, List.length_nil, ↓reduceIte]; sep_perm
  · have hk_ne0 : (BitVec.ofNat 64 nameBytes.length == 0#64) = false := by
      rw [Bool.eq_false_iff]; intro hz
      have := (ofNat64_eq_zero_iff (by omega)).mp hz; omega
    prog_branch_false
    wp_erased_enter_l2
    prog_steps_block
    let F0 : SepProp :=
      ptsToU64 x0 .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (x0 + 8#64) .full bufPtr ∗
      ptsToU64 (x0 + 16#64) .full (BitVec.ofNat 64 changed.length) ∗
      ptsToU64 (x0 + 24#64) .full pathPtr ∗ ptsToU64 (x0 + 32#64) .full (BitVec.ofNat 64 pathLen) ∗
      (if cap = 0 then emp else
        DirEntrySliceOwn A.Block bufPtr .full changed ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * changed.length)) (48 * (cap - changed.length)) ∗
        A.Block bufPtr (48 * cap)) ∗
      ptsTo x1 dqKey nameBytes ∗ RustVecU8Own A.Block x3 .full valBytes ∗
      A.Heap physAvail slotsAvail ∗ ctx
    refine wpProgOps_call_ext_gpr0 (P := dirPutStrProg) (ext := dirPutStrExt A) (sym := 0) (cc := 1)
      (nArgs := 0) (xs := [])
      (preFn := abiGprPre rustNoAllocShimSpec) (postFn := abiGprPost rustNoAllocShimSpec)
      (F := F0) rfl (Or.inl ⟨rfl, rfl, rfl⟩) rfl rfl
      (by dsimp [abiGprPre, rustNoAllocShimSpec, regsOfGprList, F0]; sep_perm) ?_
    dsimp only [abiGprPost, rustNoAllocShimSpec, regsOfGprList, F0]
    prog_steps_block
    have hoptP : A.optAllocPhys nameBytes.length = A.allocPhys nameBytes.length := by
      unfold CliAllocIface.optAllocPhys; simp [hk0]
    have hoptS : A.optAllocSlots nameBytes.length = A.allocSlots nameBytes.length := by
      unfold CliAllocIface.optAllocSlots; simp [hk0]
    have hname_tn : (BitVec.ofNat 64 nameBytes.length).toNat = nameBytes.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    let F1 : SepProp :=
      ptsToU64 x0 .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (x0 + 8#64) .full bufPtr ∗
      ptsToU64 (x0 + 16#64) .full (BitVec.ofNat 64 changed.length) ∗
      ptsToU64 (x0 + 24#64) .full pathPtr ∗ ptsToU64 (x0 + 32#64) .full (BitVec.ofNat 64 pathLen) ∗
      (if cap = 0 then emp else
        DirEntrySliceOwn A.Block bufPtr .full changed ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * changed.length)) (48 * (cap - changed.length)) ∗
        A.Block bufPtr (48 * cap)) ∗
      ptsTo x1 dqKey nameBytes ∗ RustVecU8Own A.Block x3 .full valBytes ∗ ctx
    refine wpProgOps_call_ext_gpr1 (P := dirPutStrProg) (ext := dirPutStrExt A) (sym := 1) (cc := 2)
      (nArgs := 2) (xs := [BitVec.ofNat 64 nameBytes.length, 1#64])
      (preFn := abiGprPre (unifiedRdlAllocSpec A.Heap A.Block A.maxReq A.allocPhys A.allocSlots physAvail slotsAvail A.allocStackNeed))
      (postFn := abiGprPost (unifiedRdlAllocSpec A.Heap A.Block A.maxReq A.allocPhys A.allocSlots physAvail slotsAvail A.allocStackNeed))
      (F := F1) rfl (Or.inr (Or.inl ⟨rfl, rfl, physAvail, slotsAvail, rfl⟩)) rfl rfl
      (by
        dsimp [abiGprPre, unifiedRdlAllocSpec, regsOfGprList, F1]
        rw [hname_tn]
        refine Entails.trans ?_ (AtomSep.sepConj_mono (pure_sepConj_intro_left ?_ Entails.rfl) Entails.rfl)
        · sep_perm
        · rw [hoptP] at hphys; rw [hoptS] at hslots
          exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩) ?_
    intro keyBuf
    dsimp only [abiGprPost, unifiedRdlAllocSpec, regsOfGprList, F1]
    rw [hname_tn, AtomSep.sepConj_assoc]
    apply pure_sepConj_elim_left
    rintro ⟨hkNe0, _, _, hkCapBnd⟩
    prog_steps_block
    have hkb_ne0 : (keyBuf == 0#64) = false := by
      rw [Bool.eq_false_iff]; intro hz; exact hkNe0 (by simpa using hz)
    prog_branch_false
    wp_erased_enter_l2
    prog_steps_block
    let F2 : SepProp :=
      ptsToU64 x0 .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (x0 + 8#64) .full bufPtr ∗
      ptsToU64 (x0 + 16#64) .full (BitVec.ofNat 64 changed.length) ∗
      ptsToU64 (x0 + 24#64) .full pathPtr ∗ ptsToU64 (x0 + 32#64) .full (BitVec.ofNat 64 pathLen) ∗
      (if cap = 0 then emp else
        DirEntrySliceOwn A.Block bufPtr .full changed ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * changed.length)) (48 * (cap - changed.length)) ∗
        A.Block bufPtr (48 * cap)) ∗
      A.Block keyBuf nameBytes.length ∗ RustVecU8Own A.Block x3 .full valBytes ∗
      A.Heap (physAvail - A.allocPhys nameBytes.length) (slotsAvail - A.allocSlots nameBytes.length) ∗ ctx
    refine wpProgOps_call_ext_gpr1 (P := dirPutStrProg) (ext := dirPutStrExt A) (sym := 2) (cc := 3)
      (nArgs := 3) (xs := [keyBuf, x1, BitVec.ofNat 64 nameBytes.length])
      (preFn := abiGprPre (memcpyUninitSpec dqKey nameBytes))
      (postFn := abiGprPost (memcpyUninitSpec dqKey nameBytes))
      (F := F2) rfl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, dqKey, nameBytes, rfl⟩))) rfl rfl
      (by
        dsimp [abiGprPre, memcpyUninitSpec, regsOfGprList, F2]
        rw [hname_tn]
        refine Entails.trans ?_ (AtomSep.sepConj_mono (pure_sepConj_intro_left ?_ Entails.rfl) Entails.rfl)
        · sep_perm
        · exact ⟨rfl, hkCapBnd, hkeyBnd⟩) ?_
    intro _
    dsimp only [abiGprPost, memcpyUninitSpec, regsOfGprList, F2]
    prog_steps_block
    have hpa1 : physAvail - A.allocPhys nameBytes.length = pa1 := by dsimp [pa1]; rw [hoptP]
    have hsa1 : slotsAvail - A.allocSlots nameBytes.length = sa1 := by dsimp [sa1]; rw [hoptS]
    cases hch : changed with
    | nil =>
      subst hch
      prog_branch_false
      wp_erased_enter_l2
      refine ProofLib.V4.Tactics.wpOps_nil_erased
        (A := ProofLib.Core.V5.progArch arm64V4Arch .erased dirPutStrProg (dirPutStrExt A) { tlsBase := 0#64 } (fun o _ => onExit o))
        (ProofLib.V4.Tactics.wpTerm_br_erased_eq
          (A := ProofLib.Core.V5.progArch arm64V4Arch .erased dirPutStrProg (dirPutStrExt A) { tlsBase := 0#64 } (fun o _ => onExit o)) rfl ?_)
      refine Entails.trans ?_ (hAt13 keyBuf hkNe0 hkCapBnd (by simp [dirLookup]))
      rw [hpa1, hsa1]; simp only [hk0, ↓reduceIte]; sep_cancel
    | cons kv rest =>
      subst hch
      have hch_ne0 : (BitVec.ofNat 64 (kv :: rest).length != 0#64) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro hz
        have := (ofNat64_eq_zero_iff (n := (kv :: rest).length) (by omega)).mp (by rw [hz]; rfl)
        simp at this
      prog_branch_true
      refine Entails.trans ?_ (hAt5 keyBuf hkNe0 hkCapBnd (by simp))
      rw [hpa1, hsa1]; simp only [hk0, ↓reduceIte]; sep_cancel

end

section
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl}
  {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
  {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
  {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
  {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}

theorem dir_put_str_atom_ok (dirPtr pathPtr keyPtr valVecPtr : BitVec 64) (pathLen : Nat) (dqKey : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes valBytes : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl) (hdirPut : ctx ⊢ CliStoresDirPutCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) :
    AbiCallOk onExit (pl.atomAddr dirPutStrAtom.id) ctx
      (dirPutStrSpec m dirPtr pathPtr keyPtr valVecPtr pathLen dqKey changed nameBytes valBytes physAvail slotsAvail) := by
  let A := CliAllocIface.ofMallocng m m.mallocStackNeed (Nat.max 64 m.reallocStackNeed) m.freeStackNeed
    (fun pa sa => rust_alloc_in_runtime_ctx m pa sa hpl.runtime hext.runtimeCtx hext.mallocCtx)
    (fun ptr bs o pa sa => rust_realloc_in_runtime_ctx m ptr bs o pa sa hpl.runtime hext.runtimeCtx hext.mallocCtx)
    (fun ptr req pa sa => rust_dealloc_block_in_runtime_ctx m ptr req pa sa hpl.runtime hext.runtimeCtx hext.mallocCtx)
  refine AbiCallOk.conseq
    (spec := unifiedDirPutStrSpec A dirPtr pathPtr keyPtr valVecPtr pathLen dqKey changed nameBytes valBytes physAvail slotsAvail)
    (by dsimp only [unifiedDirPutStrSpec, dirPutStrSpec, A, CliAllocIface.ofMallocng]
        change 224 + max 64 (max m.mallocStackNeed (max (max 64 m.reallocStackNeed) m.freeStackNeed)) ≤
          224 + max 64 (max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)); omega)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (dir_put_str_gen_ok A dirPtr pathPtr keyPtr valVecPtr pathLen dqKey changed nameBytes valBytes physAvail slotsAvail
      hpl hctx hdirPut hext.runtimeCtx
      (fun p1 p2 dq1 dq2 bs1 bs2 => hext.runtime.bcmp_ok p1 p2 dq1 dq2 bs1 bs2 hext.runtimeCtx)
      (fun s o pa sa => stores_grow_one_dir_entry_fresh_sym_ok m s o pa sa hpl hctx hext.runtimeCtx hext.mallocCtx)
      (fun s o oc bs pa sa => stores_grow_one_dir_entry_grow_sym_ok m s o oc bs pa sa hpl hctx hext.runtimeCtx hext.mallocCtx))

theorem dir_put_str_ok (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl) (hdirPut : ctx ⊢ CliStoresDirPutCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) :
    ∀ dirPtr pathPtr kPtr vPtr pl_len dqK ch nm v pa sa,
      AbiCallOk onExit (pl.atomAddr dirPutStrAtom.id) ctx (dirPutStrSpec m dirPtr pathPtr kPtr vPtr pl_len dqK ch nm v pa sa) :=
  fun dirPtr pathPtr kPtr vPtr pl_len dqK ch nm v pa sa => dir_put_str_atom_ok dirPtr pathPtr kPtr vPtr pl_len dqK ch nm v pa sa hpl hctx hdirPut hext

/-! ## 2. `Dir::get` In-Memory Hit (`dir_get_hit_ok`, V5) -/

theorem pack_ok_vec_sret (block : BitVec 64 → Nat → SepProp) {sretPtr outBuf : BitVec 64} {cap : Nat} {bs pad16 : List (BitVec 8)}
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hpad : pad16.length = 16) (hle : bs.length ≤ cap) (hc63 : cap < 2 ^ 63)
    (hne : outBuf ≠ 0#64) (hbnd : outBuf.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 sretPtr .full resultOkNeg2Word ∗ ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (sretPtr + 16#64) .full outBuf ∗ ptsToU64 (sretPtr + 24#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo outBuf .full bs ∗ VecU8Tail block cap outBuf .full bs ∗ ptsTo (sretPtr + 32#64) .full pad16) ⊢
      ResultNeg2AnyErrOwn block 24 (RustVecU8Own block) sretPtr .full (some bs) := by
  have hs8 : (sretPtr + 8#64).toNat + 24 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  rw [show sretPtr + 16#64 = (sretPtr + 8#64) + 8#64 by bv_omega, show sretPtr + 24#64 = (sretPtr + 8#64) + 16#64 by bv_omega]
  sep_rw [rustVecU8Own_close_slice block hs8 hle hc63 hne hbnd]; unfold ResultNeg2AnyErrOwn
  refine Entails.trans ?_ (sepExists_intro _ pad16); refine pure_sepConj_intro_left ⟨hsret48, by decide, hpad⟩ ?_
  rw [show sretPtr + BitVec.ofNat 64 (8 + 24) = sretPtr + 32#64 from rfl]; sep_cancel

private abbrev dirGetSymAddr (pl : LinkPlacement) : SymId → BitVec 64 :=
  symAddrOfHints cliDirGet_hints pl (pl.atomAddr dirGetAtom.id)

private abbrev dirGetStackOf (m : MallocngIface onExit pl) : SymId → Nat
  | 2 => m.mallocStackNeed
  | 99 => 112 + m.mallocStackNeed
  | _ => 0

private def dirGetExt (pl : LinkPlacement) (m : MallocngIface onExit pl) : Arm64EnvCtx where
  symAddr := dirGetSymAddr pl
  callConvs := cliDirGet_ccTable
  callsInd := fun _ _ _ => False
  calls s cId sp :=
    (s = 0 ∧ cId = 1 ∧ ∃ p1 p2 dq1 dq2 bs1 bs2, sp = abiToV4Gpr 1 3 1 (bcmpSpec p1 p2 dq1 dq2 bs1 bs2)) ∨
    (s = 1 ∧ cId = 2 ∧ sp = abiToV4Gpr 2 0 0 rustNoAllocShimSpec) ∨
    (s = 2 ∧ cId = 3 ∧ ∃ pa sa, sp = abiToV4Gpr 3 2 1 (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed)) ∨
    (s = 3 ∧ cId = 1 ∧ ∃ dq srcBs, sp = abiToV4Gpr 1 3 1 (memcpyUninitSpec dq srcBs))

private abbrev dirGetProg : MidProg :=
  MidProg.add MidProg.empty 99
    { fn := cliDirGet_l2, cc := 0, abPred := FrameChunksAbLayout cliDirGet_hints.frameSize cliDirGet_hints.chunks }

private theorem dirGet_linked (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) :
    Arm64ProgLinked onExit ctx dirGetProg (dirGetExt pl m) (dirGetStackOf m) .sysv := by
  have hcode : ctx ⊢ CodeAtomLoaded dirGetAtom pl := Entails.trans hctx (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel)
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl := Entails.trans hctx (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded dirGetAtom pl := ctx_entails_no_veneers (hpl.no_veneers dirGetAtom.id)
  have hExt : Arm64ExtSound onExit ctx (dirGetExt pl m) (dirGetStackOf m) .sysv := by
    intro s cId c sig sp hcall hcc hsig
    rcases hcall with ⟨rfl, rfl, p1, p2, dq1, dq2, bs1, bs2, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, pa, sa, rfl⟩ |
      ⟨rfl, rfl, dq, srcBs, rfl⟩
    · have hlu : cliDirGet_ccTable.lookup 1 = some (aapcs64CallConv 3 1 0 0 false) := by decide
      change cliDirGet_ccTable.lookup 1 = some c at hcc; rw [hlu] at hcc; injection hcc with hc; subst hc
      have hs : sig = AtomSep.ABI.V2.CallSig.c 3 1 0 .sysv := (Option.some.inj (by rw [← hsig]; rfl)).symm
      subst hs
      have haddr : (dirGetExt pl m).symAddr 0 = pl.symAddr "bcmp" := by
        change pl.symAddr "bcmp" + 0#64 = _; exact BitVec.add_zero _
      rw [haddr]
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (hext.runtime.bcmp_ok p1 p2 dq1 dq2 bs1 bs2 hext.runtimeCtx)
    · have hlu : cliDirGet_ccTable.lookup 2 = some (aapcs64CallConv 0 0 0 0 false) := by decide
      change cliDirGet_ccTable.lookup 2 = some c at hcc; rw [hlu] at hcc; injection hcc with hc; subst hc
      have hs : sig = AtomSep.ABI.V2.CallSig.c 0 0 0 .sysv := (Option.some.inj (by rw [← hsig]; rfl)).symm
      subst hs
      have haddr : (dirGetExt pl m).symAddr 1 = pl.symAddr rustNoAllocShimSym := by
        change pl.symAddr rustNoAllocShimSym + 0#64 = _; exact BitVec.add_zero _
      rw [haddr]
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (rust_no_alloc_shim_in_runtime_ctx hpl.runtime hext.runtimeCtx)
    · have hlu : cliDirGet_ccTable.lookup 3 = some (aapcs64CallConv 2 1 0 0 false) := by decide
      change cliDirGet_ccTable.lookup 3 = some c at hcc; rw [hlu] at hcc; injection hcc with hc; subst hc
      have hs : sig = AtomSep.ABI.V2.CallSig.c 2 1 m.mallocStackNeed .sysv := (Option.some.inj (by rw [← hsig]; rfl)).symm
      subst hs
      have haddr : (dirGetExt pl m).symAddr 2 = pl.symAddr rustAllocSym := by
        change pl.symAddr rustAllocSym + 0#64 = _; exact BitVec.add_zero _
      rw [haddr]
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (rust_alloc_in_runtime_ctx m pa sa hpl.runtime hext.runtimeCtx hext.mallocCtx)
    · have hlu : cliDirGet_ccTable.lookup 1 = some (aapcs64CallConv 3 1 0 0 false) := by decide
      change cliDirGet_ccTable.lookup 1 = some c at hcc; rw [hlu] at hcc; injection hcc with hc; subst hc
      have hs : sig = AtomSep.ABI.V2.CallSig.c 3 1 0 .sysv := (Option.some.inj (by rw [← hsig]; rfl)).symm
      subst hs
      have haddr : (dirGetExt pl m).symAddr 3 = pl.symAddr "memcpy" := by
        change pl.symAddr "memcpy" + 0#64 = _; exact BitVec.add_zero _
      rw [haddr]
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (AtomSep.AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dq srcBs hpl.runtime.sym_memcpy))
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) (cc := cliDirGet_cc)
    (show cliDirGet_ccTable.lookup 0 = some cliDirGet_cc by decide) ?_
  intro envCtx hSym _ hConv hCalls
  refine cliDirGet_lowerSoundWith onExit pl ctx envCtx m.mallocStackNeed (fun d => dirGetStackOf m d.sym) hcode hven ?_ ?_ ?_ ?_
  · intro d hd
    simp [cliDirGet_hints] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [dirGetStackOf]
  · intro desc calleeCc sig spec hmem hcc hsig hcall
    have hsym_eq : pl.resolveTarget desc.target desc.addend = (dirGetExt pl m).symAddr desc.sym := by
      simp [cliDirGet_hints] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hfl : desc.flavor = .sysv := by
      simp [cliDirGet_hints] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [hsym_eq]; rw [hfl] at hsig
    refine ⟨?_, hCalls desc.sym desc.ccId calleeCc sig spec (by simpa [dirGetExt] using hcc) hsig hcall⟩
    simp [cliDirGet_hints] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro desc hmem
    rw [hSym]; simp [cliDirGet_hints] at hmem
    rcases hmem with rfl | rfl <;> rfl
  · intro desc hmem
    rw [hSym]; simp [cliDirGet_hints] at hmem
    rcases hmem with rfl
    change _ + 0#64 = _; exact BitVec.add_zero _

private theorem dirGet_hit_finish (ab : ProofLib.V4.AllocaId → BitVec 64)
    (post : List Val → SepProp) (sretPtr elemPtr : BitVec 64) (dqDir : Dfrac)
    (valBytes pad16 : List (BitVec 8)) (physAvail slotsAvail : Nat) (F : SepProp)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hpad16 : pad16.length = 16)
    (hvMax : valBytes.length ≤ MAX_MALLOC_REQ)
    (hphys : optAllocPhysCost valBytes.length ≤ physAvail)
    (hslots : optAllocSlotsCost valBytes.length ≤ slotsAvail)
    (hDone : (RustVecU8Own m.Block (elemPtr + 24#64) dqDir valBytes ∗
        ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full (some valBytes) ∗
        m.Heap (physAvail - optAllocPhysCost valBytes.length) (slotsAvail - optAllocSlotsCost valBytes.length) ∗ F) ⊢
        post []) :
    (RustVecU8Own m.Block (elemPtr + 24#64) dqDir valBytes ∗ ptsToUninit sretPtr 32 ∗
      ptsTo (sretPtr + 32#64) .full pad16 ∗ m.Heap physAvail slotsAvail ∗ F) ⊢
      wpBlockTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased dirGetProg (dirGetExt pl m) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (dirGetExt pl m) { tlsBase := 0#64 } cliDirGet_l2 ab
        (fun rets => |==> post rets) (fun rets => |==> post rets) (fun o _ => onExit o)
        5 [.int .w64 sretPtr, .int .w64 (elemPtr + 40#64)] := by
  have h63 := max_malloc_req_lt_pow63
  have hfin17 : ∀ (outBuf : BitVec 64), outBuf ≠ 0#64 → outBuf.toNat + valBytes.length ≤ 2 ^ 64 →
      (RustVecU8Own m.Block (elemPtr + 24#64) dqDir valBytes ∗ ptsToUninit sretPtr 32 ∗
        ptsTo (sretPtr + 32#64) .full pad16 ∗
        ptsTo outBuf .full valBytes ∗ VecU8Tail m.Block valBytes.length outBuf .full valBytes ∗
        m.Heap (physAvail - optAllocPhysCost valBytes.length) (slotsAvail - optAllocSlotsCost valBytes.length) ∗ F) ⊢
        wpBlockTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased dirGetProg (dirGetExt pl m) { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (dirGetExt pl m) { tlsBase := 0#64 } cliDirGet_l2 ab
          (fun rets => |==> post rets) (fun rets => |==> post rets) (fun o _ => onExit o)
          17 [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 valBytes.length), .int .w64 outBuf] := by
    intro outBuf houtNe houtBnd
    rw [ptsToUninit_32_split sretPtr]
    wp_erased_enter_l2
    prog_steps_block; prog_enter; prog_steps_block
    refine Entails.trans ?_ (AtomSep.bupd_intro _)
    have hu64 : ∀ a v, ptsTo a .full (Val.encodeLE .w64 (.int .w64 v)) = ptsToU64 a .full v := fun _ _ => rfl
    simp only [hu64]
    refine Entails.trans ?_ hDone
    have hpack := pack_ok_vec_sret m.Block hsret48 hpad16 (Nat.le_refl _) (by omega) houtNe houtBnd
    sep_rw [hpack]; sep_perm
  refine open_vec_slice fun vCap vBuf hv24 hvLe hv63 hvNe hvBnd hvLenBnd => ?_
  rw [show (elemPtr + 24#64) + 16#64 = elemPtr + 40#64 by bv_omega,
      show (elemPtr + 24#64) + 8#64 = elemPtr + 32#64 by bv_omega]
  wp_erased_enter_l2
  prog_steps_block
  by_cases hv0 : valBytes.length = 0
  · have hvnil : valBytes = [] := List.eq_nil_of_length_eq_zero hv0
    subst hvnil
    prog_branch_true
    wp_erased_enter_l2
    prog_pure_n 1
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Core.V5.progArch arm64V4Arch .erased dirGetProg (dirGetExt pl m) { tlsBase := 0#64 } (fun o _ => onExit o))
      (ProofLib.V4.Tactics.wpTerm_br_erased_eq (A := ProofLib.Core.V5.progArch arm64V4Arch .erased dirGetProg (dirGetExt pl m) { tlsBase := 0#64 } (fun o _ => onExit o)) rfl ?_)
    have hclose : (ptsToU64 (elemPtr + 24#64) dqDir (BitVec.ofNat 64 vCap) ∗
        ptsToU64 (elemPtr + 32#64) dqDir vBuf ∗ ptsToU64 (elemPtr + 40#64) dqDir (BitVec.ofNat 64 0) ∗
        ptsTo vBuf dqDir [] ∗ VecU8Tail m.Block vCap vBuf dqDir []) ⊢
        RustVecU8Own m.Block (elemPtr + 24#64) dqDir [] := by
      rw [show elemPtr + 32#64 = (elemPtr + 24#64) + 8#64 by bv_omega,
          show elemPtr + 40#64 = (elemPtr + 24#64) + 16#64 by bv_omega]
      exact rustVecU8Own_close_slice m.Block hv24 hvLe hv63 hvNe hvBnd
    have hout_emp : emp ⊢ (ptsTo 1#64 .full [] ∗ VecU8Tail m.Block 0 1#64 .full []) := by
      rw [ptsTo_nil]; unfold VecU8Tail; simp only [↓reduceIte, AtomSep.emp_sepConj]; exact Entails.rfl
    refine Entails.trans ?_ (hfin17 1#64 (by decide) (by decide))
    simp only [List.length_nil, optAllocPhysCost, optAllocSlotsCost, ↓reduceIte, Nat.sub_zero]
    sep_rw [hclose]
    refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) ?_
    sep_rw [hout_emp]; sep_perm
  · have hv_tn : (BitVec.ofNat 64 valBytes.length).toNat = valBytes.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hv_ne0 : (BitVec.ofNat 64 valBytes.length == 0#64) = false := by
      rw [Bool.eq_false_iff]; intro hz; have := (ofNat64_eq_zero_iff (by omega)).mp hz; omega
    prog_branch_false
    wp_erased_enter_l2
    prog_steps_block
    let F0 : SepProp :=
      ptsToU64 (elemPtr + 24#64) dqDir (BitVec.ofNat 64 vCap) ∗
      ptsToU64 (elemPtr + 32#64) dqDir vBuf ∗
      ptsToU64 (elemPtr + 40#64) dqDir (BitVec.ofNat 64 valBytes.length) ∗
      ptsTo vBuf dqDir valBytes ∗
      VecU8Tail m.Block vCap vBuf dqDir valBytes ∗
      ptsToUninit sretPtr 32 ∗ ptsTo (sretPtr + 32#64) .full pad16 ∗ m.Heap physAvail slotsAvail ∗ F
    refine wpProgOps_call_ext_gpr0 (P := dirGetProg) (ext := dirGetExt pl m) (sym := 1) (cc := 2)
      (nArgs := 0) (xs := []) (preFn := abiGprPre rustNoAllocShimSpec) (postFn := abiGprPost rustNoAllocShimSpec)
      (F := F0) rfl (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) rfl rfl
      (by dsimp [abiGprPre, rustNoAllocShimSpec, regsOfGprList, F0]; sep_perm) ?_
    dsimp only [abiGprPost, rustNoAllocShimSpec, regsOfGprList, F0]
    prog_steps_block
    have hpc : optAllocPhysCost valBytes.length = mallocPhysCost valBytes.length := by
      unfold optAllocPhysCost; simp [hv0]
    have hsc : optAllocSlotsCost valBytes.length = mallocSlotsCost valBytes.length := by
      unfold optAllocSlotsCost; simp [hv0]
    let F1 : SepProp :=
      ptsToU64 (elemPtr + 24#64) dqDir (BitVec.ofNat 64 vCap) ∗
      ptsToU64 (elemPtr + 32#64) dqDir vBuf ∗
      ptsToU64 (elemPtr + 40#64) dqDir (BitVec.ofNat 64 valBytes.length) ∗
      ptsTo vBuf dqDir valBytes ∗
      VecU8Tail m.Block vCap vBuf dqDir valBytes ∗
      ptsToUninit sretPtr 32 ∗ ptsTo (sretPtr + 32#64) .full pad16 ∗ F
    refine wpProgOps_call_ext_gpr1 (P := dirGetProg) (ext := dirGetExt pl m) (sym := 2) (cc := 3)
      (nArgs := 2) (xs := [BitVec.ofNat 64 valBytes.length, 1#64])
      (preFn := abiGprPre (rdlAllocSpec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed))
      (postFn := abiGprPost (rdlAllocSpec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed))
      (F := F1) rfl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, physAvail, slotsAvail, rfl⟩))) rfl rfl
      (by
        dsimp [abiGprPre, rdlAllocSpec, regsOfGprList, F1]
        rw [hv_tn]
        refine Entails.trans ?_ (AtomSep.sepConj_mono (pure_sepConj_intro_left ?_ Entails.rfl) Entails.rfl)
        · sep_perm
        · refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩) ?_
    intro outBuf
    dsimp only [abiGprPost, rdlAllocSpec, regsOfGprList, F1]
    rw [hv_tn, AtomSep.sepConj_assoc]
    apply pure_sepConj_elim_left
    rintro ⟨houtNe, houtAl, _, houtBnd⟩
    prog_steps_block
    have hout_ne0 : (outBuf == 0#64) = false := by
      rw [Bool.eq_false_iff]; intro hz; exact houtNe (by simpa using hz)
    prog_branch_false
    wp_erased_enter_l2
    prog_steps_block
    let F2 : SepProp :=
      ptsToU64 (elemPtr + 24#64) dqDir (BitVec.ofNat 64 vCap) ∗
      ptsToU64 (elemPtr + 32#64) dqDir vBuf ∗
      ptsToU64 (elemPtr + 40#64) dqDir (BitVec.ofNat 64 valBytes.length) ∗
      VecU8Tail m.Block vCap vBuf dqDir valBytes ∗
      ptsToUninit sretPtr 32 ∗ ptsTo (sretPtr + 32#64) .full pad16 ∗ m.Block outBuf valBytes.length ∗
      m.Heap (physAvail - mallocPhysCost valBytes.length) (slotsAvail - mallocSlotsCost valBytes.length) ∗ F
    refine wpProgOps_call_ext_gpr1 (P := dirGetProg) (ext := dirGetExt pl m) (sym := 3) (cc := 1)
      (nArgs := 3) (xs := [outBuf, vBuf, BitVec.ofNat 64 valBytes.length])
      (preFn := abiGprPre (memcpyUninitSpec dqDir valBytes))
      (postFn := abiGprPost (memcpyUninitSpec dqDir valBytes))
      (F := F2) rfl (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, dqDir, valBytes, rfl⟩))) rfl rfl
      (by
        dsimp [abiGprPre, memcpyUninitSpec, regsOfGprList, F2]
        rw [hv_tn]
        refine Entails.trans ?_ (AtomSep.sepConj_mono (pure_sepConj_intro_left ?_ Entails.rfl) Entails.rfl)
        · sep_perm
        · exact ⟨rfl, houtBnd, hvLenBnd⟩) ?_
    intro _
    dsimp only [abiGprPost, memcpyUninitSpec, regsOfGprList, F2]
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Core.V5.progArch arm64V4Arch .erased dirGetProg (dirGetExt pl m) { tlsBase := 0#64 } (fun o _ => onExit o))
      (ProofLib.V4.Tactics.wpTerm_br_erased_eq (A := ProofLib.Core.V5.progArch arm64V4Arch .erased dirGetProg (dirGetExt pl m) { tlsBase := 0#64 } (fun o _ => onExit o)) rfl ?_)
    have hclose : (ptsToU64 (elemPtr + 24#64) dqDir (BitVec.ofNat 64 vCap) ∗
        ptsToU64 (elemPtr + 32#64) dqDir vBuf ∗ ptsToU64 (elemPtr + 40#64) dqDir (BitVec.ofNat 64 valBytes.length) ∗
        ptsTo vBuf dqDir valBytes ∗ VecU8Tail m.Block vCap vBuf dqDir valBytes) ⊢
        RustVecU8Own m.Block (elemPtr + 24#64) dqDir valBytes := by
      rw [show elemPtr + 32#64 = (elemPtr + 24#64) + 8#64 by bv_omega,
          show elemPtr + 40#64 = (elemPtr + 24#64) + 16#64 by bv_omega]
      exact rustVecU8Own_close_slice m.Block hv24 hvLe hv63 hvNe hvBnd
    have htail : m.Block outBuf valBytes.length ⊢ VecU8Tail m.Block valBytes.length outBuf .full valBytes := by
      unfold VecU8Tail; simp only [hv0, ↓reduceIte, Nat.sub_self, ptsToUninit_zero]; sep_perm
    refine Entails.trans ?_ (hfin17 outBuf houtNe houtBnd)
    rw [hpc, hsc]
    sep_rw [hclose]; sep_rw [htail]; sep_perm

private theorem dirGet_scan_hit (ab : ProofLib.V4.AllocaId → BitVec 64)
    (post : List Val → SepProp) (sretPtr dirPtr namePtr : BitVec 64) (dqDir dqName : Dfrac)
    (nameBytes valBytes pad16 : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hpad16 : pad16.length = 16)
    (hname63 : nameBytes.length < 2 ^ 63)
    (hnBnd : namePtr.toNat + nameBytes.length ≤ 2 ^ 64) (hvMax : valBytes.length ≤ MAX_MALLOC_REQ)
    (hphys : optAllocPhysCost valBytes.length ≤ physAvail)
    (hslots : optAllocSlotsCost valBytes.length ≤ slotsAvail) :
    ∀ (xs : List (List (BitVec 8) × List (BitVec 8))) (elemPtr : BitVec 64) (F : SepProp),
      dirLookup xs nameBytes = some valBytes →
      elemPtr.toNat + 48 * xs.length ≤ 2 ^ 64 →
      48 * xs.length < 2 ^ 63 →
      ((DirEntrySliceOwn m.Block elemPtr dqDir xs ∗ ptsTo namePtr dqName nameBytes ∗
        ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full (some valBytes) ∗
        m.Heap (physAvail - optAllocPhysCost valBytes.length) (slotsAvail - optAllocSlotsCost valBytes.length) ∗ F) ⊢ post []) →
      (DirEntrySliceOwn m.Block elemPtr dqDir xs ∗ ptsTo namePtr dqName nameBytes ∗
        ptsToUninit sretPtr 32 ∗ ptsTo (sretPtr + 32#64) .full pad16 ∗ m.Heap physAvail slotsAvail ∗ F) ⊢
        wpBlockTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased dirGetProg (dirGetExt pl m) { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (dirGetExt pl m) { tlsBase := 0#64 } cliDirGet_l2 ab
          (fun rets => |==> post rets) (fun rets => |==> post rets) (fun o _ => onExit o)
          3 [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 nameBytes.length), .int .w64 dirPtr,
             .int .w64 namePtr, .int .w64 (elemPtr + 40#64), .int .w64 (BitVec.ofNat 64 (48 * xs.length))] := by
  intro xs; induction xs with
  | nil => intro _ _ h; simp [dirLookup] at h
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    intro elemPtr F hlook heBnd h48 hDone
    rw [dirEntrySliceOwn_cons] at hDone ⊢
    rw [AtomSep.sepConj_assoc]
    refine open_vec_slice fun kCap kBuf hk24 hkLe hk63 hkNe hkBnd hkLenBnd => ?_
    have hcloseK : (ptsToU64 elemPtr dqDir (BitVec.ofNat 64 kCap) ∗
        ptsToU64 (elemPtr + 8#64) dqDir kBuf ∗ ptsToU64 (elemPtr + 16#64) dqDir (BitVec.ofNat 64 k.length) ∗
        ptsTo kBuf dqDir k ∗ VecU8Tail m.Block kCap kBuf dqDir k) ⊢
        RustVecU8Own m.Block elemPtr dqDir k :=
      rustVecU8Own_close_slice m.Block hk24 hkLe hk63 hkNe hkBnd
    have hstep_next : k ≠ nameBytes →
        (RustVecU8Own m.Block elemPtr dqDir k ∗ RustVecU8Own m.Block (elemPtr + 24#64) dqDir v ∗
          DirEntrySliceOwn m.Block (elemPtr + 48#64) dqDir rest ∗ ptsTo namePtr dqName nameBytes ∗
          ptsToUninit sretPtr 32 ∗ ptsTo (sretPtr + 32#64) .full pad16 ∗ m.Heap physAvail slotsAvail ∗ F) ⊢
          wpBlockTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased dirGetProg (dirGetExt pl m) { tlsBase := 0#64 } (fun o _ => onExit o))
            .erased (dirGetExt pl m) { tlsBase := 0#64 } cliDirGet_l2 ab
            (fun rets => |==> post rets) (fun rets => |==> post rets) (fun o _ => onExit o)
            2 [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 nameBytes.length), .int .w64 dirPtr,
               .int .w64 namePtr, .int .w64 (elemPtr + 40#64), .int .w64 (BitVec.ofNat 64 (48 * ((k, v) :: rest).length))] := by
      intro hkne
      have hlookR : dirLookup rest nameBytes = some valBytes := by
        simpa [dirLookup, hkne] using hlook
      have hrestPos : rest.length ≠ 0 := by
        intro h0; have := List.eq_nil_of_length_eq_zero h0; subst this; simp [dirLookup] at hlookR
      wp_erased_enter_l2
      prog_steps_block
      have hsub : BitVec.ofNat 64 (48 * ((k, v) :: rest).length) - 48#64 = BitVec.ofNat 64 (48 * rest.length) := by
        have := sub48_ofNat64 (n := ((k, v) :: rest).length) (by simp) (by omega)
        simpa [List.length_cons] using this
      have hne48 : (BitVec.ofNat 64 (48 * ((k, v) :: rest).length) == 48#64) = false := by
        rw [Bool.eq_false_iff]; intro hz
        have hz' : BitVec.ofNat 64 (48 * ((k, v) :: rest).length) = 48#64 := by simpa using hz
        have h1 : 48 * ((k, v) :: rest).length = 48 := by
          have := congrArg BitVec.toNat hz'
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 48 * ((k, v) :: rest).length < 2 ^ 64)] at this
          simpa using this
        simp at h1; subst h1; exact hrestPos rfl
      prog_branch_false
      rw [hsub, show elemPtr + 88#64 = (elemPtr + 48#64) + 40#64 by bv_omega]
      have hnext := next_entry_bnd (by simp at heBnd; omega : elemPtr.toNat + 48 * (rest.length + 1) ≤ 2 ^ 64)
      refine Entails.trans (by sep_perm) (ih (elemPtr + 48#64)
        (RustVecU8Own m.Block elemPtr dqDir k ∗ RustVecU8Own m.Block (elemPtr + 24#64) dqDir v ∗ F)
        hlookR hnext (by simp at h48; omega)
        (Entails.trans (by sep_perm) hDone))
    wp_erased_enter_l2
    prog_steps_block
    by_cases hlenEq : k.length = nameBytes.length
    · have hbvEq : BitVec.ofNat 64 k.length = BitVec.ofNat 64 nameBytes.length := by rw [hlenEq]
      prog_branch_false
      wp_erased_enter_l2
      prog_steps_block
      let Fb : SepProp :=
        ptsToU64 elemPtr dqDir (BitVec.ofNat 64 kCap) ∗
        ptsToU64 (elemPtr + 8#64) dqDir kBuf ∗
        ptsToU64 (elemPtr + 16#64) dqDir (BitVec.ofNat 64 k.length) ∗
        VecU8Tail m.Block kCap kBuf dqDir k ∗
        RustVecU8Own m.Block (elemPtr + 24#64) dqDir v ∗
        DirEntrySliceOwn m.Block (elemPtr + 48#64) dqDir rest ∗
        ptsToUninit sretPtr 32 ∗ ptsTo (sretPtr + 32#64) .full pad16 ∗ m.Heap physAvail slotsAvail ∗ F
      refine wpProgOps_call_ext_gpr1 (P := dirGetProg) (ext := dirGetExt pl m) (sym := 0) (cc := 1)
        (nArgs := 3) (xs := [kBuf, namePtr, BitVec.ofNat 64 nameBytes.length])
        (preFn := abiGprPre (bcmpSpec kBuf namePtr dqDir dqName k nameBytes))
        (postFn := abiGprPost (bcmpSpec kBuf namePtr dqDir dqName k nameBytes))
        (F := Fb) rfl (Or.inl ⟨rfl, rfl, kBuf, namePtr, dqDir, dqName, k, nameBytes, rfl⟩) rfl rfl
        (by
          dsimp [abiGprPre, bcmpSpec, regsOfGprList, Fb]
          refine Entails.trans ?_ (AtomSep.sepConj_mono (pure_sepConj_intro_left ?_ Entails.rfl) Entails.rfl)
          · sep_perm
          · exact ⟨rfl, rfl, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega, hlenEq, hkLenBnd, hnBnd⟩) ?_
      intro rv
      dsimp only [abiGprPost, bcmpSpec, regsOfGprList, Fb]
      rw [AtomSep.sepConj_assoc]
      apply pure_sepConj_elim_left; intro hrv
      prog_steps_block
      by_cases hkeq : k = nameBytes
      · have hrv0 : rv.truncate 32 = 0#32 := hrv.mpr hkeq
        prog_branch_false
        subst hkeq
        have hvEq : v = valBytes := by simpa [dirLookup] using hlook
        subst hvEq
        refine Entails.trans ?_ (dirGet_hit_finish ab post sretPtr elemPtr dqDir v pad16 physAvail slotsAvail
          (RustVecU8Own m.Block elemPtr dqDir k ∗ DirEntrySliceOwn m.Block (elemPtr + 48#64) dqDir rest ∗
            ptsTo namePtr dqName k ∗ F) hsret48 hpad16 hvMax hphys hslots (Entails.trans (by sep_perm) hDone))
        sep_rw [hcloseK]; sep_perm
      · have hrvNe : rv.truncate 32 ≠ 0#32 := fun h0 => hkeq (hrv.mp h0)
        prog_branch_true
        refine Entails.trans ?_ (hstep_next hkeq)
        sep_rw [hcloseK]; sep_perm
    · have hbvNe : BitVec.ofNat 64 k.length ≠ BitVec.ofNat 64 nameBytes.length := fun h => by
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k.length < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : nameBytes.length < 2 ^ 64)] at this
        exact hlenEq this
      have hkne : k ≠ nameBytes := fun h => hlenEq (congrArg List.length h)
      prog_branch_true
      refine Entails.trans ?_ (hstep_next hkne)
      sep_rw [hcloseK]; sep_perm

theorem dir_get_hit_atom_ok (sretPtr dirPtr pathPtr namePtr : BitVec 64) (pathLen : Nat) (dqDir dqName : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes valBytes : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) :
    AbiCallOk onExit (pl.atomAddr dirGetAtom.id) ctx
      (dirGetHitSpec m sretPtr dirPtr pathPtr namePtr pathLen dqDir dqName changed nameBytes valBytes physAvail slotsAvail) := by
  refine abiCallOk_of_wpProgCall_gpr (P := dirGetProg) (ext := dirGetExt pl m) (tp := 0#64)
    (stackOf := dirGetStackOf m) (flavor := .sysv) (sym := 99) (ccId := 0) (nArgs := 4) (nRets := 0)
    (dirGet_linked hpl hctx hext)
    (show cliDirGet_ccTable.lookup 0 = some (aapcs64CallConv 4 0 0 0 false) by decide)
    (by change 112 + m.mallocStackNeed ≤ 160 + m.mallocStackNeed; omega)
    (abiGprPre (dirGetHitSpec m sretPtr dirPtr pathPtr namePtr pathLen dqDir dqName changed nameBytes valBytes physAvail slotsAvail))
    (abiGprPost (dirGetHitSpec m sretPtr dirPtr pathPtr namePtr pathLen dqDir dqName changed nameBytes valBytes physAvail slotsAvail))
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hLen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hLen
  dsimp only [abiGprPre, dirGetHitSpec, regsOfGprList]
  rw [AtomSep.sepConj_comm ctx, AtomSep.sepConj_assoc]
  apply pure_sepConj_elim_left
  rintro ⟨rfl, rfl, rfl, rfl, hsret48, hnBnd, hlook, hvMax, hphys, hslots⟩
  rcases changed with _ | ⟨kv, rest⟩
  · simp [dirLookup] at hlook
  · have h48s : ptsToUninit x0 48 = (ptsToUninit x0 32 ∗ ptsToUninit (x0 + 32#64) 16) := by
      have h := ptsToUninit_add (addr := x0) (m := 32) (n := 16) (by decide)
      change ptsToUninit x0 (32 + 16) = _; rw [h]
    rw [h48s]
    prog_materialize (x0 + 32#64)
    intro pad16 hpad16
    prog_inline
    intro ab _
    refine Entails.trans (by sep_perm : _ ⊢ DirOwn m.Block x1 pathPtr pathLen dqDir (kv :: rest) ∗
      (ptsToUninit x0 32 ∗ ptsTo (x0 + 32#64) .full pad16 ∗ ptsTo x2 dqName nameBytes ∗
        m.Heap physAvail slotsAvail ∗ ctx ∗
        ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic cliDirGet_l2.allocas ab)) ?_
    refine open_dirOwn fun cap bufPtr hdir40 hchLe hcap63 h48cap63 hbufNe hbufAl8 hbufBnd => ?_
    have hcapPos : cap ≠ 0 := by simp only [List.length_cons] at hchLe; omega
    simp only [hcapPos, ↓reduceIte]
    have h48ch : 48 * (kv :: rest).length < 2 ^ 63 := by
      have : (kv :: rest).length ≤ cap := hchLe; omega
    have hvec63 : ∀ bp, RustVecU8Own m.Block bp dqDir nameBytes ⊢ ⌜nameBytes.length < 2 ^ 63⌝ ∗ RustVecU8Own m.Block bp dqDir nameBytes := by
      intro bp; unfold RustVecU8Own; apply sepExists_elim; intro kc; apply sepExists_elim; intro kb; apply pure_sepConj_elim_left; intro h
      refine pure_sepConj_intro_left (by omega) ?_
      refine Entails.trans ?_ (sepExists_intro _ kc); refine Entails.trans ?_ (sepExists_intro _ kb)
      exact pure_sepConj_intro_left h Entails.rfl
    have hname63_ent : ∀ xs bp, dirLookup xs nameBytes = some valBytes →
        DirEntrySliceOwn m.Block bp dqDir xs ⊢ ⌜nameBytes.length < 2 ^ 63⌝ ∗ DirEntrySliceOwn m.Block bp dqDir xs := by
      intro xs; induction xs with
      | nil => intro _ h; simp [dirLookup] at h
      | cons hd tl ih =>
        rcases hd with ⟨k, v⟩; intro bp h
        rw [show dirLookup ((k, v) :: tl) nameBytes = if k = nameBytes then some v else dirLookup tl nameBytes from rfl] at h
        rw [dirEntrySliceOwn_cons]; by_cases hk : k = nameBytes
        · subst k; sep_rw [hvec63 bp]; sep_perm
        · simp only [hk, ↓reduceIte] at h; sep_rw [ih (bp + 48#64) h]; sep_perm
    sep_rw [hname63_ent (kv :: rest) bufPtr hlook]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜nameBytes.length < 2 ^ 63⌝ ∗ _) ?_
    apply pure_sepConj_elim_left; intro hname63
    have hch_ne0 : (BitVec.ofNat 64 (kv :: rest).length == 0#64) = false := by
      rw [Bool.eq_false_iff]; intro hz
      have := (ofNat64_eq_zero_iff (by simp at h48ch; omega)).mp hz; simp at this
    wp_erased_enter_l2
    prog_steps_block
    prog_branch_false
    wp_erased_enter_l2
    prog_pure_n 5
    prog_load
    prog_pure_n 4
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Core.V5.progArch arm64V4Arch .erased dirGetProg (dirGetExt pl m) { tlsBase := 0#64 } (fun o _ => onExit o))
      (ProofLib.V4.Tactics.wpTerm_br_erased_eq (A := ProofLib.Core.V5.progArch arm64V4Arch .erased dirGetProg (dirGetExt pl m) { tlsBase := 0#64 } (fun o _ => onExit o)) rfl ?_)
    rw [mul48_shift_simple (by simp only [List.length_cons] at h48ch; omega)]
    have hfold_dir : (ptsToU64 x1 dqDir (BitVec.ofNat 64 cap) ∗ ptsToU64 (x1 + 8#64) dqDir bufPtr ∗
        ptsToU64 (x1 + 16#64) dqDir (BitVec.ofNat 64 (kv :: rest).length) ∗ ptsToU64 (x1 + 24#64) dqDir pathPtr ∗
        ptsToU64 (x1 + 32#64) dqDir (BitVec.ofNat 64 pathLen) ∗ DirEntrySliceOwn m.Block bufPtr dqDir (kv :: rest) ∗
        (if dqDir = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * (kv :: rest).length)) (48 * (cap - (kv :: rest).length)) ∗ m.Block bufPtr (48 * cap) else emp)) ⊢
        DirOwn m.Block x1 pathPtr pathLen dqDir (kv :: rest) := by
      unfold DirOwn; refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
      refine pure_sepConj_intro_left ⟨hdir40, hchLe, hcap63, h48cap63, hbufNe, hbufAl8, hbufBnd⟩ ?_; simp only [hcapPos, ↓reduceIte]; sep_cancel
    refine Entails.trans (by sep_perm) (dirGet_scan_hit ab _ x0 x1 x2 dqDir dqName nameBytes valBytes pad16
      physAvail slotsAvail hsret48 hpad16 hname63 hnBnd hvMax hphys hslots (kv :: rest) bufPtr
      (ptsToU64 x1 dqDir (BitVec.ofNat 64 cap) ∗ ptsToU64 (x1 + 8#64) dqDir bufPtr ∗
        ptsToU64 (x1 + 16#64) dqDir (BitVec.ofNat 64 (kv :: rest).length) ∗ ptsToU64 (x1 + 24#64) dqDir pathPtr ∗
        ptsToU64 (x1 + 32#64) dqDir (BitVec.ofNat 64 pathLen) ∗
        (if dqDir = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * (kv :: rest).length)) (48 * (cap - (kv :: rest).length)) ∗ m.Block bufPtr (48 * cap) else emp) ∗
        ctx ∗ ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic cliDirGet_l2.allocas ab)
      hlook (by omega) h48ch ?_)
    dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, abiGprPost, dirGetHitSpec, regsOfGprList]
    sep_rw [hfold_dir]; sep_cancel

theorem dir_get_hit_ok (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl) (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) :
    ∀ sretPtr dirPtr pathPtr namePtr pathLen dqD dqN ch nm v pa sa, AbiCallOk onExit (pl.atomAddr dirGetAtom.id) ctx (dirGetHitSpec m sretPtr dirPtr pathPtr namePtr pathLen dqD dqN ch nm v pa sa) :=
  fun sretPtr dirPtr pathPtr namePtr pathLen dqD dqN ch nm v pa sa => dir_get_hit_atom_ok sretPtr dirPtr pathPtr namePtr pathLen dqD dqN ch nm v pa sa hpl hctx hext

end
end LibsignalBinary.Proofs.Cli.StoresDir3
