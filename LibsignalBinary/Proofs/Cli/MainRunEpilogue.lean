/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import ProofLib.Arm64.V5.Arm64Bridge
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDropSpe -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunEpilogue1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRun1a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.MainRunBundleLeaves
import GeneratedLean.VDec.CliV5MainRunDecompShards.Meta
import LibsignalBinary.Proofs.Common.FastSep
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# Shared V5 Return, Drop, & `memcpy` Epilogues for `libsignal_cli::run` (`Cli.MainRunEpilogue`)

Proves the shared V5 block epilogues of `libsignal_cli::run` (`cliRunFnSplit`):
- `B308` (`Term.ret []`), `B17` (`Term.tailCall 77 5` `__rust_dealloc`),
- `B8..B16` (early error drop of `SignalProtocolError`, `Stores`, and `CliCall`),
- `B302..B307` (post-dispatch error drop of `p`, `me.name`, and `Stores`),
- `B121..B126` (`Ok((stores, out))` drop of `l`, `me.name`, and `memcpy` assembly into `sret`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunEpilogue
open scoped LibsignalBinary.Proofs.Common.FastSep
open scoped LibsignalBinary.Proofs.Common.IpmBalance

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsTo_append ptsToUninit_add
  emp bupd bupd_intro bupd_mono sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left pure_sepConj_elim_left sepExists_elim sepExists_intro
)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpy_uninit_sym_ok)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own SignalProtocolErrorAnyOwn speTagBaseWord
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  StoresState StoresOwn CliCallVal CliCallOwn CliAddressOwn CliRunResultOwn
)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  CliStoresDropPlacement CliStoresDropLoadedCtx
  freeBlockNoRefundSpec
  dealloc_no_refund_in_runtime_ctx ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Cli.StoresDrop (dropGlueStoresSpec cli_drop_glue_stores_atom_ok)
open LibsignalBinary.Proofs.Cli.StoresDropSpe (dropGlueSpeAnySpec cli_drop_glue_spe_any_atom_ok)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  VecU8Tail rustVecU8Own_open_slice rustVecU8Own_close_slice
)
open LibsignalBinary.Proofs.Cli.MainRunReloc (
  StoresDetached storesOwn_detach storesOwn_reattach
)
open LibsignalBinary.Proofs.Cli.MainRunBundleLeaves (ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (
  RawHeapBuf rawHeapBuf_zero toDropStoresState storesOwn_to_drop
  bupd_vecTail_to_raw elimUninit_pack_err_sret
)
open LibsignalBinary.Proofs.Cli.MainRun1a (
  cliRunHintsSplit cliRunFnSplit runArch runExtEnv runSymAddr runWpBlock runWpOps runRegsOfGprs
  run_wp_abi_0 run_wp_abi_1 run_wp_tail77
  run_wpOps_elimBupd_call run_wpOps_elimUninit_call
)
open GeneratedLean.VDec.CliV5MainRunDecomp (cliRun_hints)

/-! ## 1. Small Pure & Separation-Logic Helpers -/

private theorem leBytes128_append64 (hi lo : BitVec 64) :
    leBytes128 (hi ++ lo) = leBytes64 lo ++ leBytes64 hi := by
  have hlo : (hi ++ lo).extractLsb' 0 64 = lo := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi64
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi64]
  have hhi : (hi ++ lo).extractLsb' 64 64 = hi := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi64
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    have hge : ¬ (64 + i < 64) := by omega
    have hsub : 64 + i - 64 = i := by omega
    simp [hi64, hge, hsub]
  simp [leBytes128, hlo, hhi]

private theorem sepExists_l {α : Type} {Φ : α → SepProp} {R Q : SepProp}
    (h : ∀ x, (Φ x ∗ R) ⊢ Q) : ((∃ₛ x, Φ x) ∗ R) ⊢ Q := by
  rw [AtomSep.sepExists_sepConj_left]; exact sepExists_elim h

private theorem pure_l {p : Prop} {A B Q : SepProp}
    (h : p → ((A ∗ B) ⊢ Q)) : ((⌜p⌝ ∗ A) ∗ B) ⊢ Q := by
  rw [sepConj_assoc]; exact pure_sepConj_elim_left h

private theorem bupd_elim_l {A B Q : SepProp} [AtomSep.IPM.ElimBupd Q]
    (h : (A ∗ B) ⊢ Q) : (|==> A ∗ B) ⊢ Q :=
  Entails.trans (AtomSep.bupd_frame_r A B) (Entails.trans (bupd_mono h) (AtomSep.IPM.ElimBupd.elim_bupd (Q := Q)))

private theorem bupd_merge (A B : SepProp) : (|==> A ∗ |==> B) ⊢ |==> (A ∗ B) :=
  bupd_elim_l (AtomSep.bupd_frame_l A B)

private theorem bupd_forget_u64 (p v : BitVec 64) :
    ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 := by
  have h := AtomSep.IPM.ptsTo_reclaim (addr := p) (bs := leBytes64 v)
  simpa [ptsToU64, leBytes64] using h

private theorem bupd_forget_u32 (p : BitVec 64) (v : BitVec 32) :
    ptsToU32 p .full v ⊢ |==> ptsToUninit p 4 := by
  have h := AtomSep.IPM.ptsTo_reclaim (addr := p) (bs := leBytes32 v)
  simpa [ptsToU32, leBytes32] using h

private theorem bupd_forget_u8 (p : BitVec 64) (v : BitVec 8) :
    ptsToU8 p .full v ⊢ |==> ptsToUninit p 1 := by
  have h := AtomSep.IPM.ptsTo_reclaim (addr := p) (bs := [v])
  simpa [ptsToU8] using h

private theorem bupd_forget_bytes (p : BitVec 64) (bs : List (BitVec 8)) {n : Nat}
    (hlen : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  subst hlen; exact AtomSep.IPM.ptsTo_reclaim (addr := p) (bs := bs)

private theorem bupd_rawHeapBuf_to_uninit (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (ptr : BitVec 64) (hNe : BitVec.ofNat 64 cap ≠ 0#64) (h63 : cap < 2 ^ 63) :
    RawHeapBuf block cap ptr ⊢ ⌜0 < cap ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr cap ∗ block ptr cap := by
  have hPos : 0 < cap := by
    by_contra h0
    have hZ : cap = 0 := by omega
    subst hZ; exact hNe rfl
  have hNe0 : cap ≠ 0 := by omega
  dsimp only [RawHeapBuf]
  simp only [hNe0, ↓reduceIte]
  refine pure_sepConj_elim_left fun hP => ?_
  exact pure_sepConj_intro_left ⟨hPos, hP⟩ Entails.rfl

private theorem rawHeapBuf_eq_emp_of_zero (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (ptr : BitVec 64) (hZ : BitVec.ofNat 64 cap = 0#64) (h63 : cap < 2 ^ 63) :
    RawHeapBuf block cap ptr = emp := by
  have h0 : cap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr hZ)
  subst h0; exact rawHeapBuf_zero block ptr

/-! ## 2. `B308` (`Term.ret []`) & `B17` (`Term.tailCall 77 5` `__rust_dealloc`) -/

theorem run_b308_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} :
    retPost [] ⊢ runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 308 [] := by
  dsimp only [runWpBlock]; prog_enter; prog_term; exact Entails.rfl

theorem run_b17_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (cap pa sa : Nat) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAb : (ab 0).toNat + 10736 ≤ 2 ^ 64)
    (hStack : m.freeStackNeed ≤ maxCallee)
    (hNe : ptr ≠ 0#64)
    (hCont : (m.Heap pa sa ∗ F) ⊢ tailPost []) :
    (ptsToUninit (ab 0) 10736 ∗ ptsToUninit ptr cap ∗ m.Block ptr cap ∗ m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 17
        [Val.int .w64 ptr, Val.int .w64 (BitVec.ofNat 64 cap)] := by
  dsimp only [runWpBlock]; prog_enter; v5_ipm_do (repeat prog_pure)
  dsimp only [wpOps]
  have hDealloc := dealloc_no_refund_in_runtime_ctx (onExit := onExit) m ptr cap pa sa hpl_d hrt hm
  refine Entails.trans ?_
    (run_wp_tail77 (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee) (ab := ab)
      (xs := [ptr, BitVec.ofNat 64 cap, 1#64]) (F := F)
      (abi := freeBlockNoRefundSpec m.Heap m.Block ptr cap pa sa m.freeStackNeed)
      hAb hStack hDealloc
      (fun _ => rfl) (fun _ _ => rfl) rfl rfl ?_)
  · dsimp only [freeBlockNoRefundSpec, runRegsOfGprs]
    refine sepConj_mono Entails.rfl ?_
    refine Entails.trans (by sep_perm :
      (ptsToUninit ptr cap ∗ m.Block ptr cap ∗ m.Heap pa sa ∗ F) ⊢
        (ptsToUninit ptr cap ∗ m.Block ptr cap ∗ m.Heap pa sa) ∗ F) ?_
    exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hNe⟩ Entails.rfl)
  · dsimp only [freeBlockNoRefundSpec, runRegsOfGprs]
    exact hCont

/-! ## 3. Shared Callee Helpers (`__rust_dealloc`, `drop_glue<Stores>`, `drop_glue<SPE>`, `memcpy`) -/

theorem run_call_dealloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (cap pa sa : Nat) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hStack : m.freeStackNeed ≤ maxCallee) (hNe : ptr ≠ 0#64)
    (hArgs : envGetList env argVars =
      [ptr, BitVec.ofNat 64 cap, 1#64].map (Val.int .w64))
    (hCont : (m.Heap pa sa ∗ F) ⊢ runWpOps (onExit := onExit) pl ctx maxCallee ab rest env k) :
    (ptsToUninit ptr cap ∗ m.Block ptr cap ∗ m.Heap pa sa ∗ F) ⊢
      runWpOps (onExit := onExit) pl ctx maxCallee ab (.call 6 5 argVars :: rest) env k := by
  have hDealloc := dealloc_no_refund_in_runtime_ctx (onExit := onExit) m ptr cap pa sa hpl_d hrt hm
  have hAddr : runSymAddr pl 6 = pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" := by
    unfold runSymAddr; rw [show (cliRunHintsSplit.callees.find? fun c => c.sym == 6) =
      some { sym := 6, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
             addend := 0, ccId := 5, stackNeed := 0, flavor := .sysv } by decide]
    exact LinkPlacement.resolveTarget_sym_zero pl _ _
  refine Entails.trans ?_
    (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee) (ab := ab)
      (xs := [ptr, BitVec.ofNat 64 cap, 1#64])
      (abi := freeBlockNoRefundSpec m.Heap m.Block ptr cap pa sa m.freeStackNeed)
      6 5 3 hStack hDealloc hAddr (by decide +kernel) hArgs rfl
      (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [freeBlockNoRefundSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    (ptsToUninit ptr cap ∗ m.Block ptr cap ∗ m.Heap pa sa ∗ F) ⊢
      (ptsToUninit ptr cap ∗ m.Block ptr cap ∗ m.Heap pa sa) ∗ F) ?_
  refine sepConj_mono (pure_sepConj_intro_left ⟨rfl, hNe⟩ Entails.rfl)
    (AtomSep.sepImp_intro (Entails.trans (by sep_perm) hCont))

theorem run_call_drop_stores {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    (m : MallocngIface onExit pl) (storesPtr : BitVec 64) (st : StoresState) (pa sa : Nat) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee)
    (hArgs : envGetList env argVars = [storesPtr].map (Val.int .w64))
    (hCont : (m.Heap pa sa ∗ ptsToUninit storesPtr 320 ∗ F) ⊢
      runWpOps (onExit := onExit) pl ctx maxCallee ab rest env k) :
    (StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F) ⊢
      runWpOps (onExit := onExit) pl ctx maxCallee ab (.call 8 7 argVars :: rest) env k := by
  have hDrop := cli_drop_glue_stores_atom_ok (onExit := onExit) m storesPtr (toDropStoresState st)
    pa sa hpl_d hctx_d hrt hm
  have hAddr : runSymAddr pl 8 = pl.atomAddr LibsignalBinary.Proofs.Cli.StoresDrop1.cliDropGlueStoresAtom.id := by
    unfold runSymAddr; rw [show (cliRunHintsSplit.callees.find? fun c => c.sym == 8) =
      some { sym := 8, target := .atom LibsignalBinary.Proofs.Cli.StoresDrop1.cliDropGlueStoresAtom.id 0,
             addend := 0, ccId := 7, stackNeed := 0, flavor := .sysv } by decide]
    exact LinkPlacement.resolveTarget_atom_zero pl _
  refine Entails.trans ?_
    (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee) (ab := ab)
      (xs := [storesPtr])
      (abi := dropGlueStoresSpec pl m.Heap m.Block storesPtr (toDropStoresState st) pa sa m.freeStackNeed)
      8 7 1 hStack hDrop hAddr (by decide +kernel) hArgs rfl
      (fun _ => rfl) (fun _ _ => rfl))
  rw [storesOwn_to_drop]
  dsimp only [dropGlueStoresSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    (LibsignalBinary.Proofs.Cli.StoresDrop1.StoresOwn pl m.Block storesPtr .full (toDropStoresState st) ∗
      m.Heap pa sa ∗ F) ⊢
      (m.Heap pa sa ∗ LibsignalBinary.Proofs.Cli.StoresDrop1.StoresOwn pl m.Block storesPtr .full (toDropStoresState st)) ∗ F) ?_
  refine sepConj_mono (pure_sepConj_intro_left rfl (by sep_perm))
    (AtomSep.sepImp_intro (Entails.trans (by sep_perm) hCont))

theorem run_call_drop_spe {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    (m : MallocngIface onExit pl) (spePtr : BitVec 64) (pa sa : Nat) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hStack : 32 + m.freeStackNeed ≤ maxCallee)
    (hArgs : envGetList env argVars = [spePtr].map (Val.int .w64))
    (hCont : ∀ r0 : BitVec 64, (m.Heap pa sa ∗ ptsToUninit spePtr 48 ∗ F) ⊢
      runWpOps (onExit := onExit) pl ctx maxCallee ab rest (Val.int .w64 r0 :: env) k) :
    (SignalProtocolErrorAnyOwn m.Block spePtr .full ∗ m.Heap pa sa ∗ F) ⊢
      runWpOps (onExit := onExit) pl ctx maxCallee ab (.call 7 6 argVars :: rest) env k := by
  have hDrop := cli_drop_glue_spe_any_atom_ok (onExit := onExit) m spePtr pa sa hpl_d hctx_d hrt hm
  have hAddr : runSymAddr pl 7 = pl.atomAddr LibsignalBinary.Proofs.Cli.StoresDrop1.cliDropGlueSpeAtom.id := by
    unfold runSymAddr; rw [show (cliRunHintsSplit.callees.find? fun c => c.sym == 7) =
      some { sym := 7, target := .atom LibsignalBinary.Proofs.Cli.StoresDrop1.cliDropGlueSpeAtom.id 0,
             addend := 0, ccId := 6, stackNeed := 0, flavor := .sysv } by decide]
    exact LinkPlacement.resolveTarget_atom_zero pl _
  refine Entails.trans ?_
    (run_wp_abi_1 (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee) (ab := ab)
      (xs := [spePtr])
      (abi := dropGlueSpeAnySpec m.Heap m.Block spePtr pa sa m.freeStackNeed)
      7 6 1 hStack hDrop hAddr (by decide +kernel) hArgs rfl
      (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [dropGlueSpeAnySpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    (SignalProtocolErrorAnyOwn m.Block spePtr .full ∗ m.Heap pa sa ∗ F) ⊢
      (m.Heap pa sa ∗ SignalProtocolErrorAnyOwn m.Block spePtr .full) ∗ F) ?_
  refine sepConj_mono (pure_sepConj_intro_left rfl (by sep_perm))
    (AtomSep.sepForall_intro fun r0 => AtomSep.sepImp_intro (Entails.trans (by sep_perm) (hCont r0)))

theorem run_call_memcpy {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    (dst src : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (n : Nat) (F : SepProp)
    (hpl_hrm : CliHrmPlacement pl) (hctx_mc : ctx ⊢ AtomSep.ObjLink.CodeAtomLoaded VerifiedLibraries.MuslRust.memcpyAtom pl)
    (hLen : bs.length = n) (hDst : dst.toNat + n ≤ 2 ^ 64) (hSrc : src.toNat + n ≤ 2 ^ 64)
    (hN64 : n < 2 ^ 64)
    (hArgs : envGetList env argVars = [dst, src, BitVec.ofNat 64 n].map (Val.int .w64))
    (hCont : (ptsTo dst .full bs ∗ ptsTo src dq bs ∗ F) ⊢
      runWpOps (onExit := onExit) pl ctx maxCallee ab rest (Val.int .w64 dst :: env) k) :
    (ptsToUninit dst n ∗ ptsTo src dq bs ∗ F) ⊢
      runWpOps (onExit := onExit) pl ctx maxCallee ab (.call 43 8 argVars :: rest) env k := by
  have hMc := AtomSep.AbiCallOk.mono_ctx hctx_mc
    (memcpy_uninit_sym_ok (onExit := onExit) dq bs hpl_hrm.sym_memcpy)
  have hAddr : runSymAddr pl 43 = pl.symAddr "memcpy" := by
    unfold runSymAddr; rw [show (cliRunHintsSplit.callees.find? fun c => c.sym == 43) =
      some { sym := 43, target := .sym "memcpy" false,
             addend := 0, ccId := 8, stackNeed := 0, flavor := .sysv } by decide]
    exact LinkPlacement.resolveTarget_sym_zero pl _ _
  refine Entails.trans ?_
    (run_wp_abi_1 (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee) (ab := ab)
      (xs := [dst, src, BitVec.ofNat 64 n])
      (abi := memcpyUninitSpec dq bs)
      43 8 3 (Nat.zero_le _) hMc hAddr (by decide +kernel) hArgs rfl
      (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [memcpyUninitSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  have hnNat : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN64]
  rw [hnNat]
  refine Entails.trans (by sep_perm :
    (ptsToUninit dst n ∗ ptsTo src dq bs ∗ F) ⊢ (ptsToUninit dst n ∗ ptsTo src dq bs) ∗ F) ?_
  refine sepConj_mono (pure_sepConj_intro_left ⟨hLen, hDst, hSrc⟩ Entails.rfl)
    (AtomSep.sepForall_intro fun r0 => AtomSep.sepImp_intro ?_)
  refine Entails.trans (by sep_perm :
    (F ∗ ptsTo dst .full bs ∗ ptsTo src dq bs ∗ ⌜r0 = dst⌝) ⊢
      ⌜r0 = dst⌝ ∗ (ptsTo dst .full bs ∗ ptsTo src dq bs ∗ F)) ?_
  refine pure_sepConj_elim_left fun hr0 => ?_
  subst hr0; exact hCont

/-! ## 4. Shared `CliCall` Drop Chain (`B15..B16`, `B12..B13`, `B8`) -/

/-- `B15 -> B16 -> B17 | B308`: drops `RawHeapBuf` stored at `(callPtr + 8, callPtr + 16)`. -/
theorem run_b15_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (m : MallocngIface onExit pl) (callPtr ptr : BitVec 64) (cap pa sa : Nat) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAb : (ab 0).toNat + 10736 ≤ 2 ^ 64) (hStack : m.freeStackNeed ≤ maxCallee)
    (h63 : cap < 2 ^ 63)
    (hRet : (ptsToUninit (ab 0) 10736 ∗ ptsToU64 (callPtr + 8#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (callPtr + 16#64) .full ptr ∗ m.Heap pa sa ∗ F) ⊢ retPost [])
    (hTail : (ptsToU64 (callPtr + 8#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (callPtr + 16#64) .full ptr ∗ m.Heap pa sa ∗ F) ⊢ tailPost []) :
    (ptsToUninit (ab 0) 10736 ∗ ptsToU64 (callPtr + 8#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (callPtr + 16#64) .full ptr ∗ RawHeapBuf m.Block cap ptr ∗ m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 15 [Val.int .w64 callPtr] := by
  dsimp only [runWpBlock]; prog_enter
  v5_ipm_do (repeat (first | prog_pure | prog_load))
  dsimp only [wpOps]; prog_term
  by_cases hZ : BitVec.ofNat 64 cap = 0#64
  · rw [hZ] at hRet; simp only [hZ, beq_self_eq_true, ↓reduceIte]
    rw [rawHeapBuf_eq_emp_of_zero m.Block cap ptr hZ h63]
    exact Entails.trans (by sep_perm) (Entails.trans hRet run_b308_ok)
  · have hBeq : (BitVec.ofNat 64 cap == 0#64) = false := beq_false_of_ne hZ
    simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
    prog_enter
    v5_ipm_do (repeat (first | prog_pure | prog_load))
    dsimp only [wpOps]; prog_term
    refine Entails.trans (by sep_perm :
      _ ⊢ RawHeapBuf m.Block cap ptr ∗ (ptsToUninit (ab 0) 10736 ∗
        ptsToU64 (callPtr + 8#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (callPtr + 16#64) .full ptr ∗ m.Heap pa sa ∗ F)) ?_
    refine Entails.trans (sepConj_mono_left _ (bupd_rawHeapBuf_to_uninit m.Block cap ptr hZ h63)) ?_
    refine pure_l fun ⟨_, hNe⟩ => ?_
    refine Entails.trans (by sep_perm)
      (run_b17_ok m ptr cap pa sa
        (ptsToU64 (callPtr + 8#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (callPtr + 16#64) .full ptr ∗ F)
        hpl_d hrt hm hAb hStack hNe (Entails.trans (by sep_perm) hTail))

/-- `B12 -> B13 -> B17 | B308`: drops `RawHeapBuf` stored at `(callPtr + 32, callPtr + 40)`. -/
theorem run_b12_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (m : MallocngIface onExit pl) (callPtr ptr : BitVec 64) (cap pa sa : Nat) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAb : (ab 0).toNat + 10736 ≤ 2 ^ 64) (hStack : m.freeStackNeed ≤ maxCallee)
    (h63 : cap < 2 ^ 63)
    (hRet : (ptsToUninit (ab 0) 10736 ∗ ptsToU64 (callPtr + 32#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (callPtr + 40#64) .full ptr ∗ m.Heap pa sa ∗ F) ⊢ retPost [])
    (hTail : (ptsToU64 (callPtr + 32#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (callPtr + 40#64) .full ptr ∗ m.Heap pa sa ∗ F) ⊢ tailPost []) :
    (ptsToUninit (ab 0) 10736 ∗ ptsToU64 (callPtr + 32#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (callPtr + 40#64) .full ptr ∗ RawHeapBuf m.Block cap ptr ∗ m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 12 [Val.int .w64 callPtr] := by
  dsimp only [runWpBlock]; prog_enter
  v5_ipm_do (repeat (first | prog_pure | prog_load))
  dsimp only [wpOps]; prog_term
  by_cases hZ : BitVec.ofNat 64 cap = 0#64
  · rw [hZ] at hRet; simp only [hZ, beq_self_eq_true, ↓reduceIte]
    rw [rawHeapBuf_eq_emp_of_zero m.Block cap ptr hZ h63]
    exact Entails.trans (by sep_perm) (Entails.trans hRet run_b308_ok)
  · have hBeq : (BitVec.ofNat 64 cap == 0#64) = false := beq_false_of_ne hZ
    simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
    prog_enter
    v5_ipm_do (repeat (first | prog_pure | prog_load))
    dsimp only [wpOps]; prog_term
    refine Entails.trans (by sep_perm :
      _ ⊢ RawHeapBuf m.Block cap ptr ∗ (ptsToUninit (ab 0) 10736 ∗
        ptsToU64 (callPtr + 32#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (callPtr + 40#64) .full ptr ∗ m.Heap pa sa ∗ F)) ?_
    refine Entails.trans (sepConj_mono_left _ (bupd_rawHeapBuf_to_uninit m.Block cap ptr hZ h63)) ?_
    refine pure_l fun ⟨_, hNe⟩ => ?_
    refine Entails.trans (by sep_perm)
      (run_b17_ok m ptr cap pa sa
        (ptsToU64 (callPtr + 32#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (callPtr + 40#64) .full ptr ∗ F)
        hpl_d hrt hm hAb hStack hNe (Entails.trans (by sep_perm) hTail))

private theorem bupd_reclaim_call_init (callPtr rPtr bPtr : BitVec 64)
    (rCap rLen bCap bLen : Nat) (rDev : BitVec 8) (pad7 : List (BitVec 8)) (hpad7 : pad7.length = 7) :
    (ptsToU64 callPtr .full (BitVec.ofNat 64 rCap) ∗
      ptsToU64 (callPtr + 8#64) .full rPtr ∗
      ptsToU64 (callPtr + 16#64) .full (BitVec.ofNat 64 rLen) ∗
      ptsToU8 (callPtr + 24#64) .full rDev ∗
      ptsTo (callPtr + 25#64) .full pad7 ∗
      ptsToU64 (callPtr + 32#64) .full (BitVec.ofNat 64 bCap) ∗
      ptsToU64 (callPtr + 40#64) .full bPtr ∗
      ptsToU64 (callPtr + 48#64) .full (BitVec.ofNat 64 bLen)) ⊢
      |==> ptsToUninit callPtr 56 := by
  have h1 := bupd_forget_u64 callPtr (BitVec.ofNat 64 rCap)
  have h2 := bupd_forget_u64 (callPtr + 8#64) rPtr
  have h3 := bupd_forget_u64 (callPtr + 16#64) (BitVec.ofNat 64 rLen)
  have h4 := bupd_forget_u8 (callPtr + 24#64) rDev
  have h5 := bupd_forget_bytes (callPtr + 25#64) pad7 hpad7
  have h6 := bupd_forget_u64 (callPtr + 32#64) (BitVec.ofNat 64 bCap)
  have h7 := bupd_forget_u64 (callPtr + 40#64) bPtr
  have h8 := bupd_forget_u64 (callPtr + 48#64) (BitVec.ofNat 64 bLen)
  refine Entails.trans (sepConj_mono h1 (sepConj_mono h2 (sepConj_mono h3
    (sepConj_mono h4 (sepConj_mono h5 (sepConj_mono h6 (sepConj_mono h7 h8))))))) ?_
  have hM := bupd_merge
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (hM _ _))))))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (hM _ _)))))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl (hM _ _))))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (hM _ _)))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (hM _ _))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (hM _ _)) ?_
  refine Entails.trans (hM _ _) (bupd_mono ?_)
  have hadd : ptsToUninit callPtr 56 =
      ptsToUninit callPtr 8 ∗ ptsToUninit (callPtr + 8#64) 8 ∗
      ptsToUninit (callPtr + 16#64) 8 ∗ ptsToUninit (callPtr + 24#64) 1 ∗
      ptsToUninit (callPtr + 25#64) 7 ∗ ptsToUninit (callPtr + 32#64) 8 ∗
      ptsToUninit (callPtr + 40#64) 8 ∗ ptsToUninit (callPtr + 48#64) 8 := by
    rw [ptsToUninit_add (m := 8) (n := 48) (by decide),
      ptsToUninit_add (addr := callPtr + 8#64) (m := 8) (n := 40) (by decide),
      ptsToUninit_add (addr := (callPtr + 8#64) + 8#64) (m := 8) (n := 32) (by decide),
      ptsToUninit_add (addr := ((callPtr + 8#64) + 8#64) + 8#64) (m := 1) (n := 31) (by decide),
      ptsToUninit_add (addr := (((callPtr + 8#64) + 8#64) + 8#64) + 1#64) (m := 7) (n := 24) (by decide),
      ptsToUninit_add (addr := ((((callPtr + 8#64) + 8#64) + 8#64) + 1#64) + 7#64) (m := 8) (n := 16) (by decide),
      ptsToUninit_add (addr := (((((callPtr + 8#64) + 8#64) + 8#64) + 1#64) + 7#64) + 8#64) (m := 8) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hadd]; sep_perm

private theorem bupd_reclaim_call_tagged (callPtr wTag ptr : BitVec 64)
    (cap len : Nat) (dev : BitVec 8) (pad7 tail16 : List (BitVec 8))
    (hpad7 : pad7.length = 7) (htail16 : tail16.length = 16) :
    (ptsToU64 callPtr .full wTag ∗
      ptsToU64 (callPtr + 8#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (callPtr + 16#64) .full ptr ∗
      ptsToU64 (callPtr + 24#64) .full (BitVec.ofNat 64 len) ∗
      ptsToU8 (callPtr + 32#64) .full dev ∗
      ptsTo (callPtr + 33#64) .full pad7 ∗
      ptsTo (callPtr + 40#64) .full tail16) ⊢
      |==> ptsToUninit callPtr 56 := by
  have h1 := bupd_forget_u64 callPtr wTag
  have h2 := bupd_forget_u64 (callPtr + 8#64) (BitVec.ofNat 64 cap)
  have h3 := bupd_forget_u64 (callPtr + 16#64) ptr
  have h4 := bupd_forget_u64 (callPtr + 24#64) (BitVec.ofNat 64 len)
  have h5 := bupd_forget_u8 (callPtr + 32#64) dev
  have h6 := bupd_forget_bytes (callPtr + 33#64) pad7 hpad7
  have h7 := bupd_forget_bytes (callPtr + 40#64) tail16 htail16
  refine Entails.trans (sepConj_mono h1 (sepConj_mono h2 (sepConj_mono h3
    (sepConj_mono h4 (sepConj_mono h5 (sepConj_mono h6 h7)))))) ?_
  have hM := bupd_merge
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (hM _ _)))))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl (hM _ _))))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (hM _ _)))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (hM _ _))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (hM _ _)) ?_
  refine Entails.trans (hM _ _) (bupd_mono ?_)
  have hadd : ptsToUninit callPtr 56 =
      ptsToUninit callPtr 8 ∗ ptsToUninit (callPtr + 8#64) 8 ∗
      ptsToUninit (callPtr + 16#64) 8 ∗ ptsToUninit (callPtr + 24#64) 8 ∗
      ptsToUninit (callPtr + 32#64) 1 ∗ ptsToUninit (callPtr + 33#64) 7 ∗
      ptsToUninit (callPtr + 40#64) 16 := by
    rw [ptsToUninit_add (m := 8) (n := 48) (by decide),
      ptsToUninit_add (addr := callPtr + 8#64) (m := 8) (n := 40) (by decide),
      ptsToUninit_add (addr := (callPtr + 8#64) + 8#64) (m := 8) (n := 32) (by decide),
      ptsToUninit_add (addr := ((callPtr + 8#64) + 8#64) + 8#64) (m := 8) (n := 24) (by decide),
      ptsToUninit_add (addr := (((callPtr + 8#64) + 8#64) + 8#64) + 8#64) (m := 1) (n := 23) (by decide),
      ptsToUninit_add (addr := ((((callPtr + 8#64) + 8#64) + 8#64) + 8#64) + 1#64) (m := 7) (n := 16) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hadd]; sep_perm

private theorem bupd_reclaim_call_keygen (callPtr ptr : BitVec 64)
    (cap len : Nat) (dev : BitVec 8) (n : BitVec 32) (pad7 tail12 : List (BitVec 8))
    (hpad7 : pad7.length = 7) (htail12 : tail12.length = 12) :
    (ptsToU64 callPtr .full speTagBaseWord ∗
      ptsToU64 (callPtr + 8#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (callPtr + 16#64) .full ptr ∗
      ptsToU64 (callPtr + 24#64) .full (BitVec.ofNat 64 len) ∗
      ptsToU8 (callPtr + 32#64) .full dev ∗
      ptsTo (callPtr + 33#64) .full pad7 ∗
      ptsToU32 (callPtr + 40#64) .full n ∗
      ptsTo (callPtr + 44#64) .full tail12) ⊢
      |==> ptsToUninit callPtr 56 := by
  have h1 := bupd_forget_u64 callPtr speTagBaseWord
  have h2 := bupd_forget_u64 (callPtr + 8#64) (BitVec.ofNat 64 cap)
  have h3 := bupd_forget_u64 (callPtr + 16#64) ptr
  have h4 := bupd_forget_u64 (callPtr + 24#64) (BitVec.ofNat 64 len)
  have h5 := bupd_forget_u8 (callPtr + 32#64) dev
  have h6 := bupd_forget_bytes (callPtr + 33#64) pad7 hpad7
  have h7 := bupd_forget_u32 (callPtr + 40#64) n
  have h8 := bupd_forget_bytes (callPtr + 44#64) tail12 htail12
  refine Entails.trans (sepConj_mono h1 (sepConj_mono h2 (sepConj_mono h3
    (sepConj_mono h4 (sepConj_mono h5 (sepConj_mono h6 (sepConj_mono h7 h8))))))) ?_
  have hM := bupd_merge
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (hM _ _))))))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (hM _ _)))))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl (hM _ _))))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (hM _ _)))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (hM _ _))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (hM _ _)) ?_
  refine Entails.trans (hM _ _) (bupd_mono ?_)
  have hadd : ptsToUninit callPtr 56 =
      ptsToUninit callPtr 8 ∗ ptsToUninit (callPtr + 8#64) 8 ∗
      ptsToUninit (callPtr + 16#64) 8 ∗ ptsToUninit (callPtr + 24#64) 8 ∗
      ptsToUninit (callPtr + 32#64) 1 ∗ ptsToUninit (callPtr + 33#64) 7 ∗
      ptsToUninit (callPtr + 40#64) 4 ∗ ptsToUninit (callPtr + 44#64) 12 := by
    rw [ptsToUninit_add (m := 8) (n := 48) (by decide),
      ptsToUninit_add (addr := callPtr + 8#64) (m := 8) (n := 40) (by decide),
      ptsToUninit_add (addr := (callPtr + 8#64) + 8#64) (m := 8) (n := 32) (by decide),
      ptsToUninit_add (addr := ((callPtr + 8#64) + 8#64) + 8#64) (m := 8) (n := 24) (by decide),
      ptsToUninit_add (addr := (((callPtr + 8#64) + 8#64) + 8#64) + 8#64) (m := 1) (n := 23) (by decide),
      ptsToUninit_add (addr := ((((callPtr + 8#64) + 8#64) + 8#64) + 8#64) + 1#64) (m := 7) (n := 16) (by decide),
      ptsToUninit_add (addr := (((((callPtr + 8#64) + 8#64) + 8#64) + 8#64) + 1#64) + 7#64) (m := 4) (n := 12) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hadd]; sep_perm

private theorem run_b8_init_slt {cap : Nat} (h63 : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap).slt 0#64 = false := by
  have hLt : (BitVec.ofNat 64 cap).toNat < 2 ^ 63 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact h63
  have hGe : 0 ≤ (BitVec.ofNat 64 cap).toInt := by
    rw [BitVec.toInt_eq_toNat_cond]
    have h2 : 2 * (BitVec.ofNat 64 cap).toNat < 2 ^ 64 := by omega
    simp only [h2, ↓reduceIte]; omega
  exact Bool.eq_false_iff.mpr fun hT => by
    have hInt := (BitVec.slt_iff_toInt_lt).mp hT
    change (BitVec.ofNat 64 cap).toInt < 0 at hInt
    omega

/-- `B8`: shared early-error epilogue (`drop_glue<SignalProtocolError>`, write `Err` to `sret`,
    `drop_glue<Stores>`, drop `CliCallOwn` via `B9..B17` / `B308`). -/
theorem run_b8_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    [hTailBupd : AtomSep.IPM.ElimBupd (tailPost [])]
    (m : MallocngIface onExit pl) (sretPtr callPtr storesPtr : BitVec 64)
    (w0 w1 w2 w3 w4 w5 : BitVec 64) (speHeap F : SepProp)
    (call : CliCallVal) (st : StoresState) (pa sa : Nat)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAb : (ab 0).toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee)
    (hSpe : (ptsToU64 (ab 0 + 1232#64) .full w0 ∗ ptsToU64 (ab 0 + 1240#64) .full w1 ∗
        ptsToU64 (ab 0 + 1248#64) .full w2 ∗ ptsToU64 (ab 0 + 1256#64) .full w3 ∗
        ptsToU64 (ab 0 + 1264#64) .full w4 ∗ ptsToU64 (ab 0 + 1272#64) .full w5 ∗ speHeap) ⊢
        SignalProtocolErrorAnyOwn m.Block (ab 0 + 1232#64) .full)
    (hRet : (ptsToUninit (ab 0) 10736 ∗ CliRunResultOwn pl m.Block sretPtr none ∗
        ptsToUninit storesPtr 320 ∗ ptsToUninit callPtr 56 ∗ m.Heap pa sa ∗ F) ⊢ retPost [])
    (hTail : (CliRunResultOwn pl m.Block sretPtr none ∗
        ptsToUninit storesPtr 320 ∗ ptsToUninit callPtr 56 ∗ m.Heap pa sa ∗ F) ⊢ tailPost []) :
    (ptsToUninit (ab 0) 10736 ∗ speHeap ∗ ptsToUninit sretPtr 344 ∗
      StoresOwn pl m.Block storesPtr .full st ∗ CliCallOwn m.Block callPtr .full call ∗
      m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 8
        [Val.int .w64 w0, Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 w3,
         Val.int .w64 callPtr, Val.int .w64 w2, Val.int .w64 w1, Val.int .w64 w4, Val.int .w64 w5] := by
  dsimp only [runWpBlock]; prog_enter
  have hCarve : ptsToUninit (ab 0) 10736 =
      ptsToUninit (ab 0) 1232 ∗
      ptsToUninit (ab 0 + 1232#64) 8 ∗ ptsToUninit (ab 0 + 1240#64) 8 ∗
      ptsToUninit (ab 0 + 1248#64) 8 ∗ ptsToUninit (ab 0 + 1256#64) 8 ∗
      ptsToUninit (ab 0 + 1264#64) 8 ∗ ptsToUninit (ab 0 + 1272#64) 8 ∗
      ptsToUninit (ab 0 + 1280#64) 9456 := by
    rw [ptsToUninit_add (addr := ab 0) (m := 1232) (n := 9504) (by decide),
      ptsToUninit_add (addr := ab 0 + 1232#64) (m := 48) (n := 9456) (by decide),
      ptsToUninit_add (addr := ab 0 + 1232#64) (m := 8) (n := 40) (by decide),
      ptsToUninit_add (addr := (ab 0 + 1232#64) + 8#64) (m := 8) (n := 32) (by decide),
      ptsToUninit_add (addr := ((ab 0 + 1232#64) + 8#64) + 8#64) (m := 8) (n := 24) (by decide),
      ptsToUninit_add (addr := (((ab 0 + 1232#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 16) (by decide),
      ptsToUninit_add (addr := ((((ab 0 + 1232#64) + 8#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  rw [hCarve]
  v5_ipm_do (repeat (first | prog_pure | prog_store))
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 1232#64) .full w0 ∗ ptsToU64 (ab 0 + 1240#64) .full w1 ∗
      ptsToU64 (ab 0 + 1248#64) .full w2 ∗ ptsToU64 (ab 0 + 1256#64) .full w3 ∗
      ptsToU64 (ab 0 + 1264#64) .full w4 ∗ ptsToU64 (ab 0 + 1272#64) .full w5 ∗ speHeap) ∗
      (m.Heap pa sa ∗ ptsToUninit (ab 0) 1232 ∗ ptsToUninit (ab 0 + 1280#64) 9456 ∗
        ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
        CliCallOwn m.Block callPtr .full call ∗ F)) ?_
  refine Entails.trans (sepConj_mono_left _ hSpe) ?_
  refine Entails.trans (by sep_perm)
    (run_call_drop_spe m (ab 0 + 1232#64) pa sa
      (ptsToUninit (ab 0) 1232 ∗ ptsToUninit (ab 0 + 1280#64) 9456 ∗
        ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
        CliCallOwn m.Block callPtr .full call ∗ F)
      hpl_d hctx_d hrt hm (by omega) rfl fun _r0 => ?_)
  have hMergeAb : (ptsToUninit (ab 0) 1232 ∗ ptsToUninit (ab 0 + 1232#64) 48 ∗
      ptsToUninit (ab 0 + 1280#64) 9456) = ptsToUninit (ab 0) 10736 := by
    symm
    rw [ptsToUninit_add (addr := ab 0) (m := 1232) (n := 9504) (by decide),
      ptsToUninit_add (addr := ab 0 + 1232#64) (m := 48) (n := 9456) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := sretPtr) (m := 8) (n := 336) (by decide)]
  dsimp only [runWpOps]; simp only [sepConj_assoc]
  v5_ipm_do (repeat (first | prog_pure | prog_store))
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToU64 sretPtr .full 0xffffffffffffffff#64 ∗ ptsToUninit (sretPtr + 8#64) 336 ∗
      (StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗
        ptsToUninit (ab 0) 1232 ∗ ptsToUninit (ab 0 + 1232#64) 48 ∗
        ptsToUninit (ab 0 + 1280#64) 9456 ∗ CliCallOwn m.Block callPtr .full call ∗ F)) ?_
  refine @elimUninit_pack_err_sret pl m.Block sretPtr _ _
    (run_wpOps_elimUninit_call (by decide : (8 : SymId) ≠ 77)) hsret ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗
      (ptsToUninit (ab 0) 1232 ∗ ptsToUninit (ab 0 + 1232#64) 48 ∗
        ptsToUninit (ab 0 + 1280#64) 9456) ∗
      CliRunResultOwn pl m.Block sretPtr none ∗ CliCallOwn m.Block callPtr .full call ∗ F) ?_
  rw [hMergeAb]
  refine run_call_drop_stores m storesPtr st pa sa
    (ptsToUninit (ab 0) 10736 ∗ CliRunResultOwn pl m.Block sretPtr none ∗
      CliCallOwn m.Block callPtr .full call ∗ F)
    hpl_d hctx_d hrt hm hStack rfl ?_
  let Fdone := CliRunResultOwn pl m.Block sretPtr none ∗ ptsToUninit storesPtr 320 ∗ F
  refine Entails.trans (by dsimp only [Fdone]; sep_perm :
    _ ⊢ CliCallOwn m.Block callPtr .full call ∗ (ptsToUninit (ab 0) 10736 ∗ m.Heap pa sa ∗ Fdone)) ?_
  cases call with
  | keygen meName meDev n =>
    dsimp only [CliCallOwn]
    refine sepExists_l fun tail12 => pure_l fun ⟨_, htail12⟩ => ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ CliAddressOwn m.Block (callPtr + 8#64) .full meName meDev ∗
        (ptsToU64 callPtr .full speTagBaseWord ∗ ptsToU32 (callPtr + 40#64) .full n ∗
          ptsTo (callPtr + 44#64) .full tail12 ∗ ptsToUninit (ab 0) 10736 ∗ m.Heap pa sa ∗ Fdone)) ?_
    dsimp only [CliAddressOwn]
    refine sepExists_l fun pad7 => pure_l fun ⟨_, hpad7⟩ => ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ RustVecU8Own m.Block (callPtr + 8#64) .full meName ∗
        (ptsToU64 callPtr .full speTagBaseWord ∗ ptsToU8 ((callPtr + 8#64) + 24#64) .full meDev ∗
          ptsTo ((callPtr + 8#64) + 25#64) .full pad7 ∗ ptsToU32 (callPtr + 40#64) .full n ∗
          ptsTo (callPtr + 44#64) .full tail12 ∗
          ptsToUninit (ab 0) 10736 ∗ m.Heap pa sa ∗ Fdone)) ?_
    refine Entails.trans (sepConj_mono_left _ (rustVecU8Own_open_slice m.Block (callPtr + 8#64) .full meName)) ?_
    refine sepExists_l fun cap => sepExists_l fun ptr => pure_l fun ⟨_, hle, h63, hne, hbnd, _⟩ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo ptr .full meName ∗ VecU8Tail m.Block cap ptr .full meName) ∗
        (ptsToU64 callPtr .full speTagBaseWord ∗
          ptsToU64 (callPtr + 8#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (callPtr + 16#64) .full ptr ∗
          ptsToU64 (callPtr + 24#64) .full (BitVec.ofNat 64 meName.length) ∗
          ptsToU8 (callPtr + 32#64) .full meDev ∗ ptsTo (callPtr + 33#64) .full pad7 ∗
          ptsToU32 (callPtr + 40#64) .full n ∗ ptsTo (callPtr + 44#64) .full tail12 ∗
          ptsToUninit (ab 0) 10736 ∗ m.Heap pa sa ∗ Fdone)) ?_
    refine Entails.trans (sepConj_mono_left _ (bupd_vecTail_to_raw m.Block cap ptr meName hle hne)) ?_
    refine bupd_elim_l ?_
    dsimp only [runWpOps]; v5_ipm_do (repeat (first | prog_pure | prog_load))
    dsimp only [wpOps]; prog_term
    rw [show speTagBaseWord.slt 0#64 = true by decide]; simp only [↓reduceIte]
    split_ifs with hC
    · exact absurd hC (by decide)
    prog_enter; v5_ipm_do (repeat prog_pure)
    dsimp only [wpOps]; prog_term
    split_ifs with hC2
    swap; exact absurd (by decide) hC2
    refine Entails.trans (by sep_perm)
      (run_b15_ok m callPtr ptr cap pa sa
        (ptsToU64 callPtr .full speTagBaseWord ∗
          ptsToU64 (callPtr + 24#64) .full (BitVec.ofNat 64 meName.length) ∗
          ptsToU8 (callPtr + 32#64) .full meDev ∗ ptsTo (callPtr + 33#64) .full pad7 ∗
          ptsToU32 (callPtr + 40#64) .full n ∗ ptsTo (callPtr + 44#64) .full tail12 ∗ Fdone)
        hpl_d hrt hm hAb (by omega) h63 ?_ ?_)
    · refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToU64 callPtr .full speTagBaseWord ∗
          ptsToU64 (callPtr + 8#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (callPtr + 16#64) .full ptr ∗
          ptsToU64 (callPtr + 24#64) .full (BitVec.ofNat 64 meName.length) ∗
          ptsToU8 (callPtr + 32#64) .full meDev ∗ ptsTo (callPtr + 33#64) .full pad7 ∗
          ptsToU32 (callPtr + 40#64) .full n ∗ ptsTo (callPtr + 44#64) .full tail12) ∗
          (ptsToUninit (ab 0) 10736 ∗ m.Heap pa sa ∗ Fdone)) ?_
      refine Entails.trans (sepConj_mono_left _ (bupd_reclaim_call_keygen callPtr ptr cap meName.length meDev n pad7 tail12 hpad7 htail12)) ?_
      refine bupd_elim_l ?_
      exact Entails.trans (by dsimp only [Fdone]; sep_perm) hRet
    · refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToU64 callPtr .full speTagBaseWord ∗
          ptsToU64 (callPtr + 8#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (callPtr + 16#64) .full ptr ∗
          ptsToU64 (callPtr + 24#64) .full (BitVec.ofNat 64 meName.length) ∗
          ptsToU8 (callPtr + 32#64) .full meDev ∗ ptsTo (callPtr + 33#64) .full pad7 ∗
          ptsToU32 (callPtr + 40#64) .full n ∗ ptsTo (callPtr + 44#64) .full tail12) ∗
          (m.Heap pa sa ∗ Fdone)) ?_
      refine Entails.trans (sepConj_mono_left _ (bupd_reclaim_call_keygen callPtr ptr cap meName.length meDev n pad7 tail12 hpad7 htail12)) ?_
      refine bupd_elim_l ?_
      exact Entails.trans (by dsimp only [Fdone]; sep_perm) hTail
  | send peerName peerDev =>
    dsimp only [CliCallOwn]
    refine sepExists_l fun tail16 => pure_l fun ⟨_, htail16⟩ => ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ CliAddressOwn m.Block (callPtr + 8#64) .full peerName peerDev ∗
        (ptsToU64 callPtr .full (speTagBaseWord + 2#64) ∗
          ptsTo (callPtr + 40#64) .full tail16 ∗ ptsToUninit (ab 0) 10736 ∗ m.Heap pa sa ∗ Fdone)) ?_
    dsimp only [CliAddressOwn]
    refine sepExists_l fun pad7 => pure_l fun ⟨_, hpad7⟩ => ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ RustVecU8Own m.Block (callPtr + 8#64) .full peerName ∗
        (ptsToU64 callPtr .full (speTagBaseWord + 2#64) ∗
          ptsToU8 ((callPtr + 8#64) + 24#64) .full peerDev ∗
          ptsTo ((callPtr + 8#64) + 25#64) .full pad7 ∗ ptsTo (callPtr + 40#64) .full tail16 ∗
          ptsToUninit (ab 0) 10736 ∗ m.Heap pa sa ∗ Fdone)) ?_
    refine Entails.trans (sepConj_mono_left _ (rustVecU8Own_open_slice m.Block (callPtr + 8#64) .full peerName)) ?_
    refine sepExists_l fun cap => sepExists_l fun ptr => pure_l fun ⟨_, hle, h63, hne, hbnd, _⟩ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo ptr .full peerName ∗ VecU8Tail m.Block cap ptr .full peerName) ∗
        (ptsToU64 callPtr .full (speTagBaseWord + 2#64) ∗
          ptsToU64 (callPtr + 8#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (callPtr + 16#64) .full ptr ∗
          ptsToU64 (callPtr + 24#64) .full (BitVec.ofNat 64 peerName.length) ∗
          ptsToU8 (callPtr + 32#64) .full peerDev ∗ ptsTo (callPtr + 33#64) .full pad7 ∗
          ptsTo (callPtr + 40#64) .full tail16 ∗
          ptsToUninit (ab 0) 10736 ∗ m.Heap pa sa ∗ Fdone)) ?_
    refine Entails.trans (sepConj_mono_left _ (bupd_vecTail_to_raw m.Block cap ptr peerName hle hne)) ?_
    refine bupd_elim_l ?_
    dsimp only [runWpOps]; v5_ipm_do (repeat (first | prog_pure | prog_load))
    dsimp only [wpOps]; prog_term
    rw [show (speTagBaseWord + 2#64).slt 0#64 = true by decide]; simp only [↓reduceIte]
    split_ifs with hC
    swap; exact absurd (by decide) hC
    prog_enter; v5_ipm_do (repeat prog_pure)
    dsimp only [wpOps]; prog_term
    refine Entails.trans (by sep_perm)
      (run_b15_ok m callPtr ptr cap pa sa
        (ptsToU64 callPtr .full (speTagBaseWord + 2#64) ∗
          ptsToU64 (callPtr + 24#64) .full (BitVec.ofNat 64 peerName.length) ∗
          ptsToU8 (callPtr + 32#64) .full peerDev ∗ ptsTo (callPtr + 33#64) .full pad7 ∗
          ptsTo (callPtr + 40#64) .full tail16 ∗ Fdone)
        hpl_d hrt hm hAb (by omega) h63 ?_ ?_)
    · refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToU64 callPtr .full (speTagBaseWord + 2#64) ∗
          ptsToU64 (callPtr + 8#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (callPtr + 16#64) .full ptr ∗
          ptsToU64 (callPtr + 24#64) .full (BitVec.ofNat 64 peerName.length) ∗
          ptsToU8 (callPtr + 32#64) .full peerDev ∗ ptsTo (callPtr + 33#64) .full pad7 ∗
          ptsTo (callPtr + 40#64) .full tail16) ∗
          (ptsToUninit (ab 0) 10736 ∗ m.Heap pa sa ∗ Fdone))
        (Entails.trans (sepConj_mono_left _ (bupd_reclaim_call_tagged callPtr (speTagBaseWord + 2#64) ptr cap peerName.length peerDev pad7 tail16 hpad7 htail16))
          (bupd_elim_l (Entails.trans (by dsimp only [Fdone]; sep_perm) hRet)))
    · refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToU64 callPtr .full (speTagBaseWord + 2#64) ∗
          ptsToU64 (callPtr + 8#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (callPtr + 16#64) .full ptr ∗
          ptsToU64 (callPtr + 24#64) .full (BitVec.ofNat 64 peerName.length) ∗
          ptsToU8 (callPtr + 32#64) .full peerDev ∗ ptsTo (callPtr + 33#64) .full pad7 ∗
          ptsTo (callPtr + 40#64) .full tail16) ∗
          (m.Heap pa sa ∗ Fdone))
        (Entails.trans (sepConj_mono_left _ (bupd_reclaim_call_tagged callPtr (speTagBaseWord + 2#64) ptr cap peerName.length peerDev pad7 tail16 hpad7 htail16))
          (bupd_elim_l (Entails.trans (by dsimp only [Fdone]; sep_perm) hTail)))
  | recv peerName peerDev =>
    dsimp only [CliCallOwn]
    refine sepExists_l fun tail16 => pure_l fun ⟨_, htail16⟩ => ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ CliAddressOwn m.Block (callPtr + 8#64) .full peerName peerDev ∗
        (ptsToU64 callPtr .full (speTagBaseWord + 3#64) ∗
          ptsTo (callPtr + 40#64) .full tail16 ∗ ptsToUninit (ab 0) 10736 ∗ m.Heap pa sa ∗ Fdone)) ?_
    dsimp only [CliAddressOwn]
    refine sepExists_l fun pad7 => pure_l fun ⟨_, hpad7⟩ => ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ RustVecU8Own m.Block (callPtr + 8#64) .full peerName ∗
        (ptsToU64 callPtr .full (speTagBaseWord + 3#64) ∗
          ptsToU8 ((callPtr + 8#64) + 24#64) .full peerDev ∗
          ptsTo ((callPtr + 8#64) + 25#64) .full pad7 ∗ ptsTo (callPtr + 40#64) .full tail16 ∗
          ptsToUninit (ab 0) 10736 ∗ m.Heap pa sa ∗ Fdone)) ?_
    refine Entails.trans (sepConj_mono_left _ (rustVecU8Own_open_slice m.Block (callPtr + 8#64) .full peerName)) ?_
    refine sepExists_l fun cap => sepExists_l fun ptr => pure_l fun ⟨_, hle, h63, hne, hbnd, _⟩ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo ptr .full peerName ∗ VecU8Tail m.Block cap ptr .full peerName) ∗
        (ptsToU64 callPtr .full (speTagBaseWord + 3#64) ∗
          ptsToU64 (callPtr + 8#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (callPtr + 16#64) .full ptr ∗
          ptsToU64 (callPtr + 24#64) .full (BitVec.ofNat 64 peerName.length) ∗
          ptsToU8 (callPtr + 32#64) .full peerDev ∗ ptsTo (callPtr + 33#64) .full pad7 ∗
          ptsTo (callPtr + 40#64) .full tail16 ∗
          ptsToUninit (ab 0) 10736 ∗ m.Heap pa sa ∗ Fdone)) ?_
    refine Entails.trans (sepConj_mono_left _ (bupd_vecTail_to_raw m.Block cap ptr peerName hle hne)) ?_
    refine bupd_elim_l ?_
    dsimp only [runWpOps]; v5_ipm_do (repeat (first | prog_pure | prog_load))
    dsimp only [wpOps]; prog_term
    rw [show (speTagBaseWord + 3#64).slt 0#64 = true by decide]; simp only [↓reduceIte]
    split_ifs with hC
    swap; exact absurd (by decide) hC
    prog_enter; v5_ipm_do (repeat prog_pure)
    dsimp only [wpOps]; prog_term
    refine Entails.trans (by sep_perm)
      (run_b15_ok m callPtr ptr cap pa sa
        (ptsToU64 callPtr .full (speTagBaseWord + 3#64) ∗
          ptsToU64 (callPtr + 24#64) .full (BitVec.ofNat 64 peerName.length) ∗
          ptsToU8 (callPtr + 32#64) .full peerDev ∗ ptsTo (callPtr + 33#64) .full pad7 ∗
          ptsTo (callPtr + 40#64) .full tail16 ∗ Fdone)
        hpl_d hrt hm hAb (by omega) h63 ?_ ?_)
    · refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToU64 callPtr .full (speTagBaseWord + 3#64) ∗
          ptsToU64 (callPtr + 8#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (callPtr + 16#64) .full ptr ∗
          ptsToU64 (callPtr + 24#64) .full (BitVec.ofNat 64 peerName.length) ∗
          ptsToU8 (callPtr + 32#64) .full peerDev ∗ ptsTo (callPtr + 33#64) .full pad7 ∗
          ptsTo (callPtr + 40#64) .full tail16) ∗
          (ptsToUninit (ab 0) 10736 ∗ m.Heap pa sa ∗ Fdone))
        (Entails.trans (sepConj_mono_left _ (bupd_reclaim_call_tagged callPtr (speTagBaseWord + 3#64) ptr cap peerName.length peerDev pad7 tail16 hpad7 htail16))
          (bupd_elim_l (Entails.trans (by dsimp only [Fdone]; sep_perm) hRet)))
    · refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToU64 callPtr .full (speTagBaseWord + 3#64) ∗
          ptsToU64 (callPtr + 8#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (callPtr + 16#64) .full ptr ∗
          ptsToU64 (callPtr + 24#64) .full (BitVec.ofNat 64 peerName.length) ∗
          ptsToU8 (callPtr + 32#64) .full peerDev ∗ ptsTo (callPtr + 33#64) .full pad7 ∗
          ptsTo (callPtr + 40#64) .full tail16) ∗
          (m.Heap pa sa ∗ Fdone))
        (Entails.trans (sepConj_mono_left _ (bupd_reclaim_call_tagged callPtr (speTagBaseWord + 3#64) ptr cap peerName.length peerDev pad7 tail16 hpad7 htail16))
          (bupd_elim_l (Entails.trans (by dsimp only [Fdone]; sep_perm) hTail)))
  | init peerName peerDev bundleDir =>
    dsimp only [CliCallOwn]
    refine pure_l fun _ => ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ CliAddressOwn m.Block callPtr .full peerName peerDev ∗
        (RustVecU8Own m.Block (callPtr + 32#64) .full bundleDir ∗
          ptsToUninit (ab 0) 10736 ∗ m.Heap pa sa ∗ Fdone)) ?_
    dsimp only [CliAddressOwn]
    refine sepExists_l fun pad7 => pure_l fun ⟨_, hpad7⟩ => ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ RustVecU8Own m.Block callPtr .full peerName ∗
        (RustVecU8Own m.Block (callPtr + 32#64) .full bundleDir ∗
          ptsToU8 (callPtr + 24#64) .full peerDev ∗ ptsTo (callPtr + 25#64) .full pad7 ∗
          ptsToUninit (ab 0) 10736 ∗ m.Heap pa sa ∗ Fdone)) ?_
    refine Entails.trans (sepConj_mono_left _ (rustVecU8Own_open_slice m.Block callPtr .full peerName)) ?_
    refine sepExists_l fun rCap => sepExists_l fun rPtr => pure_l fun ⟨_, hrLe, hr63, hrNe, hrBnd, _⟩ => ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ RustVecU8Own m.Block (callPtr + 32#64) .full bundleDir ∗
        (ptsToU64 callPtr .full (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (callPtr + 8#64) .full rPtr ∗
          ptsToU64 (callPtr + 16#64) .full (BitVec.ofNat 64 peerName.length) ∗
          ptsTo rPtr .full peerName ∗ VecU8Tail m.Block rCap rPtr .full peerName ∗
          ptsToU8 (callPtr + 24#64) .full peerDev ∗ ptsTo (callPtr + 25#64) .full pad7 ∗
          ptsToUninit (ab 0) 10736 ∗ m.Heap pa sa ∗ Fdone)) ?_
    refine Entails.trans (sepConj_mono_left _ (rustVecU8Own_open_slice m.Block (callPtr + 32#64) .full bundleDir)) ?_
    refine sepExists_l fun bCap => sepExists_l fun bPtr => pure_l fun ⟨_, hbLe, hb63, hbNe, hbBnd, _⟩ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo rPtr .full peerName ∗ VecU8Tail m.Block rCap rPtr .full peerName) ∗
        (ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir) ∗
        (ptsToU64 callPtr .full (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (callPtr + 8#64) .full rPtr ∗
          ptsToU64 (callPtr + 16#64) .full (BitVec.ofNat 64 peerName.length) ∗
          ptsToU8 (callPtr + 24#64) .full peerDev ∗ ptsTo (callPtr + 25#64) .full pad7 ∗
          ptsToU64 (callPtr + 32#64) .full (BitVec.ofNat 64 bCap) ∗
          ptsToU64 (callPtr + 40#64) .full bPtr ∗
          ptsToU64 (callPtr + 48#64) .full (BitVec.ofNat 64 bundleDir.length) ∗
          ptsToUninit (ab 0) 10736 ∗ m.Heap pa sa ∗ Fdone)) ?_
    refine Entails.trans (sepConj_mono (bupd_vecTail_to_raw m.Block rCap rPtr peerName hrLe hrNe)
      (sepConj_mono_left _ (bupd_vecTail_to_raw m.Block bCap bPtr bundleDir hbLe hbNe))) ?_
    refine bupd_elim_l ?_
    refine Entails.trans (by sep_perm : _ ⊢ |==> RawHeapBuf m.Block bCap bPtr ∗ _)
      (bupd_elim_l ?_)
    dsimp only [runWpOps]; v5_ipm_do (repeat (first | prog_pure | prog_load))
    dsimp only [wpOps]; prog_term
    rw [run_b8_init_slt hr63]; simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with hC
    · exact absurd hC (by decide)
    prog_enter; v5_ipm_do (repeat prog_pure)
    dsimp only [wpOps]; prog_term
    prog_enter; v5_ipm_do (repeat prog_pure)
    dsimp only [wpOps]; prog_term
    have hB12 : (ptsToUninit (ab 0) 10736 ∗
        ptsToU64 callPtr .full (BitVec.ofNat 64 rCap) ∗
        ptsToU64 (callPtr + 8#64) .full rPtr ∗
        ptsToU64 (callPtr + 16#64) .full (BitVec.ofNat 64 peerName.length) ∗
        ptsToU8 (callPtr + 24#64) .full peerDev ∗ ptsTo (callPtr + 25#64) .full pad7 ∗
        ptsToU64 (callPtr + 32#64) .full (BitVec.ofNat 64 bCap) ∗
        ptsToU64 (callPtr + 40#64) .full bPtr ∗
        ptsToU64 (callPtr + 48#64) .full (BitVec.ofNat 64 bundleDir.length) ∗
        RawHeapBuf m.Block bCap bPtr ∗ m.Heap pa sa ∗ Fdone) ⊢
        runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 12 [Val.int .w64 callPtr] := by
      refine Entails.trans (by sep_perm)
        (run_b12_ok m callPtr bPtr bCap pa sa
          (ptsToU64 callPtr .full (BitVec.ofNat 64 rCap) ∗
            ptsToU64 (callPtr + 8#64) .full rPtr ∗
            ptsToU64 (callPtr + 16#64) .full (BitVec.ofNat 64 peerName.length) ∗
            ptsToU8 (callPtr + 24#64) .full peerDev ∗ ptsTo (callPtr + 25#64) .full pad7 ∗
            ptsToU64 (callPtr + 48#64) .full (BitVec.ofNat 64 bundleDir.length) ∗ Fdone)
          hpl_d hrt hm hAb (by omega) hb63 ?_ ?_)
      · refine Entails.trans (by sep_perm :
          _ ⊢ (ptsToU64 callPtr .full (BitVec.ofNat 64 rCap) ∗
            ptsToU64 (callPtr + 8#64) .full rPtr ∗
            ptsToU64 (callPtr + 16#64) .full (BitVec.ofNat 64 peerName.length) ∗
            ptsToU8 (callPtr + 24#64) .full peerDev ∗ ptsTo (callPtr + 25#64) .full pad7 ∗
            ptsToU64 (callPtr + 32#64) .full (BitVec.ofNat 64 bCap) ∗
            ptsToU64 (callPtr + 40#64) .full bPtr ∗
            ptsToU64 (callPtr + 48#64) .full (BitVec.ofNat 64 bundleDir.length)) ∗
            (ptsToUninit (ab 0) 10736 ∗ m.Heap pa sa ∗ Fdone))
          (Entails.trans (sepConj_mono_left _ (bupd_reclaim_call_init callPtr rPtr bPtr rCap peerName.length bCap bundleDir.length peerDev pad7 hpad7))
            (bupd_elim_l (Entails.trans (by dsimp only [Fdone]; sep_perm) hRet)))
      · refine Entails.trans (by sep_perm :
          _ ⊢ (ptsToU64 callPtr .full (BitVec.ofNat 64 rCap) ∗
            ptsToU64 (callPtr + 8#64) .full rPtr ∗
            ptsToU64 (callPtr + 16#64) .full (BitVec.ofNat 64 peerName.length) ∗
            ptsToU8 (callPtr + 24#64) .full peerDev ∗ ptsTo (callPtr + 25#64) .full pad7 ∗
            ptsToU64 (callPtr + 32#64) .full (BitVec.ofNat 64 bCap) ∗
            ptsToU64 (callPtr + 40#64) .full bPtr ∗
            ptsToU64 (callPtr + 48#64) .full (BitVec.ofNat 64 bundleDir.length)) ∗
            (m.Heap pa sa ∗ Fdone))
          (Entails.trans (sepConj_mono_left _ (bupd_reclaim_call_init callPtr rPtr bPtr rCap peerName.length bCap bundleDir.length peerDev pad7 hpad7))
            (bupd_elim_l (Entails.trans (by dsimp only [Fdone]; sep_perm) hTail)))
    by_cases hrZ : BitVec.ofNat 64 rCap = 0#64
    · rw [hrZ] at hB12; simp only [hrZ, beq_self_eq_true, ↓reduceIte]
      rw [rawHeapBuf_eq_emp_of_zero m.Block rCap rPtr hrZ hr63]
      exact Entails.trans (by sep_perm) hB12
    · have hBeq : (BitVec.ofNat 64 rCap == 0#64) = false := beq_false_of_ne hrZ
      simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
      prog_enter
      v5_ipm_do (repeat (first | prog_pure | prog_load))
      refine Entails.trans (by sep_perm :
        _ ⊢ RawHeapBuf m.Block rCap rPtr ∗
          (ptsToUninit (ab 0) 10736 ∗ ptsToU64 callPtr .full (BitVec.ofNat 64 rCap) ∗
            ptsToU64 (callPtr + 8#64) .full rPtr ∗
            ptsToU64 (callPtr + 16#64) .full (BitVec.ofNat 64 peerName.length) ∗
            ptsToU8 (callPtr + 24#64) .full peerDev ∗ ptsTo (callPtr + 25#64) .full pad7 ∗
            ptsToU64 (callPtr + 32#64) .full (BitVec.ofNat 64 bCap) ∗
            ptsToU64 (callPtr + 40#64) .full bPtr ∗
            ptsToU64 (callPtr + 48#64) .full (BitVec.ofNat 64 bundleDir.length) ∗
            RawHeapBuf m.Block bCap bPtr ∗ m.Heap pa sa ∗ Fdone)) ?_
      refine Entails.trans (sepConj_mono_left _ (bupd_rawHeapBuf_to_uninit m.Block rCap rPtr hrZ hr63)) ?_
      refine pure_l fun ⟨_, hrNe'⟩ => ?_
      refine Entails.trans (by sep_perm)
        (run_call_dealloc m rPtr rCap pa sa
          (ptsToUninit (ab 0) 10736 ∗ ptsToU64 callPtr .full (BitVec.ofNat 64 rCap) ∗
            ptsToU64 (callPtr + 8#64) .full rPtr ∗
            ptsToU64 (callPtr + 16#64) .full (BitVec.ofNat 64 peerName.length) ∗
            ptsToU8 (callPtr + 24#64) .full peerDev ∗ ptsTo (callPtr + 25#64) .full pad7 ∗
            ptsToU64 (callPtr + 32#64) .full (BitVec.ofNat 64 bCap) ∗
            ptsToU64 (callPtr + 40#64) .full bPtr ∗
            ptsToU64 (callPtr + 48#64) .full (BitVec.ofNat 64 bundleDir.length) ∗
            RawHeapBuf m.Block bCap bPtr ∗ Fdone)
          hpl_d hrt hm (by omega) hrNe' rfl ?_)
      dsimp only [runWpOps, wpOps]; prog_term
      exact Entails.trans (by sep_perm) hB12

/-! ## 5. Post-Dispatch Error Cleanup Chain (`B307`, `B306`, `B304`, `B302`) -/

/-- `B307 -> B308`: drops `Stores` at `storesPtr` and returns. -/
theorem run_b307_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (m : MallocngIface onExit pl) (storesPtr : BitVec 64) (st : StoresState) (pa sa : Nat) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee)
    (hRet : (m.Heap pa sa ∗ ptsToUninit storesPtr 320 ∗ F) ⊢ retPost []) :
    (StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 307 [Val.int .w64 storesPtr] := by
  dsimp only [runWpBlock]; prog_enter; v5_ipm_do (repeat prog_pure)
  refine run_call_drop_stores m storesPtr st pa sa F hpl_d hctx_d hrt hm hStack rfl ?_
  dsimp only [runWpOps, wpOps]; prog_term
  exact Entails.trans hRet run_b308_ok

/-- `B306 -> B307 -> B308`: deallocates `(ptr, cap)` then drops `Stores`. -/
theorem run_b306_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (m : MallocngIface onExit pl) (ptr storesPtr : BitVec 64) (cap pa sa : Nat)
    (st : StoresState) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee) (hNe : ptr ≠ 0#64)
    (hRet : (m.Heap pa sa ∗ ptsToUninit storesPtr 320 ∗ F) ⊢ retPost []) :
    (ptsToUninit ptr cap ∗ m.Block ptr cap ∗ StoresOwn pl m.Block storesPtr .full st ∗
      m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 306
        [Val.int .w64 ptr, Val.int .w64 (BitVec.ofNat 64 cap), Val.int .w64 storesPtr] := by
  dsimp only [runWpBlock]; prog_enter; v5_ipm_do (repeat prog_pure)
  refine Entails.trans (by sep_perm)
    (run_call_dealloc m ptr cap pa sa (StoresOwn pl m.Block storesPtr .full st ∗ F)
      hpl_d hrt hm (by omega) hNe rfl ?_)
  dsimp only [runWpOps, wpOps]; prog_term
  exact Entails.trans (by sep_perm) (run_b307_ok m storesPtr st pa sa F hpl_d hctx_d hrt hm hStack hRet)

/-- `B304..B308`: drops `me.name` (`RawHeapBuf` at `ab 0 + 672/680`), then drops `Stores`. -/
theorem run_b304_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (m : MallocngIface onExit pl) (storesPtr mePtr : BitVec 64) (meCap pa sa : Nat)
    (st : StoresState) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee) (h63 : meCap < 2 ^ 63)
    (hRet : (m.Heap pa sa ∗ ptsToUninit storesPtr 320 ∗
        ptsToU64 (ab 0 + 672#64) .full (BitVec.ofNat 64 meCap) ∗
        ptsToU64 (ab 0 + 680#64) .full mePtr ∗ F) ⊢ retPost []) :
    (ptsToU64 (ab 0 + 672#64) .full (BitVec.ofNat 64 meCap) ∗
      ptsToU64 (ab 0 + 680#64) .full mePtr ∗ RawHeapBuf m.Block meCap mePtr ∗
      StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 304 [Val.int .w64 storesPtr] := by
  dsimp only [runWpBlock]; prog_enter
  v5_ipm_do (repeat (first | prog_pure | prog_load))
  dsimp only [wpOps]; prog_term
  by_cases hZ : BitVec.ofNat 64 meCap = 0#64
  · rw [hZ] at hRet; simp only [hZ, beq_self_eq_true, ↓reduceIte]
    rw [rawHeapBuf_eq_emp_of_zero m.Block meCap mePtr hZ h63]
    exact Entails.trans (by sep_perm)
      (run_b307_ok m storesPtr st pa sa
        (ptsToU64 (ab 0 + 672#64) .full 0#64 ∗
          ptsToU64 (ab 0 + 680#64) .full mePtr ∗ F)
        hpl_d hctx_d hrt hm hStack (Entails.trans (by sep_perm) hRet))
  · have hBeq : (BitVec.ofNat 64 meCap == 0#64) = false := beq_false_of_ne hZ
    simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
    prog_enter
    v5_ipm_do (repeat (first | prog_pure | prog_load))
    dsimp only [wpOps]; prog_term
    refine Entails.trans (by sep_perm :
      _ ⊢ RawHeapBuf m.Block meCap mePtr ∗
        (ptsToU64 (ab 0 + 672#64) .full (BitVec.ofNat 64 meCap) ∗
          ptsToU64 (ab 0 + 680#64) .full mePtr ∗
          StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F)) ?_
    refine Entails.trans (sepConj_mono_left _ (bupd_rawHeapBuf_to_uninit m.Block meCap mePtr hZ h63)) ?_
    refine pure_l fun ⟨_, hNe⟩ => ?_
    exact Entails.trans (by sep_perm)
      (run_b306_ok m mePtr storesPtr meCap pa sa st
        (ptsToU64 (ab 0 + 672#64) .full (BitVec.ofNat 64 meCap) ∗
          ptsToU64 (ab 0 + 680#64) .full mePtr ∗ F)
        hpl_d hctx_d hrt hm hStack hNe (Entails.trans (by sep_perm) hRet))

/-- `B302..B308`: drops `p` (`RawHeapBuf`), then `me.name` (`B304`), then `Stores` (`B307`). -/
theorem run_b302_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (m : MallocngIface onExit pl) (storesPtr pPtr mePtr : BitVec 64) (pCap meCap pa sa : Nat)
    (st : StoresState) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee) (hp63 : pCap < 2 ^ 63) (hme63 : meCap < 2 ^ 63)
    (hRet : (m.Heap pa sa ∗ ptsToUninit storesPtr 320 ∗
        ptsToU64 (ab 0 + 672#64) .full (BitVec.ofNat 64 meCap) ∗
        ptsToU64 (ab 0 + 680#64) .full mePtr ∗ F) ⊢ retPost []) :
    (RawHeapBuf m.Block pCap pPtr ∗
      ptsToU64 (ab 0 + 672#64) .full (BitVec.ofNat 64 meCap) ∗
      ptsToU64 (ab 0 + 680#64) .full mePtr ∗ RawHeapBuf m.Block meCap mePtr ∗
      StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 302
        [Val.int .w64 storesPtr, Val.int .w64 (BitVec.ofNat 64 pCap), Val.int .w64 pPtr] := by
  dsimp only [runWpBlock]; prog_enter; v5_ipm_do (repeat prog_pure)
  dsimp only [wpOps]; prog_term
  by_cases hZ : BitVec.ofNat 64 pCap = 0#64
  · simp only [hZ, beq_self_eq_true, ↓reduceIte]
    rw [rawHeapBuf_eq_emp_of_zero m.Block pCap pPtr hZ hp63]
    exact Entails.trans (by sep_perm)
      (run_b304_ok m storesPtr mePtr meCap pa sa st F hpl_d hctx_d hrt hm hStack hme63 hRet)
  · have hBeq : (BitVec.ofNat 64 pCap == 0#64) = false := beq_false_of_ne hZ
    simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
    prog_enter; v5_ipm_do (repeat prog_pure)
    refine Entails.trans (sepConj_mono_left _ (bupd_rawHeapBuf_to_uninit m.Block pCap pPtr hZ hp63)) ?_
    refine pure_l fun ⟨_, hNe⟩ => ?_
    refine Entails.trans (by sep_perm)
      (run_call_dealloc m pPtr pCap pa sa
        (ptsToU64 (ab 0 + 672#64) .full (BitVec.ofNat 64 meCap) ∗
          ptsToU64 (ab 0 + 680#64) .full mePtr ∗ RawHeapBuf m.Block meCap mePtr ∗
          StoresOwn pl m.Block storesPtr .full st ∗ F)
        hpl_d hrt hm (by omega) hNe rfl ?_)
    dsimp only [runWpOps, wpOps]; prog_term
    exact Entails.trans (by sep_perm)
      (run_b304_ok m storesPtr mePtr meCap pa sa st F hpl_d hctx_d hrt hm hStack hme63 hRet)

/-! ## 6. `Ok((stores, out))` Cleanup & `memcpy` Assembly (`B126`, `B123`, `B121`) -/

/-- `B126 -> B308`: assembles `Ok((st', out))` into `sretPtr` via two `memcpy` calls and returns. -/
theorem run_b126_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl) (sretPtr storesPtr : BitVec 64)
    (st' : StoresState) (out : List (BitVec 8)) (F : SepProp)
    (hpl_hrm : CliHrmPlacement pl)
    (hctx_mc : ctx ⊢ AtomSep.ObjLink.CodeAtomLoaded VerifiedLibraries.MuslRust.memcpyAtom pl)
    (hAb : (ab 0).toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hRet : (ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 1232#64) 344 ∗
        CliRunResultOwn pl m.Block sretPtr (some (st', out)) ∗
        ptsToUninit storesPtr 320 ∗ F) ⊢ retPost []) :
    (StoresOwn pl m.Block storesPtr .full st' ∗
      RustVecU8Own m.Block (ab 0 + 520#64) .full out ∗
      ptsToUninit (ab 0 + 1232#64) 344 ∗
      ptsToUninit sretPtr 344 ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 126
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr] := by
  dsimp only [runWpBlock]; prog_enter
  have h4d0_bnd : (ab 0 + 1232#64).toNat + 344 ≤ 2 ^ 64 := by bv_omega
  refine Entails.trans (sepConj_mono_left _ (storesOwn_detach pl m.Block storesPtr st')) ?_
  refine sepExists_l fun bs320 => pure_l fun ⟨_, hbs320⟩ => ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ RustVecU8Own m.Block (ab 0 + 520#64) .full out ∗
      (ptsTo storesPtr .full bs320 ∗ StoresDetached pl m.Block st' bs320 ∗
        ptsToUninit (ab 0 + 1232#64) 344 ∗ ptsToUninit sretPtr 344 ∗ F)) ?_
  refine Entails.trans (sepConj_mono_left _ (rustVecU8Own_open_slice m.Block (ab 0 + 520#64) .full out)) ?_
  refine sepExists_l fun outCap => sepExists_l fun outPtr =>
    pure_l fun ⟨_, hout_le, hout_c63, hout_ne, hout_bnd, _⟩ => ?_
  rw [ptsToUninit_add (addr := ab 0 + 1232#64) (m := 320) (n := 24) (by decide),
      ptsToUninit_add (addr := (ab 0 + 1232#64) + 320#64) (m := 16) (n := 8) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  v5_ipm_do (repeat prog_pure)
  refine Entails.trans (by sep_perm)
    (run_call_memcpy (ab 0 + 1232#64) storesPtr .full bs320 320
      (StoresDetached pl m.Block st' bs320 ∗
        ptsToU64 (ab 0 + 520#64) .full (BitVec.ofNat 64 outCap) ∗
        ptsToU64 (ab 0 + 528#64) .full outPtr ∗
        ptsToU64 (ab 0 + 536#64) .full (BitVec.ofNat 64 out.length) ∗
        ptsTo outPtr .full out ∗ VecU8Tail m.Block outCap outPtr .full out ∗
        ptsToUninit (ab 0 + 1552#64) 16 ∗ ptsToUninit (ab 0 + 1568#64) 8 ∗
        ptsToUninit sretPtr 344 ∗ F)
      hpl_hrm hctx_mc hbs320 (by omega) hstores (by decide) rfl ?_)
  have hv16 := ptsToU64_pair_eq (ab 0 + 520#64) (BitVec.ofNat 64 outCap) outPtr
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv16
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 520#64) .full (BitVec.ofNat 64 outCap) ∗
      ptsToU64 (ab 0 + 528#64) .full outPtr) ∗
      (ptsTo (ab 0 + 1232#64) .full bs320 ∗ ptsTo storesPtr .full bs320 ∗
        StoresDetached pl m.Block st' bs320 ∗
        ptsToU64 (ab 0 + 536#64) .full (BitVec.ofNat 64 out.length) ∗
        ptsTo outPtr .full out ∗ VecU8Tail m.Block outCap outPtr .full out ∗
        ptsToUninit (ab 0 + 1552#64) 16 ∗ ptsToUninit (ab 0 + 1568#64) 8 ∗
        ptsToUninit sretPtr 344 ∗ F)) ?_
  rw [hv16, ← leBytes128_append64]
  dsimp only [runWpOps]
  v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store))
  dsimp only [Val.encodeLE]
  rw [leBytes128_append64]
  let bsVec24 := leBytes64 (BitVec.ofNat 64 outCap) ++ leBytes64 outPtr ++
    leBytes64 (BitVec.ofNat 64 out.length)
  let bs344 := bs320 ++ bsVec24
  have hbs344 : bs344.length = 344 := by simp [bs344, bsVec24, hbs320, leBytes64]
  have hjoin344 : (ptsTo (ab 0 + 1232#64) .full bs320 ∗
      ptsTo (ab 0 + 1552#64) .full (leBytes64 (BitVec.ofNat 64 outCap) ++ leBytes64 outPtr) ∗
      ptsToU64 (ab 0 + 1568#64) .full (BitVec.ofNat 64 out.length)) =
      ptsTo (ab 0 + 1232#64) .full bs344 := by
    dsimp only [ptsToU64, bs344, bsVec24]; symm
    rw [ptsTo_append (addr := ab 0 + 1232#64) (by simp [hbs320, leBytes64]), hbs320]
    rw [show (ab 0 + 1232#64) + BitVec.ofNat 64 320 = ab 0 + 1552#64 by bv_omega]
    rw [ptsTo_append (addr := ab 0 + 1552#64) (by simp [leBytes64])]
    rw [show (leBytes64 (BitVec.ofNat 64 outCap) ++ leBytes64 outPtr).length = 16 from rfl]
    rw [show (ab 0 + 1552#64) + BitVec.ofNat 64 16 = ab 0 + 1568#64 by bv_omega]
  refine Entails.trans (by dsimp only [ptsToU64]; sep_perm :
    _ ⊢ (ptsTo (ab 0 + 1232#64) .full bs320 ∗
      ptsTo (ab 0 + 1552#64) .full (leBytes64 (BitVec.ofNat 64 outCap) ++ leBytes64 outPtr) ∗
      ptsToU64 (ab 0 + 1568#64) .full (BitVec.ofNat 64 out.length)) ∗
      (ptsToUninit sretPtr 344 ∗ ptsTo storesPtr .full bs320 ∗
        StoresDetached pl m.Block st' bs320 ∗
        ptsTo (ab 0 + 520#64) .full (leBytes64 (BitVec.ofNat 64 outCap) ++ leBytes64 outPtr) ∗
        ptsToU64 (ab 0 + 536#64) .full (BitVec.ofNat 64 out.length) ∗
        ptsTo outPtr .full out ∗ VecU8Tail m.Block outCap outPtr .full out ∗ F)) ?_
  rw [hjoin344]
  refine Entails.trans (by sep_perm)
    (run_call_memcpy sretPtr (ab 0 + 1232#64) .full bs344 344
      (ptsTo storesPtr .full bs320 ∗ StoresDetached pl m.Block st' bs320 ∗
        ptsTo (ab 0 + 520#64) .full (leBytes64 (BitVec.ofNat 64 outCap) ++ leBytes64 outPtr) ∗
        ptsToU64 (ab 0 + 536#64) .full (BitVec.ofNat 64 out.length) ∗
        ptsTo outPtr .full out ∗ VecU8Tail m.Block outCap outPtr .full out ∗ F)
      hpl_hrm hctx_mc hbs344 hsret h4d0_bnd (by decide) rfl ?_)
  dsimp only [runWpOps, wpOps]; prog_term
  refine Entails.trans ?_ run_b308_ok
  have hsretSplit : ptsTo sretPtr .full bs344 =
      ptsTo sretPtr .full bs320 ∗
      ptsToU64 (sretPtr + 320#64) .full (BitVec.ofNat 64 outCap) ∗
      ptsToU64 (sretPtr + 328#64) .full outPtr ∗
      ptsToU64 (sretPtr + 336#64) .full (BitVec.ofNat 64 out.length) := by
    dsimp only [ptsToU64, bs344, bsVec24]
    rw [ptsTo_append (addr := sretPtr) (by simp [hbs320, leBytes64]), hbs320]
    rw [show sretPtr + BitVec.ofNat 64 320 = sretPtr + 320#64 by bv_omega]
    rw [ptsTo_append (addr := sretPtr + 320#64) (by simp [leBytes64])]
    rw [show (leBytes64 (BitVec.ofNat 64 outCap) ++ leBytes64 outPtr).length = 16 from rfl]
    rw [show (sretPtr + 320#64) + BitVec.ofNat 64 16 = sretPtr + 336#64 by bv_omega]
    rw [ptsTo_append (addr := sretPtr + 320#64) (by simp [leBytes64])]
    rw [show (leBytes64 (BitVec.ofNat 64 outCap)).length = 8 from rfl]
    rw [show (sretPtr + 320#64) + BitVec.ofNat 64 8 = sretPtr + 328#64 by bv_omega]
    simp only [sepConj_assoc]
  rw [hsretSplit]
  have hStoresOk : (ptsTo sretPtr .full bs320 ∗ StoresDetached pl m.Block st' bs320) ⊢
      StoresOwn pl m.Block sretPtr .full st' :=
    storesOwn_reattach pl m.Block (by omega)
  have hVecOk : (ptsToU64 (sretPtr + 320#64) .full (BitVec.ofNat 64 outCap) ∗
      ptsToU64 (sretPtr + 328#64) .full outPtr ∗
      ptsToU64 (sretPtr + 336#64) .full (BitVec.ofNat 64 out.length) ∗
      ptsTo outPtr .full out ∗ VecU8Tail m.Block outCap outPtr .full out) ⊢
      RustVecU8Own m.Block (sretPtr + 320#64) .full out := by
    have hClose := rustVecU8Own_close_slice m.Block (hdrPtr := sretPtr + 320#64) (dq := .full)
      (by bv_omega) hout_le hout_c63 hout_ne hout_bnd
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hClose
    exact hClose
  have hResOk : (StoresOwn pl m.Block sretPtr .full st' ∗
      RustVecU8Own m.Block (sretPtr + 320#64) .full out) ⊢
      CliRunResultOwn pl m.Block sretPtr (some (st', out)) := by
    dsimp only [CliRunResultOwn]
    exact pure_sepConj_intro_left hsret Entails.rfl
  have hR1 := bupd_forget_bytes (ab 0 + 1232#64) bs344 hbs344
  have hR2 := bupd_forget_bytes storesPtr bs320 hbs320
  have hR3 := bupd_forget_bytes (n := 16) (ab 0 + 520#64)
    (leBytes64 (BitVec.ofNat 64 outCap) ++ leBytes64 outPtr) (by simp [leBytes64])
  have hR4 := bupd_forget_u64 (ab 0 + 536#64) (BitVec.ofNat 64 out.length)
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsTo sretPtr .full bs320 ∗ StoresDetached pl m.Block st' bs320) ∗
      (ptsToU64 (sretPtr + 320#64) .full (BitVec.ofNat 64 outCap) ∗
        ptsToU64 (sretPtr + 328#64) .full outPtr ∗
        ptsToU64 (sretPtr + 336#64) .full (BitVec.ofNat 64 out.length) ∗
        ptsTo outPtr .full out ∗ VecU8Tail m.Block outCap outPtr .full out) ∗
      ptsTo (ab 0 + 1232#64) .full bs344 ∗ ptsTo storesPtr .full bs320 ∗
      ptsTo (ab 0 + 520#64) .full (leBytes64 (BitVec.ofNat 64 outCap) ++ leBytes64 outPtr) ∗
      ptsToU64 (ab 0 + 536#64) .full (BitVec.ofNat 64 out.length) ∗ F) ?_
  refine Entails.trans (sepConj_mono hStoresOk (sepConj_mono hVecOk
    (sepConj_mono hR1 (sepConj_mono hR2 (sepConj_mono hR3 (sepConj_mono_left _ hR4)))))) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (StoresOwn pl m.Block sretPtr .full st' ∗
      RustVecU8Own m.Block (sretPtr + 320#64) .full out) ∗
      |==> ptsToUninit (ab 0 + 1232#64) 344 ∗ |==> ptsToUninit storesPtr 320 ∗
      |==> ptsToUninit (ab 0 + 520#64) 16 ∗ |==> ptsToUninit (ab 0 + 536#64) 8 ∗ F) ?_
  refine Entails.trans (sepConj_mono_left _ hResOk) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ |==> ptsToUninit (ab 0 + 1232#64) 344 ∗
      (|==> ptsToUninit storesPtr 320 ∗ |==> ptsToUninit (ab 0 + 520#64) 16 ∗
        |==> ptsToUninit (ab 0 + 536#64) 8 ∗ CliRunResultOwn pl m.Block sretPtr (some (st', out)) ∗ F))
    (bupd_elim_l ?_)
  refine Entails.trans (by sep_perm :
    _ ⊢ |==> ptsToUninit storesPtr 320 ∗
      (|==> ptsToUninit (ab 0 + 520#64) 16 ∗ |==> ptsToUninit (ab 0 + 536#64) 8 ∗
        ptsToUninit (ab 0 + 1232#64) 344 ∗ CliRunResultOwn pl m.Block sretPtr (some (st', out)) ∗ F))
    (bupd_elim_l ?_)
  refine Entails.trans (by sep_perm :
    _ ⊢ |==> ptsToUninit (ab 0 + 520#64) 16 ∗
      (|==> ptsToUninit (ab 0 + 536#64) 8 ∗ ptsToUninit storesPtr 320 ∗
        ptsToUninit (ab 0 + 1232#64) 344 ∗ CliRunResultOwn pl m.Block sretPtr (some (st', out)) ∗ F))
    (bupd_elim_l ?_)
  refine Entails.trans (by sep_perm :
    _ ⊢ |==> ptsToUninit (ab 0 + 536#64) 8 ∗
      (ptsToUninit (ab 0 + 520#64) 16 ∗ ptsToUninit storesPtr 320 ∗
        ptsToUninit (ab 0 + 1232#64) 344 ∗ CliRunResultOwn pl m.Block sretPtr (some (st', out)) ∗ F))
    (bupd_elim_l ?_)
  have hMerge520 : (ptsToUninit (ab 0 + 520#64) 16 ∗ ptsToUninit (ab 0 + 536#64) 8) ⊢
      ptsToUninit (ab 0 + 520#64) 24 := by
    have hEq := ptsToUninit_add (addr := ab 0 + 520#64) (m := 16) (n := 8) (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hEq
    exact Entails.of_eq hEq.symm
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 520#64) 16 ∗ ptsToUninit (ab 0 + 536#64) 8) ∗
      (ptsToUninit (ab 0 + 1232#64) 344 ∗
        CliRunResultOwn pl m.Block sretPtr (some (st', out)) ∗
        ptsToUninit storesPtr 320 ∗ F)) ?_
  exact Entails.trans (sepConj_mono_left _ hMerge520) hRet

/-- `B123..B126 -> B308`: drops `me.name` (`ab 0 + 800/808`), then assembles `Ok((st', out))`. -/
theorem run_b123_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl) (sretPtr storesPtr mePtr : BitVec 64) (meCap pa sa : Nat)
    (st' : StoresState) (out : List (BitVec 8)) (F : SepProp)
    (hpl_hrm : CliHrmPlacement pl) (hpl_d : CliStoresDropPlacement pl)
    (hctx_mc : ctx ⊢ AtomSep.ObjLink.CodeAtomLoaded VerifiedLibraries.MuslRust.memcpyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAb : (ab 0).toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hStack : m.freeStackNeed ≤ maxCallee) (h63 : meCap < 2 ^ 63)
    (hRet : (ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 1232#64) 344 ∗
        ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 meCap) ∗
        ptsToU64 (ab 0 + 808#64) .full mePtr ∗
        CliRunResultOwn pl m.Block sretPtr (some (st', out)) ∗
        ptsToUninit storesPtr 320 ∗ m.Heap pa sa ∗ F) ⊢ retPost []) :
    (ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 meCap) ∗
      ptsToU64 (ab 0 + 808#64) .full mePtr ∗ RawHeapBuf m.Block meCap mePtr ∗
      StoresOwn pl m.Block storesPtr .full st' ∗
      RustVecU8Own m.Block (ab 0 + 520#64) .full out ∗
      ptsToUninit (ab 0 + 1232#64) 344 ∗ ptsToUninit sretPtr 344 ∗
      m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 123
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr] := by
  dsimp only [runWpBlock]; prog_enter
  v5_ipm_do (repeat (first | prog_pure | prog_load))
  dsimp only [wpOps]; prog_term
  by_cases hZ : BitVec.ofNat 64 meCap = 0#64
  · rw [hZ] at hRet; simp only [hZ, beq_self_eq_true, ↓reduceIte]
    rw [rawHeapBuf_eq_emp_of_zero m.Block meCap mePtr hZ h63]
    exact Entails.trans (by sep_perm)
      (run_b126_ok m sretPtr storesPtr st' out
        (ptsToU64 (ab 0 + 800#64) .full 0#64 ∗
          ptsToU64 (ab 0 + 808#64) .full mePtr ∗ m.Heap pa sa ∗ F)
        hpl_hrm hctx_mc hAb hsret hstores (Entails.trans (by sep_perm) hRet))
  · have hBeq : (BitVec.ofNat 64 meCap == 0#64) = false := beq_false_of_ne hZ
    simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
    prog_enter
    v5_ipm_do (repeat (first | prog_pure | prog_load))
    dsimp only [wpOps]; prog_term
    prog_enter; v5_ipm_do (repeat prog_pure)
    refine Entails.trans (by sep_perm :
      _ ⊢ RawHeapBuf m.Block meCap mePtr ∗
        (ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 meCap) ∗
          ptsToU64 (ab 0 + 808#64) .full mePtr ∗
          StoresOwn pl m.Block storesPtr .full st' ∗
          RustVecU8Own m.Block (ab 0 + 520#64) .full out ∗
          ptsToUninit (ab 0 + 1232#64) 344 ∗ ptsToUninit sretPtr 344 ∗
          m.Heap pa sa ∗ F)) ?_
    refine Entails.trans (sepConj_mono_left _ (bupd_rawHeapBuf_to_uninit m.Block meCap mePtr hZ h63)) ?_
    refine pure_l fun ⟨_, hNe⟩ => ?_
    refine Entails.trans (by sep_perm)
      (run_call_dealloc m mePtr meCap pa sa
        (ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 meCap) ∗
          ptsToU64 (ab 0 + 808#64) .full mePtr ∗
          StoresOwn pl m.Block storesPtr .full st' ∗
          RustVecU8Own m.Block (ab 0 + 520#64) .full out ∗
          ptsToUninit (ab 0 + 1232#64) 344 ∗ ptsToUninit sretPtr 344 ∗ F)
        hpl_d hrt hm hStack hNe rfl ?_)
    dsimp only [runWpOps, wpOps]; prog_term
    exact Entails.trans (by sep_perm)
      (run_b126_ok m sretPtr storesPtr st' out
        (ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 meCap) ∗
          ptsToU64 (ab 0 + 808#64) .full mePtr ∗ m.Heap pa sa ∗ F)
        hpl_hrm hctx_mc hAb hsret hstores (Entails.trans (by sep_perm) hRet))

/-- `B121..B126 -> B308`: drops `l` (`RawHeapBuf`), then `me.name` (`B123`), then `Ok((st', out))`. -/
theorem run_b121_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl) (sretPtr storesPtr lPtr mePtr : BitVec 64)
    (lCap meCap pa sa : Nat) (st' : StoresState) (out : List (BitVec 8)) (F : SepProp)
    (hpl_hrm : CliHrmPlacement pl) (hpl_d : CliStoresDropPlacement pl)
    (hctx_mc : ctx ⊢ AtomSep.ObjLink.CodeAtomLoaded VerifiedLibraries.MuslRust.memcpyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAb : (ab 0).toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hStack : m.freeStackNeed ≤ maxCallee) (hl63 : lCap < 2 ^ 63) (hme63 : meCap < 2 ^ 63)
    (hRet : (ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 1232#64) 344 ∗
        ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 meCap) ∗
        ptsToU64 (ab 0 + 808#64) .full mePtr ∗
        CliRunResultOwn pl m.Block sretPtr (some (st', out)) ∗
        ptsToUninit storesPtr 320 ∗ m.Heap pa sa ∗ F) ⊢ retPost []) :
    (RawHeapBuf m.Block lCap lPtr ∗
      ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 meCap) ∗
      ptsToU64 (ab 0 + 808#64) .full mePtr ∗ RawHeapBuf m.Block meCap mePtr ∗
      StoresOwn pl m.Block storesPtr .full st' ∗
      RustVecU8Own m.Block (ab 0 + 520#64) .full out ∗
      ptsToUninit (ab 0 + 1232#64) 344 ∗ ptsToUninit sretPtr 344 ∗
      m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 121
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr,
         Val.int .w64 (BitVec.ofNat 64 lCap), Val.int .w64 lPtr] := by
  dsimp only [runWpBlock]; prog_enter; v5_ipm_do (repeat prog_pure)
  dsimp only [wpOps]; prog_term
  by_cases hZ : BitVec.ofNat 64 lCap = 0#64
  · simp only [hZ, beq_self_eq_true, ↓reduceIte]
    rw [rawHeapBuf_eq_emp_of_zero m.Block lCap lPtr hZ hl63]
    exact Entails.trans (by sep_perm)
      (run_b123_ok m sretPtr storesPtr mePtr meCap pa sa st' out F
        hpl_hrm hpl_d hctx_mc hrt hm hAb hsret hstores hStack hme63 hRet)
  · have hBeq : (BitVec.ofNat 64 lCap == 0#64) = false := beq_false_of_ne hZ
    simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
    prog_enter; v5_ipm_do (repeat prog_pure)
    refine Entails.trans (sepConj_mono_left _ (bupd_rawHeapBuf_to_uninit m.Block lCap lPtr hZ hl63)) ?_
    refine pure_l fun ⟨_, hNe⟩ => ?_
    refine Entails.trans (by sep_perm)
      (run_call_dealloc m lPtr lCap pa sa
        (ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 meCap) ∗
          ptsToU64 (ab 0 + 808#64) .full mePtr ∗ RawHeapBuf m.Block meCap mePtr ∗
          StoresOwn pl m.Block storesPtr .full st' ∗
          RustVecU8Own m.Block (ab 0 + 520#64) .full out ∗
          ptsToUninit (ab 0 + 1232#64) 344 ∗ ptsToUninit sretPtr 344 ∗ F)
        hpl_d hrt hm hStack hNe rfl ?_)
    dsimp only [runWpOps, wpOps]; prog_term
    exact Entails.trans (by sep_perm)
      (run_b123_ok m sretPtr storesPtr mePtr meCap pa sa st' out F
        hpl_hrm hpl_d hctx_mc hrt hm hAb hsret hstores hStack hme63 hRet)

end LibsignalBinary.Proofs.Cli.MainRunEpilogue
