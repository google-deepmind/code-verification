/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Lowering.Cert
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeEnqueuePure
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeErasePure
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeNestedErasePure
public import VerifiedLibraries.MallocngX86.Proofs.Spec
public import VerifiedLibraries.MallocngX86.Proofs.HeapInv
public import VerifiedLibraries.MallocngX86.Proofs.FreeImplDefs
public import VerifiedLibraries.MallocngX86.Proofs.NontrivialFreeBase
public import VerifiedLibraries.MallocngX86.Generated.X86.NontrivialFreeCert

import ProofLib.X86.Sep.Tactics
import ProofLib.Core.V4.Tactics.ErasedStep
import VerifiedLibraries.MallocngX86.Proofs.GetMeta
import VerifiedLibraries.MallocngX86.Proofs.V5Helpers
import VerifiedLibraries.MallocngX86.Proofs.NontrivialFreeHelpers
import VerifiedLibraries.MallocngX86.Proofs.NontrivialFreeRing

/-!
# Shared Step Helpers & Open-Step Pure Builders for x86-64 `nontrivial_free` (`NontrivialFreeCertEnv`)

Provides bare `x86V4Arch` atomic/load step helpers, `nf_b11_wp`, `nf_b89_free_meta_wp`,
`NfUsageOk`, `NfMmapSt0Rel`, `NfNestedSt0Rel`, and `nf_callPost_*` builders enabling parallel
compilation of `NontrivialFreeActivateWp` and `NontrivialFreeNestedWp`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MallocngX86.NontrivialFree

open _root_.X86 (X86_USER_VA_LIMIT)
open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep (Dfrac VaGranularity)
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.Mallocng
open VerifiedLibraries.MallocngX86
open VerifiedLibraries.MallocngX86.Generated.X86.NontrivialFreeCert
open scoped X86.SepNotation

/-! ## 1. Bare `x86V4Arch` Step Helpers & Certificate Facts -/

public theorem nf_rmw_or32 {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {addrVar valVar : VarId} {ord : AtomOrd} {rest : List Op}
    {env : List Val} {k : List Val → X86.SepProp}
    {a : BitVec 64} {oldV maskV : BitVec 32} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = a)
    (hVal : envGet env valVar = .int .w32 maskV)
    (hCont : (X86.ptsTo a .full (AsmCore.leBytes32 (oldV ||| maskV)) ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit rest (.int .w32 oldV :: env) k) :
    (X86.ptsTo a .full (AsmCore.leBytes32 oldV) ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit
        (.rmwAtm .or .w32 ord addrVar valVar :: rest) env k := by
  simp only [wpOps]
  refine X86.Entails.trans ?_ (X86.Entails.of_eq
    (wpOp_rmwAtm_erased_eq (A := x86V4Arch)
      envCtx cfg ab onExit .or .w32 ord addrVar valVar env _).symm)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ (AsmCore.leBytes32 oldV))
  dsimp only [x86V4Arch]
  rw [hAddr, hVal, ProofLib.V4.Tactics.val_decodeLE_w32]
  have hEval : evalRmwVal .or .w32 (.int .w32 oldV) (.int .w32 maskV) = .int .w32 (oldV ||| maskV) := rfl
  rw [hEval, ProofLib.V4.Tactics.val_encodeLE_w32]
  refine X86.pure_sepConj_intro_left (by simp [AsmCore.leBytes32, MemW.bytes]) ?_
  refine X86.sepConj_mono_right _ (X86.sepImp_intro ?_)
  exact X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_comm _ _)) hCont

public theorem nf_rmw_sub64 {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {addrVar valVar : VarId} {ord : AtomOrd} {rest : List Op}
    {env : List Val} {k : List Val → X86.SepProp}
    {a oldV deltaV : BitVec 64} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = a)
    (hVal : envGet env valVar = .int .w64 deltaV)
    (hCont : (X86.ptsTo a .full (AsmCore.leBytes64 (oldV - deltaV)) ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit rest (.int .w64 oldV :: env) k) :
    (X86.ptsTo a .full (AsmCore.leBytes64 oldV) ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit
        (.rmwAtm .sub .w64 ord addrVar valVar :: rest) env k := by
  simp only [wpOps]
  refine X86.Entails.trans ?_ (X86.Entails.of_eq
    (wpOp_rmwAtm_erased_eq (A := x86V4Arch)
      envCtx cfg ab onExit .sub .w64 ord addrVar valVar env _).symm)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ (AsmCore.leBytes64 oldV))
  dsimp only [x86V4Arch]
  rw [hAddr, hVal, ProofLib.V4.Tactics.val_decodeLE_w64]
  have hEval : evalRmwVal .sub .w64 (.int .w64 oldV) (.int .w64 deltaV) = .int .w64 (oldV - deltaV) := rfl
  rw [hEval, ProofLib.V4.Tactics.val_encodeLE_w64]
  refine X86.pure_sepConj_intro_left (by simp [AsmCore.leBytes64, MemW.bytes]) ?_
  refine X86.sepConj_mono_right _ (X86.sepImp_intro ?_)
  exact X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_comm _ _)) hCont

public theorem nf_cas32_eq {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {addrVar expVar desVar : VarId} {os of_ : AtomOrd} {rest : List Op}
    {env : List Val} {k : List Val → X86.SepProp}
    {a : BitVec 64} {oldV desV : BitVec 32} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = a)
    (hExp : envGet env expVar = .int .w32 oldV)
    (hDes : envGet env desVar = .int .w32 desV)
    (hCont : (X86.ptsTo a .full (AsmCore.leBytes32 desV) ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit rest (.int .w32 oldV :: env) k) :
    (X86.ptsTo a .full (AsmCore.leBytes32 oldV) ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit
        (.casAtm .w32 os of_ addrVar expVar desVar :: rest) env k := by
  simp only [wpOps]
  refine X86.Entails.trans ?_ (X86.Entails.of_eq
    (wpOp_casAtm_erased_eq (A := x86V4Arch)
      envCtx cfg ab onExit .w32 os of_ addrVar expVar desVar env _).symm)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ (AsmCore.leBytes32 oldV))
  dsimp only [x86V4Arch]
  rw [hAddr, hExp, hDes, ProofLib.V4.Tactics.val_decodeLE_w32]
  simp only [decide_true, ↓reduceIte, ProofLib.V4.Tactics.val_encodeLE_w32]
  refine X86.pure_sepConj_intro_left (by simp [AsmCore.leBytes32, MemW.bytes]) ?_
  refine X86.sepConj_mono_right _ (X86.sepImp_intro ?_)
  exact X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_comm _ _)) hCont

public theorem nf_store128_zero {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → X86.SepProp} {a : BitVec 64} {oldBs : List (BitVec 8)} {F : X86.SepProp}
    (hLen : oldBs.length = 16)
    (hAddr : (envGet env addrVar).as64 = a)
    (hVal : envGet env valVar = .v128 0#128)
    (hCont : (X86.ptsTo a .full (AsmCore.leBytes128 0#128) ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit rest env k) :
    (X86.ptsTo a .full oldBs ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit
        (.store .w128 addrVar valVar :: rest) env k := by
  refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w128)
    hAddr (by simpa [MemW.bytes] using hLen) ?_
  rw [hVal, ProofLib.V4.Tactics.val_encodeLE_w128]; exact hCont

public theorem nf_load_u64_lo8 {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → X86.SepProp}
    {base : BitVec 64} {dq : Dfrac} {v : BitVec 64} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = base)
    (hCont : (X86.ptsTo base dq (AsmCore.leBytes64 v) ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit rest (.int .w8 (v.truncate 8) :: env) k) :
    (X86.ptsTo base dq (AsmCore.leBytes64 v) ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit (.load .w8 addrVar :: rest) env k := by
  have hSp : X86.ptsTo base dq (AsmCore.leBytes64 v) =
      (X86.ptsTo base dq [v.truncate 8] ∗ X86.ptsTo (base + 1#64) dq ((AsmCore.leBytes64 v).drop 1)) := by
    have hEq : AsmCore.leBytes64 v = [v.truncate 8] ++ (AsmCore.leBytes64 v).drop 1 := by
      simp only [AsmCore.leBytes64, BitVec.truncate, List.drop_succ_cons, List.drop_zero, List.singleton_append,
        List.cons.injEq, and_true]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb']
    conv => lhs; rw [hEq]
    rw [X86.ptsTo_append (by simp [AsmCore.leBytes64])]; rfl
  rw [hSp, X86.sepConj_assoc]
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
    (a := base) (dq := dq) (bs := [v.truncate 8]) hAddr (by simp [MemW.bytes]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
  change (X86.ptsTo base dq [v.truncate 8] ∗
    X86.ptsTo (base + 1#64) dq ((AsmCore.leBytes64 v).drop 1) ∗ F) ⊢ _
  rw [← X86.sepConj_assoc, ← hSp]
  exact hCont

public theorem nf_load_u64_lo16 {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → X86.SepProp}
    {base : BitVec 64} {dq : Dfrac} {v : BitVec 64} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = base)
    (hCont : (X86.ptsTo base dq (AsmCore.leBytes64 v) ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit rest (.int .w16 (v.truncate 16) :: env) k) :
    (X86.ptsTo base dq (AsmCore.leBytes64 v) ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit (.load .w16 addrVar :: rest) env k := by
  have hSp : X86.ptsTo base dq (AsmCore.leBytes64 v) =
      (X86.ptsTo base dq (AsmCore.leBytes16 (v.truncate 16)) ∗
       X86.ptsTo (base + 2#64) dq ((AsmCore.leBytes64 v).drop 2)) := by
    have hEq : AsmCore.leBytes64 v = AsmCore.leBytes16 (v.truncate 16) ++ (AsmCore.leBytes64 v).drop 2 := by
      simp only [AsmCore.leBytes64, AsmCore.leBytes16, BitVec.truncate, List.drop_succ_cons, List.drop_zero,
        List.cons_append, List.nil_append, List.cons.injEq, and_true]
      constructor
      · apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb']
      · apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; omega
    conv => lhs; rw [hEq]
    rw [X86.ptsTo_append (by simp [AsmCore.leBytes64, AsmCore.leBytes16])]
    have hl : (AsmCore.leBytes16 (v.truncate 16)).length = 2 := by simp [AsmCore.leBytes16]
    rw [hl]
  rw [hSp, X86.sepConj_assoc]
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w16)
    (a := base) (dq := dq) (bs := AsmCore.leBytes16 (v.truncate 16)) hAddr
    (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w16]
  change (X86.ptsTo base dq (AsmCore.leBytes16 (v.truncate 16)) ∗
    X86.ptsTo (base + 2#64) dq ((AsmCore.leBytes64 v).drop 2) ∗ F) ⊢ _
  rw [← X86.sepConj_assoc, ← hSp]
  exact hCont

/-! ## 2. Leaf Block Lemmas (`B11 -> B12`, `B89 -> B75 | B90 -> B12`, `B37..B42 -> B82`, `B84..B88 -> B89`) -/

/-- `B11 -> B12`: atomically ORs `selfMask` into `g->freed_mask` (`gMeta + 28`) and returns
    `[0#64, 0#64]` (no `munmap` needed). -/
public theorem nf_b11_wp {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {gMeta : BitVec 64} {oldFreed selfMask : BitVec 32} {F : X86.SepProp}
    (hRet : (X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 (oldFreed ||| selfMask)) ∗ F) ⊢
      post [.int .w64 0#64, .int .w64 0#64]) :
    (X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 oldFreed) ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab post post onExit 11
        [.int .w64 gMeta, .int .w64 (BitVec.zeroExtend 64 selfMask)] := by
  wp_erased_enter
  repeat wp_erased_pure
  refine nf_rmw_or32 (a := gMeta + 28#64) (oldV := oldFreed) (maskV := selfMask)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [envGet, List.getD, Option.getD_some]) ?_
  wp_erased_steps
  wp_erased_term
  wp_erased_steps
  wp_erased_term
  exact hRet

/-- `B89 -> {B75 | B90} -> B12`: zeros `g`'s 40-byte `MetaSlot`, pushes `g.metaAddr` onto
    `ctx.free_meta_head` / `FreeMetaRingSep`, and returns `[miBase, miLen]`. -/
public theorem nf_b89_free_meta_wp {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {g : Pure.GroupDesc} {st : Pure.MallocngState} {miBase miLen : BitVec 64} {F : X86.SepProp}
    (hSym6 : envCtx.symAddr 6 = pl.atomAddr malloc_contextAtomId + 16#64)
    (hNzRing : ∀ m ∈ st.freeMetaRing, m ≠ 0#64)
    (hRet : (AllocCtx (pl.atomAddr malloc_contextAtomId) (Pure.pushFreeMetaState st g.metaAddr) ∗
             FreeMetaRingSep (Pure.pushFreeMetaState st g.metaAddr).freeMetaRing ∗ F) ⊢
      post [.int .w64 miBase, .int .w64 miLen]) :
    (MetaSlot g ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
     FreeMetaRingSep st.freeMetaRing ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab
        (fun vs => |==> post vs) (fun vs => |==> post vs) onExit 89
        [.int .w64 miBase, .int .w64 miLen, .int .w64 g.metaAddr] := by
  obtain ⟨Fctx, hCtxOpen, hCtxClose⟩ := allocCtx_focus_freeMetaHead (pl.atomAddr malloc_contextAtomId) st
  rw [hCtxOpen]
  refine X86.Entails.trans (X86.sepConj_mono_left _ (metaSlot_split_for_zero g)) ?_
  wp_erased_enter
  repeat wp_erased_pure
  -- Store 0#64 at `g.metaAddr + 32`
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 32#64) .full
           (AsmCore.leBytes64 (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages)) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
    (a := g.metaAddr + 32#64)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  repeat wp_erased_pure
  -- Store 0#128 at `g.metaAddr + 0`
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo g.metaAddr .full (AsmCore.leBytes64 g.prevMeta ++ AsmCore.leBytes64 g.nextMeta) ∗ _)) ?_
  refine nf_store128_zero (a := g.metaAddr)
    (by simp [AsmCore.leBytes64])
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [envGet, List.getD, Option.getD_some]) ?_
  repeat wp_erased_pure
  -- Store 0#128 at `g.metaAddr + 16`
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 16#64) .full
           (AsmCore.leBytes64 g.groupAddr ++ AsmCore.leBytes32 g.availMask ++ AsmCore.leBytes32 g.freedMask) ∗ _)) ?_
  refine nf_store128_zero (a := g.metaAddr + 16#64)
    (by simp [AsmCore.leBytes64, AsmCore.leBytes32])
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [envGet, List.getD, Option.getD_some]) ?_
  repeat wp_erased_pure
  -- Load `head := [ctx + 16]`
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 16#64) .full (AsmCore.leBytes64 (freeMetaHead st)) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := pl.atomAddr malloc_contextAtomId + 16#64) (dq := .full)
    (bs := AsmCore.leBytes64 (freeMetaHead st))
    (by simp [envGet, List.getD, Option.getD_some, Val.as64, x86V4Arch, x86V4ArchWith, hSym6])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  wp_erased_steps
  wp_erased_term
  -- Convert zeroed MetaSlot into `ptsTo m 0 ∗ ptsTo (m+8) 0 ∗ ptsToUninit (m+16) 24` via `bupd`
  have hZeroSplit0 : X86.ptsTo g.metaAddr .full (AsmCore.leBytes128 0#128) =
      (X86.ptsTo g.metaAddr .full (AsmCore.leBytes64 0#64) ∗
       X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 0#64)) := by
    rw [leBytes128_zero_eq, X86.ptsTo_append (by simp [AsmCore.leBytes64])]; rfl
  have hTailUninit : (X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes128 0#128) ∗
      X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 0#64)) ⊢
      |==> X86.ptsToUninit (g.metaAddr + 16#64) 24 := by
    refine X86.Entails.trans (X86.sepConj_mono (X86.ptsTo_to_uninit _ _) (X86.ptsTo_to_uninit _ _)) ?_
    refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.Entails.trans (X86.bupd_mono (X86.bupd_frame_l _ _)) (X86.Entails.trans (X86.Entails.of_eq (X86.bupd_trans _)) (X86.bupd_mono ?_)))
    have hL1 : (AsmCore.leBytes128 0#128).length = 16 := by simp [AsmCore.leBytes128]
    have hL2 : (AsmCore.leBytes64 0#64).length = 8 := by simp [AsmCore.leBytes64]
    rw [hL1, hL2]
    have hJoin := (X86.ptsToUninit_add (addr := g.metaAddr + 16#64) (n := 16) (m := 8) (by decide)).symm
    have hA : (g.metaAddr + 16#64) + BitVec.ofNat 64 16 = g.metaAddr + 32#64 := by bv_omega
    rw [hA] at hJoin; exact X86.Entails.of_eq hJoin
  rw [hZeroSplit0]
  cases hRing : st.freeMetaRing with
  | nil =>
    have hFm0 : freeMetaHead st = 0#64 := by simp [freeMetaHead, hRing]
    simp only [hFm0, beq_self_eq_true, ↓reduceIte]
    -- B75: empty freeMetaRing -> `[m+8] := m`, `[m+0] := m`, `[ctx+16] := m` -> B12
    wp_erased_enter
    repeat wp_erased_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 0#64) ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
      (a := g.metaAddr + 8#64)
      (by simp [envGet, List.getD, Option.getD_some, Val.as64])
      (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
    repeat wp_erased_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo g.metaAddr .full (AsmCore.leBytes64 0#64) ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
      (a := g.metaAddr)
      (by simp [envGet, List.getD, Option.getD_some, Val.as64])
      (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
    repeat wp_erased_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 16#64) .full (AsmCore.leBytes64 0#64) ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
      (a := pl.atomAddr malloc_contextAtomId + 16#64)
      (by simp [envGet, List.getD, Option.getD_some, Val.as64, x86V4Arch, x86V4ArchWith, hSym6])
      (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
    wp_erased_steps
    wp_erased_term
    wp_erased_steps
    wp_erased_term
    have hPush : Pure.pushFreeMetaState st g.metaAddr = { st with freeMetaRing := [g.metaAddr] } := by
      simp [Pure.pushFreeMetaState, hRing]
    have hCtx' := hCtxClose [g.metaAddr]
    simp only [List.headD] at hCtx' ⊢
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes128 0#128) ∗
            X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 0#64)) ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hTailUninit) ?_
    refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
    refine X86.Entails.trans ?_ hRet
    rw [hPush, ← hCtx']
    have hEmp : FreeMetaRingSep ([] : List (BitVec 64)) = X86.emp := rfl
    rw [hEmp]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsTo (pl.atomAddr malloc_contextAtomId + 16#64) .full (AsmCore.leBytes64 g.metaAddr) ∗ Fctx) ∗
           (X86.ptsTo g.metaAddr .full (AsmCore.leBytes64 g.metaAddr) ∗
            X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 g.metaAddr) ∗
            X86.ptsToUninit (g.metaAddr + 16#64) 24) ∗ F)) ?_
    exact X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (freeMetaRingSep_singleton g.metaAddr))
  | cons hd tl =>
    have hHdNz : hd ≠ 0#64 := hNzRing hd (by simp [hRing])
    have hFmEq : freeMetaHead st = hd := by simp [freeMetaHead, hRing]
    have hFmNe : (hd == 0#64) = false := beq_false_of_ne hHdNz
    rw [hFmEq]
    simp only [hFmNe, Bool.false_eq_true, ↓reduceIte]
    -- B90: non-empty `freeMetaRing = hd :: tl` -> link `g.metaAddr` between `tail` and `hd` -> B12
    have hEx := freeMetaRingSep_push_nonempty (xs := hd :: tl) (List.cons_ne_nil _ _) (m := g.metaAddr)
    simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hEx
    let tail := (hd :: tl)[(hd :: tl).length - 1]?.getD 0#64
    refine X86.Entails.trans (by sep_perm : _ ⊢ (FreeMetaRingSep (hd :: tl) ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hEx) ?_
    wp_erased_enter
    repeat wp_erased_pure
    -- `[m + 8] := hd`
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 0#64) ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
      (a := g.metaAddr + 8#64)
      (by simp [envGet, List.getD, Option.getD_some, Val.as64])
      (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
    simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, ProofLib.V4.Tactics.val_encodeLE_w64]
    repeat wp_erased_pure
    -- `tail := [hd + 0]`
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo hd .full (AsmCore.leBytes64 tail) ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
      (a := hd) (dq := .full) (bs := AsmCore.leBytes64 tail)
      (by simp [envGet, List.getD, Option.getD_some, Val.as64])
      (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
    repeat wp_erased_pure
    -- `[m + 0] := tail`
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo g.metaAddr .full (AsmCore.leBytes64 0#64) ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
      (a := g.metaAddr)
      (by simp [envGet, List.getD, Option.getD_some, Val.as64])
      (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
    simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, ProofLib.V4.Tactics.val_encodeLE_w64]
    repeat wp_erased_pure
    -- `[tail + 8] := m`
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (tail + 8#64) .full (AsmCore.leBytes64 hd) ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
      (a := tail + 8#64)
      (by simp [envGet, List.getD, Option.getD_some, Val.as64])
      (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
    simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, ProofLib.V4.Tactics.val_encodeLE_w64]
    repeat wp_erased_pure
    -- `hd' := [m + 8]` (`= hd`)
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 hd) ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
      (a := g.metaAddr + 8#64) (dq := .full) (bs := AsmCore.leBytes64 hd)
      (by simp [envGet, List.getD, Option.getD_some, Val.as64])
      (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
    repeat wp_erased_pure
    -- `[hd + 0] := m`
    change (X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 hd) ∗ _) ⊢ _
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo hd .full (AsmCore.leBytes64 tail) ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
      (a := hd)
      (by simp [envGet, List.getD, Option.getD_some, Val.as64])
      (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
    simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, ProofLib.V4.Tactics.val_encodeLE_w64]
    wp_erased_steps
    wp_erased_term
    wp_erased_steps
    wp_erased_term
    have hPush : Pure.pushFreeMetaState st g.metaAddr =
        { st with freeMetaRing := (hd :: tl) ++ [g.metaAddr] } := by
      simp [Pure.pushFreeMetaState, hRing]
    have hCtx' := hCtxClose ((hd :: tl) ++ [g.metaAddr])
    have hHead : ((hd :: tl) ++ [g.metaAddr]).headD 0#64 = hd := rfl
    rw [hHead] at hCtx'
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes128 0#128) ∗
            X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 0#64)) ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hTailUninit) ?_
    refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
    refine X86.Entails.trans ?_ hRet
    rw [hPush, ← hCtx']
    simp only [List.cons_append]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsTo (pl.atomAddr malloc_contextAtomId + 16#64) .full (AsmCore.leBytes64 hd) ∗ Fctx) ∗
           ((X86.ptsTo hd .full (AsmCore.leBytes64 g.metaAddr) ∗
             X86.ptsTo (tail + 8#64) .full (AsmCore.leBytes64 g.metaAddr) ∗
             X86.ptsTo g.metaAddr .full (AsmCore.leBytes64 tail) ∗
             X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 hd) ∗
             X86.ptsToUninit (g.metaAddr + 16#64) 24) ∗
            ((X86.ptsTo hd .full (AsmCore.leBytes64 g.metaAddr) ∗
              X86.ptsTo (tail + 8#64) .full (AsmCore.leBytes64 g.metaAddr) ∗
              X86.ptsTo g.metaAddr .full (AsmCore.leBytes64 tail) ∗
              X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 hd) ∗
              X86.ptsToUninit (g.metaAddr + 16#64) 24) -∗
             FreeMetaRingSep (hd :: (tl ++ [g.metaAddr])))) ∗ F)) ?_
    exact X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (by
      refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_comm _ _)) (X86.sepImp_mp _ _)))


/-! ## 3. Open-Step Pure Builders & Non-All-Free / Bounce Enqueue Path (`B1..B10, B76 -> B11`) -/

public abbrev NfUsageOk (st0 : Pure.MallocngState) (g : Pure.GroupDesc) (usage' : List (BitVec 64)) : Prop :=
  (g.sc < 48 ∧ g.sc < st0.usageByClass.length ∧
    usage' = st0.usageByClass.set g.sc
      (st0.usageByClass.getD g.sc 0#64 - BitVec.ofNat 64 (g.lastIdx + 1))) ∨
  (g.sc = Pure.MMAP_SC ∧ usage' = st0.usageByClass)

public structure NfMmapSt0Rel (st0 st1 : Pure.MallocngState) (g : Pure.GroupDesc) : Prop where
  pool_inv : ∀ k, Pure.PoolStructInvWithInFlight st0 k → Pure.PoolStructInvWithInFlight st1 (k + 1)
  allocTable_eq : st1.allocTable = st0.allocTable
  metaAreas_eq : st1.metaAreas = st0.metaAreas
  availMetaAreas_eq : st1.availMetaAreas = st0.availMetaAreas
  availMetaAreaBrk_eq : st1.availMetaAreaBrk = st0.availMetaAreaBrk
  brkStart_eq : st1.brkStart = st0.brkStart
  counts_eq : UserAllocCountsEq st1 st0
  next_avail : st1.nextGroupId = st0.nextGroupId ∧ st1.availMetaCount = st0.availMetaCount
  groups_ring_len :
    st1.groups.length + st1.freeMetaRing.length + 1 = st0.groups.length + st0.freeMetaRing.length
  sub_preserved : GroupsSubPreserved st1.groups st0.groups
  phys_sum :
    (st1.groups.map Pure.GroupDesc.physBytes).sum + g.mapPages * 4096 =
      (st0.groups.map Pure.GroupDesc.physBytes).sum
  g_erased : ∀ g' ∈ st1.groups, g'.groupId ≠ g.groupId
  g_mem0 : g ∈ st0.groups
  fresh : ∀ m : BitVec 64, m ∉ st0.freeMetaRing → m ∉ st0.groups.map Pure.GroupDesc.metaAddr →
    m ∉ st1.freeMetaRing ∧ m ∉ st1.groups.map Pure.GroupDesc.metaAddr ∧ m ≠ g.metaAddr

public structure NfNestedSt0Rel (st0 st1 : Pure.MallocngState) (g : Pure.GroupDesc) : Prop where
  pool_inv : ∀ k, Pure.PoolStructInvWithInFlight st0 k → Pure.PoolStructInvWithInFlight st1 (k + 1)
  allocTable_eq : st1.allocTable = st0.allocTable
  metaAreas_eq : st1.metaAreas = st0.metaAreas
  availMetaAreas_eq : st1.availMetaAreas = st0.availMetaAreas
  availMetaAreaBrk_eq : st1.availMetaAreaBrk = st0.availMetaAreaBrk
  brkStart_eq : st1.brkStart = st0.brkStart
  counts_eq : UserAllocCountsEq st1 st0
  next_avail : st1.nextGroupId = st0.nextGroupId ∧ st1.availMetaCount = st0.availMetaCount
  groups_ring_len :
    st1.groups.length + st1.freeMetaRing.length + 1 = st0.groups.length + st0.freeMetaRing.length
  sub_preserved : GroupsSubPreserved st1.groups st0.groups
  phys_sum : (st1.groups.map Pure.GroupDesc.physBytes).sum = (st0.groups.map Pure.GroupDesc.physBytes).sum
  g_sc_lt48 : g.sc < 48
  fresh : ∀ m : BitVec 64, m ∉ st0.freeMetaRing → m ∉ st0.groups.map Pure.GroupDesc.metaAddr →
    m ∉ st1.freeMetaRing ∧ m ∉ st1.groups.map Pure.GroupDesc.metaAddr ∧ m ≠ g.metaAddr

public theorem nf_callPost_markVacated_notAllFree {st : Pure.MallocngState} {gPos idx : Nat}
    (hvac : Pure.VacatedSlotState st gPos idx) (hVa : X86VaBounds st)
    (hsc48 : (st.groups[gPos]'hvac.1).sc < 48)
    (hstride : Pure.sizeClassStride (st.groups[gPos]'hvac.1).sc ≤ (st.groups[gPos]'hvac.1).stride)
    (hInRing : ∀ hsc : (st.groups[gPos]'hvac.1).sc < st.activeRings.length,
      (st.groups[gPos]'hvac.1).groupId ∈ st.activeRings[(st.groups[gPos]'hvac.1).sc]'hsc)
    (hnall : (1#32 <<< idx) +
      ((st.groups[gPos]'hvac.1).freedMask ||| (st.groups[gPos]'hvac.1).availMask) ≠
      Pure.fullSlotMask32 (st.groups[gPos]'hvac.1).lastIdx) :
    NontrivialFreeCallPost st (st.groups[gPos]'hvac.1) (Pure.markVacatedSlotFreedState st gPos idx) 0 := by
  let g := st.groups[gPos]'hvac.1
  let st' := Pure.markVacatedSlotFreedState st gPos idx
  let g' : Pure.GroupDesc := { g with freedMask := g.freedMask ||| (1#32 <<< idx) }
  have hMark := Pure.markVacatedSlotFreed_inv hvac ⟨hsc48, hstride, hInRing⟩
  obtain ⟨hInv', hTbl', hMa', hFmr', _, hPhys'⟩ := hMark
  have hSt'Eq : Pure.markVacatedSlotFreedState st gPos idx = { st with groups := st.groups.set gPos g' } := by
    unfold Pure.markVacatedSlotFreedState; rw [List.getElem?_eq_getElem hvac.1]
  have ⟨hNotAll, hLastNe0⟩ := vacated_not_allFree_facts hvac hnall
  have hPool : ∀ k, Pure.PoolStructInvWithInFlight st k → Pure.PoolStructInvWithInFlight st' k := fun k hp => by
    have h := Pure.PoolStructInvWithInFlight_freeSlotInGroup_notAllFree (idx := idx) hp hvac.1 hNotAll
    simpa [st', markVacatedSlotFreedState_eq_freeSlotInGroupState] using h.1
  have hCounts : UserAllocCountsEq st' st := by
    have hsum : ∀ p : Pure.GroupDesc → Bool, p g' = p g →
        ((st'.groups.filter p).map Pure.GroupDesc.userAllocCount).sum =
        ((st.groups.filter p).map Pure.GroupDesc.userAllocCount).sum := by
      intro p hp
      dsimp only [st']; rw [hSt'Eq]; dsimp only
      have hgo : ∀ (gs : List Pure.GroupDesc) (i : Nat) (hi : i < gs.length) (x : Pure.GroupDesc),
          p x = p (gs[i]'hi) → x.userAllocCount = (gs[i]'hi).userAllocCount →
          (((gs.set i x).filter p).map Pure.GroupDesc.userAllocCount).sum =
          ((gs.filter p).map Pure.GroupDesc.userAllocCount).sum := by
        intro gs i hi x hpx hfx
        induction gs generalizing i with
        | nil => nomatch hi
        | cons a tl ih =>
          cases i with
          | zero =>
            simp only [List.set_cons_zero, List.filter_cons, List.getElem_cons_zero] at hpx hfx ⊢
            rw [hpx]; cases p a <;> simp [hfx]
          | succ m =>
            simp only [List.set_cons_succ, List.filter_cons, List.getElem_cons_succ] at hpx hfx ⊢
            cases p a <;> simp [ih m (Nat.lt_of_succ_lt_succ hi) hpx hfx]
      exact hgo st.groups gPos hvac.1 g' hp rfl
    exact ⟨hsum _ rfl, hsum _ rfl, fun gidLo => hsum _ rfl⟩
  refine
    { inv := hInv'
      vaBounds := x86VaBounds_markVacatedSlotFreed hVa
      pool_inv := hPool
      allocTable_eq := hTbl'
      metaAreas_eq := hMa'
      availMetaAreas_eq := by rw [hSt'Eq]
      availMetaAreaBrk_eq := by rw [hSt'Eq]
      brkStart_eq := by rw [hSt'Eq]
      counts_eq := hCounts
      next_avail := ⟨by rw [hSt'Eq], by rw [hSt'Eq]⟩
      groups_ring_len := by rw [hSt'Eq]; simp
      sub_preserved := GroupsSubPreserved_markVacatedSlotFreed st gPos idx
      phys_sum := by simpa using hPhys'
      mmap_unmap := fun h63 => by unfold Pure.MMAP_SC at h63; omega
      singleton_short_unmap := fun ⟨_, h0, _, _⟩ => absurd h0 hLastNe0
      large_last_unmap := fun hp ⟨h39, _, _, hua0⟩ => by
        have hp' := Pure.PoolStructInvWithInFlight_zero_iff.mp
          (hPool 0 (Pure.PoolStructInvWithInFlight_zero_iff.mpr hp))
        have hg'Mem : g' ∈ st'.groups := by
          dsimp only [st']; rw [hSt'Eq]; exact List.mem_of_getElem (i := gPos) (h := by simp [hvac.1]) (by simp)
        exact False.elim (large_last_unmap_absurd hInv' hp' hg'Mem h39 hua0 hNotAll)
      unmapped_erased := fun h => by omega }

public theorem nf_callPost_enqueue {st : Pure.MallocngState} {gPos idx : Nat}
    (hvac : Pure.VacatedSlotState st gPos idx) (hVa : X86VaBounds st)
    (hsc48 : (st.groups[gPos]'hvac.1).sc < 48)
    (hstride : Pure.sizeClassStride (st.groups[gPos]'hvac.1).sc ≤ (st.groups[gPos]'hvac.1).stride)
    (hav0 : (st.groups[gPos]'hvac.1).availMask = 0#32)
    (hfm0 : (st.groups[gPos]'hvac.1).freedMask = 0#32)
    (hnot_in : ∀ hsc : (st.groups[gPos]'hvac.1).sc < st.activeRings.length,
      (st.groups[gPos]'hvac.1).groupId ∉ st.activeRings[(st.groups[gPos]'hvac.1).sc]'hsc)
    (hnall : (1#32 <<< idx) +
      ((st.groups[gPos]'hvac.1).freedMask ||| (st.groups[gPos]'hvac.1).availMask) ≠
      Pure.fullSlotMask32 (st.groups[gPos]'hvac.1).lastIdx) :
    NontrivialFreeCallPost st (st.groups[gPos]'hvac.1) (Pure.enqueueVacatedGroupState st gPos idx) 0 := by
  let g := st.groups[gPos]'hvac.1
  let st' := Pure.enqueueVacatedGroupState st gPos idx
  have vrf := extract_vacatedRingFacts hvac
  have hScLen : g.sc < st.activeRings.length := by
    have := vrf.hrings_len; have : g.sc < 48 := hsc48; omega
  have hEnq := Pure.enqueueVacatedGroup_inv hvac hsc48 hstride hav0 hfm0 hnot_in
  obtain ⟨hInv', hTbl', hMa', hFmr', _, hPhys'⟩ := hEnq
  have ⟨hNotAll, hLastNe0⟩ := vacated_not_allFree_facts hvac hnall
  have hNotAllEnq : (((1#32 <<< idx) ||| g.availMask) == Pure.fullSlotMask32 g.lastIdx) = false := by
    unfold Pure.GroupDesc.isAllFree at hNotAll
    dsimp only at hNotAll
    rwa [hfm0, BitVec.zero_or] at hNotAll
  have hPool : ∀ k, Pure.PoolStructInvWithInFlight st k → Pure.PoolStructInvWithInFlight st' k := fun k hp => by
    have h := Pure.PoolStructInvWithInFlight_enqueueFreedGroup (idx := idx) hp vrf.hgid_nd hvac.1 hScLen hNotAllEnq
    simpa [st', enqueueVacatedGroupState_eq_enqueueFreedGroupState] using h.1
  have hCounts : UserAllocCountsEq st' st := by
    have hmap_sum : ∀ (f : Pure.GroupDesc → Pure.GroupDesc) (p : Pure.GroupDesc → Bool),
        (∀ x, p (f x) = p x ∧ (f x).userAllocCount = x.userAllocCount) →
        (((st.groups.map f).filter p).map Pure.GroupDesc.userAllocCount).sum =
        ((st.groups.filter p).map Pure.GroupDesc.userAllocCount).sum := by
      intro f p hf
      induction st.groups with
      | nil => rfl
      | cons a tl ih =>
        simp only [List.map_cons, List.filter_cons, (hf a).1]
        cases p a <;> simp [(hf a).2, ih]
    unfold st' Pure.enqueueVacatedGroupState
    rw [List.getElem?_eq_getElem hvac.1]; dsimp only
    have hf : ∀ (gidNew idx : Nat) (ring' : List Nat) (ringAddrs' : List (BitVec 64)) (x : Pure.GroupDesc),
        (Pure.enqueueGroupMap gidNew idx ring' ringAddrs' x).groupId = x.groupId ∧
        (Pure.enqueueGroupMap gidNew idx ring' ringAddrs' x).sc = x.sc ∧
        (Pure.enqueueGroupMap gidNew idx ring' ringAddrs' x).userAllocCount = x.userAllocCount := by
      intro gidNew idx ring' ringAddrs' x; unfold Pure.enqueueGroupMap
      split
      · exact ⟨rfl, rfl, rfl⟩
      · split <;> exact ⟨rfl, rfl, rfl⟩
    refine ⟨hmap_sum _ _ fun x => ⟨by simp [(hf _ _ _ _ x).2.1], (hf _ _ _ _ x).2.2⟩,
      hmap_sum _ _ fun x => ⟨by simp [(hf _ _ _ _ x).2.1], (hf _ _ _ _ x).2.2⟩,
      fun gidLo => hmap_sum _ _ fun x => ⟨by simp [(hf _ _ _ _ x).1, (hf _ _ _ _ x).2.1], (hf _ _ _ _ x).2.2⟩⟩
  have hSt'Fields : st'.availMetaAreas = st.availMetaAreas ∧
      st'.availMetaAreaBrk = st.availMetaAreaBrk ∧ st'.brkStart = st.brkStart ∧
      st'.nextGroupId = st.nextGroupId ∧ st'.availMetaCount = st.availMetaCount ∧
      st'.groups.length = st.groups.length := by
    unfold st' Pure.enqueueVacatedGroupState; rw [List.getElem?_eq_getElem hvac.1]
    exact ⟨rfl, rfl, rfl, rfl, rfl, List.length_map _⟩
  refine
    { inv := hInv'
      vaBounds := x86VaBounds_enqueueVacatedGroup hVa
      pool_inv := hPool
      allocTable_eq := hTbl'
      metaAreas_eq := hMa'
      availMetaAreas_eq := hSt'Fields.1
      availMetaAreaBrk_eq := hSt'Fields.2.1
      brkStart_eq := hSt'Fields.2.2.1
      counts_eq := hCounts
      next_avail := ⟨hSt'Fields.2.2.2.1, hSt'Fields.2.2.2.2.1⟩
      groups_ring_len := by rw [hSt'Fields.2.2.2.2.2, hFmr']
      sub_preserved := GroupsSubPreserved_enqueueVacatedGroup st gPos idx
      phys_sum := by simpa using hPhys'
      mmap_unmap := fun h63 => by unfold Pure.MMAP_SC at h63; omega
      singleton_short_unmap := fun ⟨_, h0, _, _⟩ => absurd h0 hLastNe0
      large_last_unmap := fun hp ⟨h39, _, _, hua0⟩ => by
        have hp' := Pure.PoolStructInvWithInFlight_zero_iff.mp
          (hPool 0 (Pure.PoolStructInvWithInFlight_zero_iff.mpr hp))
        have hg'Mem : ∃ g' ∈ st'.groups, g'.sc = g.sc ∧ g'.userAllocCount = g.userAllocCount ∧
            g'.isAllFree = false := by
          unfold st' Pure.enqueueVacatedGroupState; rw [List.getElem?_eq_getElem hvac.1]; dsimp only
          refine ⟨_, List.mem_map.mpr ⟨g, List.getElem_mem hvac.1, rfl⟩, ?_, ?_, ?_⟩
          · dsimp only [g]; unfold Pure.enqueueGroupMap; simp only [beq_self_eq_true, ↓reduceIte]
          · dsimp only [g]; unfold Pure.enqueueGroupMap; simp only [beq_self_eq_true, ↓reduceIte]; rfl
          · dsimp only [g]; unfold Pure.enqueueGroupMap Pure.GroupDesc.isAllFree
            simp only [beq_self_eq_true, ↓reduceIte]
            exact hNotAllEnq
        obtain ⟨g', hg'M, hsc', hua', hnot'⟩ := hg'Mem
        have h39' : 39 ≤ g.sc := h39
        have hua0' : g.userAllocCount = 0 := hua0
        exact False.elim (large_last_unmap_absurd hInv' hp' hg'M (by omega) (by omega) hnot')
      unmapped_erased := fun h => by omega }

public theorem nf_callPost_markVacated_singletonRetain {st : Pure.MallocngState} {gPos idx : Nat}
    (hvac : Pure.VacatedSlotState st gPos idx) (hVa : X86VaBounds st)
    (hMpPos : 0 < (st.groups[gPos]'hvac.1).mapPages)
    (hstride : Pure.sizeClassStride (st.groups[gPos]'hvac.1).sc ≤ (st.groups[gPos]'hvac.1).stride)
    (hsc7 : 7 ≤ (st.groups[gPos]'hvac.1).sc)
    (hsc39 : (st.groups[gPos]'hvac.1).sc < 39)
    (hRingSing : st.activeRings[(st.groups[gPos]'hvac.1).sc]? = some [(st.groups[gPos]'hvac.1).groupId])
    (hInRing : ∀ hsc : (st.groups[gPos]'hvac.1).sc < st.activeRings.length,
      (st.groups[gPos]'hvac.1).groupId ∈ st.activeRings[(st.groups[gPos]'hvac.1).sc]'hsc) :
    NontrivialFreeCallPost st (st.groups[gPos]'hvac.1) (Pure.markVacatedSlotFreedState st gPos idx) 0 := by
  let g := st.groups[gPos]'hvac.1
  let st' := Pure.markVacatedSlotFreedState st gPos idx
  let g' : Pure.GroupDesc := { g with freedMask := g.freedMask ||| (1#32 <<< idx) }
  have hsc48 : g.sc < 48 := by have : g.sc < 39 := hsc39; omega
  have hMark := Pure.markVacatedSlotFreed_inv hvac ⟨hsc48, hstride, hInRing⟩
  obtain ⟨hInv', hTbl', hMa', hFmr', _, hPhys'⟩ := hMark
  have hSt'Eq : Pure.markVacatedSlotFreedState st gPos idx = { st with groups := st.groups.set gPos g' } := by
    unfold Pure.markVacatedSlotFreedState; rw [List.getElem?_eq_getElem hvac.1]
  have hPool : ∀ k, Pure.PoolStructInvWithInFlight st k → Pure.PoolStructInvWithInFlight st' k := fun k hp => by
    have h := Pure.PoolStructInvWithInFlight_freeSlotInGroup_singletonRetain (idx := idx)
      hp hvac.1 hMpPos hstride hsc7 hsc39 hRingSing
    simpa [st', markVacatedSlotFreedState_eq_freeSlotInGroupState] using h.1
  have hCounts : UserAllocCountsEq st' st := by
    have hsum : ∀ p : Pure.GroupDesc → Bool, p g' = p g →
        ((st'.groups.filter p).map Pure.GroupDesc.userAllocCount).sum =
        ((st.groups.filter p).map Pure.GroupDesc.userAllocCount).sum := by
      intro p hp
      dsimp only [st']; rw [hSt'Eq]; dsimp only
      have hgo : ∀ (gs : List Pure.GroupDesc) (i : Nat) (hi : i < gs.length) (x : Pure.GroupDesc),
          p x = p (gs[i]'hi) → x.userAllocCount = (gs[i]'hi).userAllocCount →
          (((gs.set i x).filter p).map Pure.GroupDesc.userAllocCount).sum =
          ((gs.filter p).map Pure.GroupDesc.userAllocCount).sum := by
        intro gs i hi x hpx hfx
        induction gs generalizing i with
        | nil => nomatch hi
        | cons a tl ih =>
          cases i with
          | zero =>
            simp only [List.set_cons_zero, List.filter_cons, List.getElem_cons_zero] at hpx hfx ⊢
            rw [hpx]; cases p a <;> simp [hfx]
          | succ m =>
            simp only [List.set_cons_succ, List.filter_cons, List.getElem_cons_succ] at hpx hfx ⊢
            cases p a <;> simp [ih m (Nat.lt_of_succ_lt_succ hi) hpx hfx]
      exact hgo st.groups gPos hvac.1 g' hp rfl
    exact ⟨hsum _ rfl, hsum _ rfl, fun gidLo => hsum _ rfl⟩
  refine
    { inv := hInv'
      vaBounds := x86VaBounds_markVacatedSlotFreed hVa
      pool_inv := hPool
      allocTable_eq := hTbl'
      metaAreas_eq := hMa'
      availMetaAreas_eq := by rw [hSt'Eq]
      availMetaAreaBrk_eq := by rw [hSt'Eq]
      brkStart_eq := by rw [hSt'Eq]
      counts_eq := hCounts
      next_avail := ⟨by rw [hSt'Eq], by rw [hSt'Eq]⟩
      groups_ring_len := by rw [hSt'Eq]; simp
      sub_preserved := GroupsSubPreserved_markVacatedSlotFreed st gPos idx
      phys_sum := by simpa using hPhys'
      mmap_unmap := fun h63 => by unfold Pure.MMAP_SC at h63; omega
      singleton_short_unmap := fun ⟨_, _, _, hlt⟩ => by omega
      large_last_unmap := fun _ ⟨h39, _, _, _⟩ => by omega
      unmapped_erased := fun h => by omega }

public theorem nf_callPost_mmap {st0 st1 st2 : Pure.MallocngState} {gPos0 : Nat}
    {g : Pure.GroupDesc} {unmapSeq' : List (BitVec 8)} {seq' : BitVec 8}
    (hgPos0 : gPos0 < st0.groups.length) (hgEq : g = st0.groups[gPos0]'hgPos0)
    (hSt2 : st2 = { st1 with unmapSeq := unmapSeq', seq := seq' })
    (hInv3 : Pure.MallocngStateInv (Pure.pushFreeMetaState st2 g.metaAddr))
    (hVa3 : X86VaBounds (Pure.pushFreeMetaState st2 g.metaAddr))
    (hGMpPos : 0 < g.mapPages)
    (hSt0Rel : NfMmapSt0Rel st0 st1 g) :
    NontrivialFreeCallPost st0 (st0.groups[gPos0]'hgPos0) (Pure.pushFreeMetaState st2 g.metaAddr) g.mapPages := by
  let st3 := Pure.pushFreeMetaState st2 g.metaAddr
  have hPool : ∀ k, Pure.PoolStructInvWithInFlight st0 k → Pure.PoolStructInvWithInFlight st3 k := fun k hp0 => by
    have hp1 := hSt0Rel.pool_inv k hp0
    have hp2 : Pure.PoolStructInvWithInFlight st2 (k + 1) :=
      (Pure.PoolStructInvWithInFlight_of_aux_eq hp1 (by rw [hSt2]) (by rw [hSt2]) (by rw [hSt2])
        (by rw [hSt2]) (by rw [hSt2]) (by rw [hSt2])).1
    exact (Pure.PoolStructInvWithInFlight_returnFreeMeta g.metaAddr hp2).1
  have hGrps3 : st3.groups = st1.groups := by dsimp only [st3, Pure.pushFreeMetaState]; rw [hSt2]
  have hFmr3 : st3.freeMetaRing.length = st1.freeMetaRing.length + 1 := by
    dsimp only [st3, Pure.pushFreeMetaState]; rw [hSt2]; simp
  refine
    { inv := hInv3
      vaBounds := hVa3
      pool_inv := hPool
      allocTable_eq := by
        dsimp only [st3, Pure.pushFreeMetaState]; rw [hSt2]
        exact (show ({ st1 with unmapSeq := unmapSeq', seq := seq', freeMetaRing := st1.freeMetaRing ++ [g.metaAddr] } : Pure.MallocngState).allocTable = st1.allocTable by
          funext a; rfl).trans hSt0Rel.allocTable_eq
      metaAreas_eq := by dsimp only [st3, Pure.pushFreeMetaState]; rw [hSt2]; exact hSt0Rel.metaAreas_eq
      availMetaAreas_eq := by dsimp only [st3, Pure.pushFreeMetaState]; rw [hSt2]; exact hSt0Rel.availMetaAreas_eq
      availMetaAreaBrk_eq := by dsimp only [st3, Pure.pushFreeMetaState]; rw [hSt2]; exact hSt0Rel.availMetaAreaBrk_eq
      brkStart_eq := by dsimp only [st3, Pure.pushFreeMetaState]; rw [hSt2]; exact hSt0Rel.brkStart_eq
      counts_eq := UserAllocCountsEq.trans (UserAllocCountsEq_of_groups_eq hGrps3) hSt0Rel.counts_eq
      next_avail :=
        ⟨by dsimp only [st3, Pure.pushFreeMetaState]; rw [hSt2]; exact hSt0Rel.next_avail.1,
         by dsimp only [st3, Pure.pushFreeMetaState]; rw [hSt2]; exact hSt0Rel.next_avail.2⟩
      groups_ring_len := by
        have hlen := hSt0Rel.groups_ring_len
        rw [hGrps3, hFmr3]; omega
      sub_preserved := by rw [hGrps3]; exact hSt0Rel.sub_preserved
      phys_sum := by rw [hGrps3]; exact hSt0Rel.phys_sum
      mmap_unmap := fun _ => ⟨by rw [← hgEq], by rw [hGrps3, ← hgEq]; exact hSt0Rel.g_erased⟩
      singleton_short_unmap := fun _ => by rw [← hgEq]
      large_last_unmap := fun _ _ => by rw [← hgEq]
      unmapped_erased := fun _ => ⟨g, hSt0Rel.g_mem0, hGMpPos, rfl, by rw [hGrps3]; exact hSt0Rel.g_erased⟩ }

public theorem nf_callPost_nested {st0 st1 st2 : Pure.MallocngState} {gPos0 pPos' : Nat}
    {g : Pure.GroupDesc} {unmapPages : Nat}
    (hgPos0 : gPos0 < st0.groups.length) (hgEq : g = st0.groups[gPos0]'hgPos0)
    (hpPos' : pPos' < st1.groups.length)
    (hInv3 : Pure.MallocngStateInv (Pure.pushFreeMetaState st2 g.metaAddr))
    (hVa3 : X86VaBounds (Pure.pushFreeMetaState st2 g.metaAddr))
    (hGMap0 : g.mapPages = 0)
    (hSt0Rel : NfNestedSt0Rel st0 st1 g)
    (hCall2 : NontrivialFreeCallPost st1 (st1.groups[pPos']'hpPos') st2 unmapPages) :
    NontrivialFreeCallPost st0 (st0.groups[gPos0]'hgPos0) (Pure.pushFreeMetaState st2 g.metaAddr) unmapPages := by
  let st3 := Pure.pushFreeMetaState st2 g.metaAddr
  have hPool : ∀ k, Pure.PoolStructInvWithInFlight st0 k → Pure.PoolStructInvWithInFlight st3 k := fun k hp0 =>
    (Pure.PoolStructInvWithInFlight_returnFreeMeta g.metaAddr
      (hCall2.pool_inv (k + 1) (hSt0Rel.pool_inv k hp0))).1
  have hGrps3 : st3.groups = st2.groups := rfl
  have hFmr3 : st3.freeMetaRing.length = st2.freeMetaRing.length + 1 := by
    dsimp only [st3, Pure.pushFreeMetaState]; simp
  refine
    { inv := hInv3
      vaBounds := hVa3
      pool_inv := hPool
      allocTable_eq := by
        have h3 : st3.allocTable = st2.allocTable := by funext a; rfl
        exact h3.trans (hCall2.allocTable_eq.trans hSt0Rel.allocTable_eq)
      metaAreas_eq := hCall2.metaAreas_eq.trans hSt0Rel.metaAreas_eq
      availMetaAreas_eq := hCall2.availMetaAreas_eq.trans hSt0Rel.availMetaAreas_eq
      availMetaAreaBrk_eq := hCall2.availMetaAreaBrk_eq.trans hSt0Rel.availMetaAreaBrk_eq
      brkStart_eq := hCall2.brkStart_eq.trans hSt0Rel.brkStart_eq
      counts_eq := UserAllocCountsEq.trans (UserAllocCountsEq_of_groups_eq hGrps3)
        (UserAllocCountsEq.trans hCall2.counts_eq hSt0Rel.counts_eq)
      next_avail :=
        ⟨hCall2.next_avail.1.trans hSt0Rel.next_avail.1,
         hCall2.next_avail.2.trans hSt0Rel.next_avail.2⟩
      groups_ring_len := by
        have h1 := hSt0Rel.groups_ring_len
        have h2 := hCall2.groups_ring_len
        rw [hGrps3, hFmr3]; omega
      sub_preserved := by
        rw [hGrps3]; exact GroupsSubPreserved.trans hCall2.sub_preserved hSt0Rel.sub_preserved
      phys_sum := by rw [hGrps3, hCall2.phys_sum, hSt0Rel.phys_sum]
      mmap_unmap := fun h63 => by
        rw [← hgEq] at h63; have := hSt0Rel.g_sc_lt48; unfold Pure.MMAP_SC at h63; omega
      singleton_short_unmap := fun ⟨_, _, hmp, _⟩ => by rw [← hgEq] at hmp; omega
      large_last_unmap := fun _ ⟨_, _, hmp, _⟩ => by rw [← hgEq] at hmp; omega
      unmapped_erased := fun hu => by
        obtain ⟨x, hx1, hmp, hump, hne⟩ := hCall2.unmapped_erased hu
        obtain ⟨x0, hx0, hpr⟩ := hSt0Rel.sub_preserved x hx1
        exact ⟨x0, hx0, by rwa [← hpr.2.2.2.1], by rwa [← hpr.2.2.2.1],
          fun y hy => by rw [← hpr.1]; exact hne y hy⟩ }



end VerifiedLibraries.MallocngX86.NontrivialFree
