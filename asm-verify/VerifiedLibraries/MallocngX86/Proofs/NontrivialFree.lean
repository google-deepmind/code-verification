/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import VerifiedLibraries.MallocngX86.Proofs.Spec
public import VerifiedLibraries.MallocngX86.Proofs.HeapInv
public import VerifiedLibraries.MallocngX86.Proofs.FreeImpl
public import VerifiedLibraries.MallocngX86.Proofs.NontrivialFreeBase

import ProofLib.X86.Lowering.Cert
import ProofLib.X86.Sep.Tactics
import ProofLib.Core.V4.Tactics.ErasedStep
import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeEnqueuePure
import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeErasePure
import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeNestedErasePure
import VerifiedLibraries.MallocngX86.Proofs.CertShards
import VerifiedLibraries.MallocngX86.Proofs.GetMeta
import VerifiedLibraries.MallocngX86.Proofs.V5Helpers
import VerifiedLibraries.MallocngX86.Proofs.NontrivialFreeHelpers
import VerifiedLibraries.MallocngX86.Proofs.NontrivialFreeRing
import VerifiedLibraries.MallocngX86.Generated.X86.NontrivialFreeCert

/-!
# Verified Stock Musl 1.2.5 x86-64 `nontrivial_free` (`NontrivialFree`)

Proves `nontrivial_free_open_fnSpecAt` matching `FreeImpl.nontrivialFreeOpenFnSpec` over arbitrary
`pl : LinkPlacement` using ProofLib V5 (`NontrivialFreeCert`, strictly private) and strong
induction on `49 - min g.sc 48` for nested-group recursive unwinding.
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

private theorem nf_rmw_or32 {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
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

private theorem nf_rmw_sub64 {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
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

private theorem nf_cas32_eq {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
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

private theorem nf_store128_zero {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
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

private theorem nf_load_u64_lo8 {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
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

private theorem nf_load_u64_lo16 {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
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
private theorem nf_b11_wp {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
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
private theorem nf_b89_free_meta_wp {pl : LinkPlacement}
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

set_option maxRecDepth 2000 in
/-- `B45` 32-byte zeroing loop (`unmap_seq[k..31] := 0`) -> `B46` (`seq := 1`) -> `B86`. -/
private theorem nf_b45_zero_unmapSeq_loop {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {sc64 gMeta : BitVec 64} {F : X86.SepProp}
    (hSym4 : envCtx.symAddr 4 = pl.atomAddr malloc_contextAtomId + 912#64)
    (k : Nat) (hk : k < 32) (rem : List (BitVec 8)) (hrem : rem.length = 32 - k)
    (curSeq : BitVec 8)
    (hToB86 : (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 k) .full
                 (List.replicate (32 - k) 0#8) ∗
               X86.ptsTo (pl.atomAddr malloc_contextAtomId + 912#64) .full [1#8] ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab post post onExit 86
        [.int .w64 sc64, .int .w64 gMeta]) :
    (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 k) .full rem ∗
     X86.ptsTo (pl.atomAddr malloc_contextAtomId + 912#64) .full [curSeq] ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab post post onExit 45
        [.int .w64 sc64, .int .w64 (pl.atomAddr malloc_contextAtomId + 848#64 + 32#64),
         .int .w64 (pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 k),
         .int .w64 gMeta] := by
  generalize hn : 32 - k = n
  induction n generalizing k rem F with
  | zero => omega
  | succ m ih =>
    cases rem with
    | nil => simp at hrem; omega
    | cons b tl =>
      have htlLen : tl.length = m := by simp at hrem; omega
      have hSplit : X86.ptsTo (pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 k) .full (b :: tl) =
          (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 k) .full [b] ∗
           X86.ptsTo (pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 (k + 1)) .full tl) := by
        have hCons : b :: tl = [b] ++ tl := rfl
        conv => lhs; rw [hCons]
        rw [X86.ptsTo_append (by simp; omega)]
        have ha : (pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 k) + BitVec.ofNat 64 [b].length =
            pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 (k + 1) := by
          simp only [List.length_singleton]; bv_omega
        rw [ha]
      rw [hSplit]
      simp only [X86.sepConj_assoc]
      wp_erased_enter
      repeat wp_erased_pure
      refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w8)
        (a := pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 k)
        (by simp [envGet, List.getD, Option.getD_some, Val.as64])
        (by simp [MemW.bytes]) ?_
      repeat wp_erased_pure
      wp_erased_term
      have hNextAddr : (pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 k) + 1#64 =
          pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 (k + 1) := by
        rw [BitVec.add_assoc, show BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) by
          rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]]
      rw [hNextAddr]
      cases m with
      | zero =>
        have hk31 : k = 31 := by omega
        subst hk31
        have hEq32 : (pl.atomAddr malloc_contextAtomId + 848#64 + 32#64 !=
            pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 32) = false := by
          simp
        simp only [hEq32, Bool.false_eq_true, ↓reduceIte]
        -- B46: `[symAddr 4] := 1#8` -> B86
        wp_erased_enter
        repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 912#64) .full [curSeq] ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w8)
          (a := pl.atomAddr malloc_contextAtomId + 912#64)
          (by simp [envGet, List.getD, Option.getD_some, Val.as64, x86V4Arch, x86V4ArchWith, hSym4])
          (by simp [MemW.bytes]) ?_
        wp_erased_steps
        wp_erased_term
        cases tl with
        | nil =>
          refine X86.Entails.trans ?_ hToB86
          simp only [show 32 - 31 = 1 from rfl, List.replicate_one, X86.ptsTo_nil]; sep_perm
        | cons _ _ => simp at htlLen
      | succ m' =>
        have hNe32 : (pl.atomAddr malloc_contextAtomId + 848#64 + 32#64 !=
            pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 (k + 1)) = true := by
          have hne : pl.atomAddr malloc_contextAtomId + 848#64 + 32#64 ≠
              pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 (k + 1) := by
            intro heq
            have h32 : (32#64 : BitVec 64) = BitVec.ofNat 64 (k + 1) := by bv_omega
            have htn := congrArg BitVec.toNat h32
            simp only [BitVec.toNat_ofNat] at htn
            rw [Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)] at htn
            omega
          exact bne_iff_ne.mpr hne
        simp only [hNe32, ↓reduceIte]
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 (k + 1)) .full tl ∗
               X86.ptsTo (pl.atomAddr malloc_contextAtomId + 912#64) .full [curSeq] ∗
               (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 k) .full [0#8] ∗ F))) ?_
        refine ih (k + 1) (by omega) tl (by omega) ?_ (by omega)
        refine X86.Entails.trans ?_ hToB86
        have hRep : List.replicate (32 - k) 0#8 = [0#8] ++ List.replicate (32 - (k + 1)) 0#8 := by
          rw [show 32 - k = (32 - (k + 1)) + 1 by omega, List.replicate_succ]; rfl
        rw [hRep, X86.ptsTo_append (by simp; omega)]
        have ha : (pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 k) + BitVec.ofNat 64 [0#8].length =
            pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 (k + 1) := by
          simp only [List.length_singleton]; bv_omega
        rw [ha]; sep_perm

/-- `B84 -> {B44..B46 | B85} -> B86 -> {B88 | B87 -> B88} -> B89`: updates `ctx.seq` and
    `ctx.unmap_seq`, loads `(g.groupAddr, g.physBytes)` from `MetaSlot g`, and enters `B89`. -/
private theorem nf_b84_mmap_wp {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {g : Pure.GroupDesc} {st : Pure.MallocngState} {F : X86.SepProp}
    (hSym1 : envCtx.symAddr 1 = pl.atomAddr malloc_contextAtomId)
    (hSym3 : envCtx.symAddr 3 = pl.atomAddr malloc_contextAtomId + 848#64)
    (hSym4 : envCtx.symAddr 4 = pl.atomAddr malloc_contextAtomId + 912#64)
    (hSc64 : g.sc < 64) (_hLast32 : g.lastIdx < 32)
    (_hMpPos : 0 < g.mapPages) (_hMpLim : g.mapPages * 4096 < 2 ^ 64)
    (hUnmapLen : st.unmapSeq.length = 32)
    (hToB89 : ∀ (unmapSeq' : List (BitVec 8)) (seq' : BitVec 8),
      unmapSeq'.length = 32 →
      (MetaSlot g ∗
       AllocCtx (pl.atomAddr malloc_contextAtomId) { st with unmapSeq := unmapSeq', seq := seq' } ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab post post onExit 89
        [.int .w64 g.groupAddr, .int .w64 (BitVec.ofNat 64 g.physBytes), .int .w64 g.metaAddr]) :
    (MetaSlot g ∗ AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab post post onExit 84
        [.int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.metaAddr] := by
  obtain ⟨Fctx, hCtxOpen, hCtxClose⟩ := allocCtx_focus_unmapSeq_seq (pl.atomAddr malloc_contextAtomId) st
  rw [hCtxOpen]
  -- Shared `B88 -> B89` continuation
  have hB88 : ∀ (unmapSeq' : List (BitVec 8)) (seq' : BitVec 8),
      unmapSeq'.length = 32 →
      (MetaSlot g ∗
       X86.ptsTo (pl.atomAddr malloc_contextAtomId + 848#64) .full unmapSeq' ∗
       X86.ptsTo (pl.atomAddr malloc_contextAtomId + 912#64) .full [seq'] ∗ Fctx ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab post post onExit 88
        [.int .w64 g.metaAddr] := by
    intro unmapSeq' seq' hLen'
    let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
    have hMetaOpen : MetaSlot g =
        (X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗
         X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
         (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
          X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗
          X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full g.availMask ∗
          X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full g.freedMask)) := by
      unfold MetaSlot X86.ptsToU64
      have h16 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM = g.metaAddr + 16#64 := rfl
      have h32 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS = g.metaAddr + 32#64 := rfl
      rw [h16, h32]; sep_perm
    rw [hMetaOpen]
    simp only [X86.sepConj_assoc]
    wp_erased_enter
    repeat wp_erased_pure
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
      (a := g.metaAddr + 32#64) (dq := .full) (bs := AsmCore.leBytes64 flags)
      (by simp [envGet, List.getD, Option.getD_some, Val.as64])
      (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
    repeat wp_erased_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
      (a := g.metaAddr + 16#64) (dq := .full) (bs := AsmCore.leBytes64 g.groupAddr)
      (by simp [envGet, List.getD, Option.getD_some, Val.as64])
      (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
    wp_erased_steps
    wp_erased_term
    have hMapMask : (flags &&& 0xfffffffffffff000#64) = BitVec.ofNat 64 g.physBytes := by
      unfold Pure.GroupDesc.physBytes
      have h : Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages &&& 0xfffffffffffff000#64 =
          BitVec.ofNat 64 (g.mapPages * 4096) := packMetaFlags_mapBytes
      simpa [flags] using h
    rw [hMapMask]
    refine X86.Entails.trans ?_ (hToB89 unmapSeq' seq' hLen')
    rw [hMetaOpen, ← hCtxClose unmapSeq' seq']; sep_perm
  -- Shared `B86 -> {B88 | B87 -> B88}` continuation
  have hB86 : ∀ (unmapSeq1 : List (BitVec 8)) (seq1 : BitVec 8),
      unmapSeq1.length = 32 →
      (MetaSlot g ∗
       X86.ptsTo (pl.atomAddr malloc_contextAtomId + 848#64) .full unmapSeq1 ∗
       X86.ptsTo (pl.atomAddr malloc_contextAtomId + 912#64) .full [seq1] ∗ Fctx ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab post post onExit 86
        [.int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.metaAddr] := by
    intro unmapSeq1 seq1 hLen1
    wp_erased_steps
    wp_erased_term
    by_cases hRng : 7 ≤ g.sc ∧ g.sc ≤ 38
    · have hNotUgt : BitVec.ult (BitVec.setWidth 32 31#64) (BitVec.setWidth 32 (BitVec.ofNat 64 g.sc) - 7#32) = false := by
        have hAll : ∀ s : Fin 64, 7 ≤ s.1 → s.1 ≤ 38 →
            BitVec.ult (BitVec.setWidth 32 31#64) (BitVec.setWidth 32 (BitVec.ofNat 64 s.1) - 7#32) = false := by decide
        exact hAll ⟨g.sc, hSc64⟩ hRng.1 hRng.2
      simp only [W.bits, BitVec.truncate, hNotUgt, Bool.false_eq_true, ↓reduceIte]
      -- B87: `ctx.unmap_seq[sc - 7] := ctx.seq` -> B88
      let idxU := g.sc - 7
      have hIdxU : idxU < unmapSeq1.length := by omega
      have hSplitU : unmapSeq1 = unmapSeq1.take idxU ++ [unmapSeq1[idxU]'hIdxU] ++ unmapSeq1.drop (idxU + 1) := by
        rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hIdxU,
            List.take_append_drop]
      have hPtsU : X86.ptsTo (pl.atomAddr malloc_contextAtomId + 848#64) .full unmapSeq1 =
          (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 848#64) .full (unmapSeq1.take idxU) ∗
           X86.ptsTo (pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 idxU) .full [unmapSeq1[idxU]'hIdxU] ∗
           X86.ptsTo (pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 (idxU + 1)) .full (unmapSeq1.drop (idxU + 1))) := by
        conv => lhs; rw [hSplitU]
        rw [X86.ptsTo_append (by simp; omega), X86.ptsTo_append (by simp; omega)]
        have hl1 : (unmapSeq1.take idxU).length = idxU := by simp; omega
        have hl2 : (unmapSeq1.take idxU ++ [unmapSeq1[idxU]'hIdxU]).length = idxU + 1 := by simp; omega
        rw [hl1, hl2]; sep_perm
      rw [hPtsU]
      wp_erased_enter
      repeat wp_erased_pure
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 912#64) .full [seq1] ∗ _)) ?_
      refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
        (a := pl.atomAddr malloc_contextAtomId + 912#64) (dq := .full) (bs := [seq1])
        (by simp [envGet, List.getD, Option.getD_some, Val.as64, x86V4Arch, x86V4ArchWith, hSym4])
        (by simp [MemW.bytes]) ?_
      simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
      repeat wp_erased_pure
      have hOffAddr : pl.atomAddr malloc_contextAtomId +
          BitVec.signExtend 64 (BitVec.ofNat 32 g.sc - 7#32) + 848#64 =
          pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 idxU := by
        have hSext : BitVec.signExtend 64 (BitVec.ofNat 32 g.sc - 7#32) = BitVec.ofNat 64 idxU := by
          have hAll : ∀ s : Fin 64, 7 ≤ s.1 → s.1 ≤ 38 →
              BitVec.signExtend 64 (BitVec.ofNat 32 s.1 - 7#32) = BitVec.ofNat 64 (s.1 - 7) := by decide
          exact hAll ⟨g.sc, hSc64⟩ hRng.1 hRng.2
        rw [hSext]; bv_omega
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 idxU) .full
               [unmapSeq1[idxU]'hIdxU] ∗ _)) ?_
      refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w8)
        (a := pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 idxU)
        (by simp [envGet, List.getD, Option.getD_some,
            Val.as64, x86V4Arch, x86V4ArchWith, hSym1, hOffAddr])
        (by simp [MemW.bytes]) ?_
      wp_erased_steps
      wp_erased_term
      let unmapSeq2 := unmapSeq1.set idxU seq1
      have hSplitU2 : unmapSeq2 = unmapSeq1.take idxU ++ [seq1] ++ unmapSeq1.drop (idxU + 1) := by
        simp only [unmapSeq2, List.append_assoc, List.singleton_append]
        rw [List.set_eq_take_append_cons_drop]; simp only [hIdxU, ↓reduceIte]
      have hPtsU2 : X86.ptsTo (pl.atomAddr malloc_contextAtomId + 848#64) .full unmapSeq2 =
          (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 848#64) .full (unmapSeq1.take idxU) ∗
           X86.ptsTo (pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 idxU) .full [seq1] ∗
           X86.ptsTo (pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 (idxU + 1)) .full (unmapSeq1.drop (idxU + 1))) := by
        conv => lhs; rw [hSplitU2]
        rw [X86.ptsTo_append (by simp; omega), X86.ptsTo_append (by simp; omega)]
        have hl1 : (unmapSeq1.take idxU).length = idxU := by simp; omega
        have hl2 : (unmapSeq1.take idxU ++ [seq1]).length = idxU + 1 := by simp; omega
        rw [hl1, hl2]; sep_perm
      refine X86.Entails.trans ?_ (hB88 unmapSeq2 seq1 (by simp [unmapSeq2, hLen1]))
      rw [hPtsU2]; sep_perm
    · have hUgt : BitVec.ult (BitVec.setWidth 32 31#64) (BitVec.setWidth 32 (BitVec.ofNat 64 g.sc) - 7#32) = true := by
        have hAll : ∀ s : Fin 64, ¬(7 ≤ s.1 ∧ s.1 ≤ 38) →
            BitVec.ult (BitVec.setWidth 32 31#64) (BitVec.setWidth 32 (BitVec.ofNat 64 s.1) - 7#32) = true := by decide
        exact hAll ⟨g.sc, hSc64⟩ hRng
      simp only [W.bits, BitVec.truncate, hUgt, ↓reduceIte]
      exact hB88 unmapSeq1 seq1 hLen1
  -- Step B84: load `ctx.seq`, branch on `seq == 0xff`
  wp_erased_enter
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 912#64) .full [st.seq] ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
    (a := pl.atomAddr malloc_contextAtomId + 912#64) (dq := .full) (bs := [st.seq])
    (by simp [envGet, List.getD, Option.getD_some, Val.as64, x86V4Arch, x86V4ArchWith, hSym4])
    (by simp [MemW.bytes]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
  wp_erased_steps
  wp_erased_term
  by_cases hSeqFF : st.seq = 0xff#8
  · simp only [hSeqFF, beq_self_eq_true, ↓reduceIte]
    -- B44 -> B45 loop -> B46 -> B86
    wp_erased_enter
    repeat wp_erased_pure
    wp_erased_term
    simp only [x86V4Arch, x86V4ArchWith, hSym3]
    have hZ0 : pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 0 =
        pl.atomAddr malloc_contextAtomId + 848#64 := by simp
    have hLoop := nf_b45_zero_unmapSeq_loop (pl := pl) (envCtx := envCtx) (cfg := cfg) (ab := ab)
      (post := post) (onExit := onExit) (sc64 := BitVec.ofNat 64 g.sc) (gMeta := g.metaAddr)
      (F := MetaSlot g ∗ Fctx ∗ F) hSym4 0 (by omega) st.unmapSeq (by omega) 0xff#8
      (by rw [hZ0]; exact X86.Entails.trans (by sep_perm) (hB86 (List.replicate 32 0#8) 1#8 (by simp)))
    rw [hZ0] at hLoop
    exact X86.Entails.trans (by sep_perm) hLoop
  · have hSeqNe : (st.seq == 0xff#8) = false := beq_false_of_ne hSeqFF
    simp only [hSeqNe, Bool.false_eq_true, ↓reduceIte]
    -- B85: `[symAddr 4] := st.seq + 1` -> B86
    wp_erased_enter
    repeat wp_erased_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 912#64) .full [st.seq] ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w8)
      (a := pl.atomAddr malloc_contextAtomId + 912#64)
      (by simp [envGet, List.getD, Option.getD_some, Val.as64, x86V4Arch, x86V4ArchWith, hSym4])
      (by simp [MemW.bytes]) ?_
    wp_erased_steps
    wp_erased_term
    refine X86.Entails.trans ?_ (hB86 st.unmapSeq (BitVec.truncate 8 (BitVec.truncate 32 (BitVec.zeroExtend 64 st.seq) + 1#32)) hUnmapLen)
    sep_perm

set_option maxRecDepth 2048 in
/-- `B37 -> {B82 | B38..B42 -> B82}`: activates the new head of `ctx.active[sc]` (if non-null)
    by transferring its `freed_mask &&& ((2 <<< active_idx) - 1)` bits into `avail_mask`. -/
private theorem nf_b37_activate_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {sc : Nat} {gMeta : BitVec 64} {v3 : Val} {st : Pure.MallocngState} {F : X86.SepProp}
    (hSc48 : sc < 48)
    (hHeadInfo : ∀ (hAddr : BitVec 64), activeRingHead st sc = hAddr → hAddr ≠ 0#64 →
      ∃ (hPos : Nat) (hhPos : hPos < st.groups.length),
        let hg := st.groups[hPos]'hhPos
        hg.metaAddr = hAddr ∧ hg.availMask = 0#32 ∧ hg.activeIdx < 32 ∧
        ((hg.freedMask &&& (0#32 - (2#32 <<< BitVec.zeroExtend 32 (BitVec.ofNat 8 hg.activeIdx)))) =
          (hg.freedMask &&& ~~~Pure.fullSlotMask32 hg.activeIdx)) ∧
        ((hg.freedMask &&& ((2#32 <<< BitVec.zeroExtend 32 (BitVec.ofNat 8 hg.activeIdx)) - 1#32)) =
          (hg.freedMask &&& Pure.fullSlotMask32 hg.activeIdx)))
    (hToB82Empty : activeRingHead st sc = 0#64 →
      (AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
       sepList MetaSlot st.groups ∗
       sepList (GroupAt x86VmResources vg) st.groups ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab post post onExit 82
        [.int .w64 gMeta, .int .w64 (pl.atomAddr malloc_contextAtomId), v3])
    (hToB82Act : ∀ (hPos : Nat) (hhPos : hPos < st.groups.length) (v3' : Val),
      let hg := st.groups[hPos]'hhPos
      let mask := Pure.fullSlotMask32 hg.activeIdx
      let hg' : Pure.GroupDesc := { hg with
        availMask := hg.freedMask &&& mask
        freedMask := hg.freedMask &&& ~~~mask }
      let st' : Pure.MallocngState := { st with groups := st.groups.set hPos hg' }
      activeRingHead st sc = hg.metaAddr → hg.metaAddr ≠ 0#64 →
      (AllocCtx (pl.atomAddr malloc_contextAtomId) st' ∗
       sepList MetaSlot st'.groups ∗
       sepList (GroupAt x86VmResources vg) st'.groups ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab post post onExit 82
        [.int .w64 gMeta, .int .w64 (pl.atomAddr malloc_contextAtomId), v3']) :
    (AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
     sepList MetaSlot st.groups ∗
     sepList (GroupAt x86VmResources vg) st.groups ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab post post onExit 37
        [.int .w64 (BitVec.ofNat 64 sc), .int .w64 gMeta,
         .int .w64 (pl.atomAddr malloc_contextAtomId), v3] := by
  obtain ⟨Fctx, hCtxOpen, _⟩ := allocCtx_focus_active_update (pl.atomAddr malloc_contextAtomId) st st
    (sc := sc) hSc48 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ _ _ => rfl)
  rw [hCtxOpen]
  simp only [X86.sepConj_assoc]
  have hActAddr : pl.atomAddr malloc_contextAtomId + (BitVec.ofNat 64 sc <<< 3) + 0x50#64 =
      pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc) := by
    have hAll : ∀ s : Fin 48, BitVec.ofNat 64 s.1 <<< 3 = BitVec.ofNat 64 (8 * s.1) := by decide
    rw [hAll ⟨sc, hSc48⟩]; bv_omega
  wp_erased_enter
  repeat wp_erased_pure
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) (dq := .full)
    (bs := AsmCore.leBytes64 (activeRingHead st sc))
    (by simp [envGet, List.getD, Option.getD_some, Val.as64, hActAddr])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  wp_erased_steps
  wp_erased_term
  by_cases hHd0 : activeRingHead st sc = 0#64
  · simp only [hHd0, beq_self_eq_true, ↓reduceIte]
    refine X86.Entails.trans ?_ (hToB82Empty hHd0)
    rw [hCtxOpen, hHd0]; sep_perm
  · have hHdF : (activeRingHead st sc == 0#64) = false := beq_false_of_ne hHd0
    simp only [hHdF, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hPos, hhPos, hMetaEq, hAv0, hAct32, hNegEq, hPosEq⟩ := hHeadInfo _ rfl hHd0
    let hg := st.groups[hPos]'hhPos
    have hMetaEq' : activeRingHead st sc = hg.metaAddr := hMetaEq.symm
    have hMetaSplit := sepList_extract MetaSlot st.groups hPos hhPos
    have hGrpSplit := sepList_extract (GroupAt x86VmResources vg) st.groups hPos hhPos
    have hGrpFocus : ∃ Fg : X86.SepProp,
        GroupAt x86VmResources vg hg = (GroupActiveIdxAt hg ∗ Fg) ∧
        ∀ (a' f' : BitVec 32),
          GroupAt x86VmResources vg { hg with availMask := a', freedMask := f' } =
            (GroupActiveIdxAt hg ∗ Fg) := by
      unfold GroupAt; dsimp only
      refine ⟨_, by sep_perm, fun a' f' => by
        dsimp only [Pure.GroupDesc.slotEndAddr, Pure.GroupDesc.physBytes]; sep_perm⟩
    obtain ⟨Fg, hGOpen, hGClose⟩ := hGrpFocus
    have hMOpen : MetaSlot hg =
        (X86.ptsTo (hg.metaAddr + 16#64) .full (AsmCore.leBytes64 hg.groupAddr) ∗
         X86.ptsTo (hg.metaAddr + 24#64) .full (AsmCore.leBytes32 hg.availMask) ∗
         X86.ptsTo (hg.metaAddr + 28#64) .full (AsmCore.leBytes32 hg.freedMask) ∗
         X86.ptsToU64 (hg.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full hg.prevMeta ∗
         X86.ptsToU64 (hg.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full hg.nextMeta ∗
         X86.ptsToU64 (hg.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
           (Pure.packMetaFlags hg.lastIdx hg.freeable hg.sc hg.mapPages)) := by
      unfold MetaSlot X86.ptsToU64 X86.ptsToU32
      have h16 : hg.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM = hg.metaAddr + 16#64 := rfl
      have h24 : hg.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK = hg.metaAddr + 24#64 := rfl
      have h28 : hg.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK = hg.metaAddr + 28#64 := rfl
      rw [h16, h24, h28]; sep_perm
    rw [hMetaSplit, hGrpSplit, hMOpen, hGOpen]
    -- Unpack `GroupActiveIdxAt hg` into concrete byte `actByte` (preserving `GroupActiveIdxAt hg` on close)
    refine X86.Entails.trans (by sep_perm : _ ⊢ (GroupActiveIdxAt hg ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ (groupActiveIdxAt_open hg hAct32)) ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _))
      (X86.sepExists_elim fun actByte => ?_)
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.pure_sepConj_elim_left fun ⟨hActMask, hActMp⟩ => ?_)
    have hActBack : X86.ptsTo (hg.groupAddr + 8#64) .full [actByte] ⊢ GroupActiveIdxAt hg := by
      unfold GroupActiveIdxAt X86.ptsToU8
      by_cases hMp : 0 < hg.mapPages
      · simp only [hMp, ↓reduceIte, hActMp hMp]; exact X86.Entails.rfl
      · simp only [hMp, ↓reduceIte]
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ actByte)
        exact X86.pure_sepConj_intro_left hActMask X86.Entails.rfl
    have hShlAct : ((2#32 : BitVec 32) <<< ((actByte.zeroExtend 32).toNat % 32)) =
        (2#32 <<< BitVec.zeroExtend 32 (BitVec.ofNat 8 hg.activeIdx)) := by
      have h1 := (shl2_activeByte_eq hAct32 hActMask).1
      have h2 : BitVec.zeroExtend 32 (BitVec.ofNat 8 hg.activeIdx) = BitVec.ofNat 32 hg.activeIdx := by
        have hfin : ∀ a : Fin 32, BitVec.zeroExtend 32 (BitVec.ofNat 8 a.val) = BitVec.ofNat 32 a.val := by decide
        exact hfin ⟨hg.activeIdx, hAct32⟩
      rw [h2]; exact h1
    -- B38: load `avail_mask` at `hg.metaAddr + 24`, verify `== 0` -> B40
    wp_erased_enter
    repeat wp_erased_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (hg.metaAddr + 24#64) .full (AsmCore.leBytes32 hg.availMask) ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w32)
      (a := hg.metaAddr + 24#64) (dq := .full) (bs := AsmCore.leBytes32 hg.availMask)
      (by simp [envGet, List.getD, Option.getD_some, Val.as64, hMetaEq'])
      (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w32]
    repeat wp_erased_pure
    wp_erased_term
    have hAv0' : hg.availMask = 0#32 := hAv0
    simp only [hAv0', beq_self_eq_true, ↓reduceIte]
    -- B40: load `hg.groupAddr` (`+16`), load `activeIdx` (`hg.groupAddr + 8`), compute masks -> B41
    wp_erased_enter
    repeat wp_erased_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (hg.metaAddr + 16#64) .full (AsmCore.leBytes64 hg.groupAddr) ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
      (a := hg.metaAddr + 16#64) (dq := .full) (bs := AsmCore.leBytes64 hg.groupAddr)
      (by simp [envGet, List.getD, Option.getD_some, Val.as64, hMetaEq'])
      (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
    repeat wp_erased_pure
    refine X86.Entails.trans (by unfold X86.ptsToU8; sep_perm :
      _ ⊢ (X86.ptsTo (hg.groupAddr + 8#64) .full [actByte] ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
      (a := hg.groupAddr + 8#64) (dq := .full) (bs := [actByte])
      (by simp [envGet, List.getD, Option.getD_some, Val.as64])
      (by simp [MemW.bytes]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
    repeat wp_erased_pure
    wp_erased_term
    -- B41: load `freed_mask` (`+28`), CAS `(freed_mask, freed_mask &&& negMask)` succeeds -> B42
    wp_erased_enter
    repeat wp_erased_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (hg.metaAddr + 28#64) .full (AsmCore.leBytes32 hg.freedMask) ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w32)
      (a := hg.metaAddr + 28#64) (dq := .full) (bs := AsmCore.leBytes32 hg.freedMask)
      (by simp [envGet, List.getD, Option.getD_some, Val.as64, hMetaEq'])
      (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w32]
    repeat wp_erased_pure
    have hModAct : actByte.toNat % 32 = hg.activeIdx := by
      have h : (actByte &&& 31#8).toNat = (BitVec.ofNat 8 (hg.activeIdx % 32)).toNat :=
        congrArg BitVec.toNat hActMask
      rw [BitVec.toNat_and] at h
      have h31 : (31#8 : BitVec 8).toNat = 2 ^ 5 - 1 := rfl
      rw [h31, Nat.and_two_pow_sub_one_eq_mod] at h
      simp only [BitVec.toNat_ofNat] at h
      have hAct32' : hg.activeIdx < 32 := hAct32
      omega
    refine nf_cas32_eq (a := hg.metaAddr + 28#64) (oldV := hg.freedMask)
      (desV := hg.freedMask &&& (0#32 - (2#32 <<< BitVec.zeroExtend 32 (BitVec.ofNat 8 hg.activeIdx))))
      (by simp [envGet, List.getD, Option.getD_some, Val.as64, hMetaEq'])
      (by simp [envGet, List.getD, Option.getD_some])
      (by
        simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, W.bits, Val.int.injEq, true_and]
        have hlt256 : hg.activeIdx < 256 := by omega
        have hlt32 : hg.activeIdx < 4294967296 := by omega
        simp [hModAct, Nat.mod_eq_of_lt hlt256, Nat.mod_eq_of_lt hlt32]) ?_
    repeat wp_erased_pure
    wp_erased_term
    have hCasDone : (hg.freedMask != BitVec.setWidth 32 (BitVec.zeroExtend 64 hg.freedMask)) = false := by
      have hT : BitVec.setWidth 32 (BitVec.zeroExtend 64 hg.freedMask) = hg.freedMask := by
        apply BitVec.eq_of_toNat_eq; simp
      rw [hT]; exact bne_self_eq_false _
    simp only [W.bits, beq_self_eq_true, ↓reduceIte, hCasDone, Bool.false_eq_true]
    -- B42: store `avail_mask := freed_mask &&& posMask` at `hg.metaAddr + 24` -> B82
    wp_erased_enter
    repeat wp_erased_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (hg.metaAddr + 24#64) .full (AsmCore.leBytes32 0#32) ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w32)
      (a := hg.metaAddr + 24#64)
      (by simp [envGet, List.getD, Option.getD_some, Val.as64, hMetaEq'])
      (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
    simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
      ↓reduceDIte, ProofLib.V4.Tactics.val_encodeLE_w32]
    wp_erased_steps
    wp_erased_term
    have hTrPos : BitVec.setWidth 32 (BitVec.zeroExtend 64
        (BitVec.setWidth 32 (BitVec.zeroExtend 64 (BitVec.setWidth 32 2#64 <<< ((BitVec.zeroExtend 32 actByte).toNat % 32)) +
          18446744073709551615#64))) =
        (2#32 <<< BitVec.zeroExtend 32 (BitVec.ofNat 8 hg.activeIdx)) - 1#32 := by
      change BitVec.setWidth 32 (BitVec.zeroExtend 64
        (BitVec.setWidth 32 (BitVec.zeroExtend 64 ((2#32 : BitVec 32) <<< ((actByte.zeroExtend 32).toNat % 32)) +
          18446744073709551615#64))) = _
      rw [hShlAct]
      have hAll : ∀ a : Fin 32,
          BitVec.setWidth 32 (BitVec.zeroExtend 64
            (BitVec.setWidth 32 (BitVec.zeroExtend 64 (2#32 <<< BitVec.zeroExtend 32 (BitVec.ofNat 8 a.1)) +
              18446744073709551615#64))) =
          (2#32 <<< BitVec.zeroExtend 32 (BitVec.ofNat 8 a.1)) - 1#32 := by decide
      exact hAll ⟨hg.activeIdx, hAct32⟩
    have hTrFm : BitVec.setWidth 32 (BitVec.zeroExtend 64 hg.freedMask) = hg.freedMask := by
      apply BitVec.eq_of_toNat_eq; simp
    simp only [W.bits, BitVec.truncate] at *
    rw [hTrPos, hTrFm, hNegEq, hPosEq]
    let mask := Pure.fullSlotMask32 hg.activeIdx
    let hg' : Pure.GroupDesc := { hg with
      availMask := hg.freedMask &&& mask
      freedMask := hg.freedMask &&& ~~~mask }
    let st' : Pure.MallocngState := { st with groups := st.groups.set hPos hg' }
    have hCtxEq : AllocCtx (pl.atomAddr malloc_contextAtomId) st' =
        AllocCtx (pl.atomAddr malloc_contextAtomId) st := by
      have hHead : ∀ k, activeRingHead st' k = activeRingHead st k := by
        intro k; unfold activeRingHead; dsimp only [st']
        cases (st.activeRings.getD k []).head? with
        | none => rfl
        | some gid =>
          have := Pure.find_set_metaAddr_pub st.groups hPos hhPos hg' rfl rfl gid
          exact this
      unfold AllocCtx freeMetaHead Pure.NUM_SIZE_CLASSES; dsimp only [st']
      rw [List.map_congr_left fun k _ => hHead k]
    have hMSet : sepList MetaSlot st'.groups =
        (MetaSlot hg' ∗ sepList MetaSlot (st.groups.take hPos ++ st.groups.drop (hPos + 1))) := by
      dsimp only [st']
      have := sepList_extract MetaSlot (st.groups.set hPos hg') hPos (by simp [hhPos])
      simpa [List.take_set_of_le (Nat.le_refl _), List.drop_set_of_lt (Nat.lt_succ_self _)] using this
    have hGSet : sepList (GroupAt x86VmResources vg) st'.groups =
        (GroupAt x86VmResources vg hg' ∗
         sepList (GroupAt x86VmResources vg) (st.groups.take hPos ++ st.groups.drop (hPos + 1))) := by
      dsimp only [st']
      have := sepList_extract (GroupAt x86VmResources vg) (st.groups.set hPos hg') hPos (by simp [hhPos])
      simpa [List.take_set_of_le (Nat.le_refl _), List.drop_set_of_lt (Nat.lt_succ_self _)] using this
    have hMClose' : MetaSlot hg' =
        (X86.ptsTo (hg.metaAddr + 16#64) .full (AsmCore.leBytes64 hg.groupAddr) ∗
         X86.ptsTo (hg.metaAddr + 24#64) .full (AsmCore.leBytes32 (hg.freedMask &&& mask)) ∗
         X86.ptsTo (hg.metaAddr + 28#64) .full (AsmCore.leBytes32 (hg.freedMask &&& ~~~mask)) ∗
         X86.ptsToU64 (hg.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full hg.prevMeta ∗
         X86.ptsToU64 (hg.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full hg.nextMeta ∗
         X86.ptsToU64 (hg.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
           (Pure.packMetaFlags hg.lastIdx hg.freeable hg.sc hg.mapPages)) := by
      unfold MetaSlot X86.ptsToU64 X86.ptsToU32
      have h16 : hg.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM = hg.metaAddr + 16#64 := rfl
      have h24 : hg.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK = hg.metaAddr + 24#64 := rfl
      have h28 : hg.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK = hg.metaAddr + 28#64 := rfl
      dsimp only [hg']; rw [h16, h24, h28]; sep_perm
    refine X86.Entails.trans ?_ (hToB82Act hPos hhPos _ hMetaEq.symm (by rw [hMetaEq]; exact hHd0))
    rw [hCtxEq, hCtxOpen, hMSet, hGSet, hMClose', hGClose]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (hg.groupAddr + 8#64) .full [actByte] ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hActBack) ?_
    sep_perm

/-! ## 3. Open-Step Pure Builders & Non-All-Free / Bounce Enqueue Path (`B1..B10, B76 -> B11`) -/

private abbrev NfUsageOk (st0 : Pure.MallocngState) (g : Pure.GroupDesc) (usage' : List (BitVec 64)) : Prop :=
  (g.sc < 48 ∧ g.sc < st0.usageByClass.length ∧
    usage' = st0.usageByClass.set g.sc
      (st0.usageByClass.getD g.sc 0#64 - BitVec.ofNat 64 (g.lastIdx + 1))) ∨
  (g.sc = Pure.MMAP_SC ∧ usage' = st0.usageByClass)

private structure NfMmapSt0Rel (st0 st1 : Pure.MallocngState) (g : Pure.GroupDesc) : Prop where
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

private structure NfNestedSt0Rel (st0 st1 : Pure.MallocngState) (g : Pure.GroupDesc) : Prop where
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

private theorem nf_callPost_markVacated_notAllFree {st : Pure.MallocngState} {gPos idx : Nat}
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

private theorem nf_callPost_enqueue {st : Pure.MallocngState} {gPos idx : Nat}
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

private theorem nf_callPost_markVacated_singletonRetain {st : Pure.MallocngState} {gPos idx : Nat}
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

private theorem nf_callPost_mmap {st0 st1 st2 : Pure.MallocngState} {gPos0 : Nat}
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

private theorem nf_callPost_nested {st0 st1 st2 : Pure.MallocngState} {gPos0 pPos' : Nat}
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

private theorem find_map_enqueue_metaAddr (gs : List Pure.GroupDesc) (gidNew idx : Nat)
    (ring' : List Nat) (ringAddrs' : List (BitVec 64)) (a : Nat) :
    (match (gs.map (Pure.enqueueGroupMap gidNew idx ring' ringAddrs')).find? (fun x => x.groupId == a) with
     | some x => x.metaAddr | none => 0#64) =
    (match gs.find? (fun x => x.groupId == a) with | some x => x.metaAddr | none => 0#64) :=
  Pure.find_map_upd_metaAddr gs _ (fun x => by
    unfold Pure.enqueueGroupMap; split; exact ⟨rfl, rfl⟩; split <;> exact ⟨rfl, rfl⟩) a

/-- `B1 -> {B11 | B2 -> B4 -> {B11 | B5 -> B7 -> B9 -> {B76 | B10} -> B11}}`:
    marks vacated slot `idx` freed in `g.freedMask`, enqueuing `g` into `activeRings[g.sc]` if
    `g` was previously full and not the active ring head, and returns `(0, 0)` with `nfPostStepStrong`. -/
private theorem nf_b1_enqueue_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {physAvail slotsAvail : Nat} {st : Pure.MallocngState} {gPos idx : Nat}
    {F : X86.SepProp}
    (hSym1 : envCtx.symAddr 1 = pl.atomAddr malloc_contextAtomId)
    (hvac : Pure.VacatedSlotState st gPos idx) (hVa : X86VaBounds st)
    (hsc48 : (st.groups[gPos]'hvac.1).sc < 48)
    (hstride : Pure.sizeClassStride (st.groups[gPos]'hvac.1).sc ≤ (st.groups[gPos]'hvac.1).stride)
    (hnall : (1#32 <<< idx) +
      ((st.groups[gPos]'hvac.1).freedMask ||| (st.groups[gPos]'hvac.1).availMask) ≠
      Pure.fullSlotMask32 (st.groups[gPos]'hvac.1).lastIdx) :
    let g := st.groups[gPos]'hvac.1
    (AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
     sepList MetaSlot st.groups ∗
     sepList (GroupAt x86VmResources vg) st.groups ∗
     sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
     FreeMetaRingSep st.freeMetaRing ∗
     X86.brkOwn st.brkStart st.brkCur ∗
     SlabPool x86VmResources vg physAvail slotsAvail ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab
        (fun rets => nfPostStepStrong vg pl physAvail slotsAvail st gPos hvac.1 rets ∗ F)
        (fun rets => nfPostStepStrong vg pl physAvail slotsAvail st gPos hvac.1 rets ∗ F)
        onExit 1
        [.int .w64 (BitVec.ofNat 64 g.sc),
         .int .w64 g.metaAddr,
         .int .w64 (BitVec.zeroExtend 64 (g.freedMask ||| g.availMask)),
         .int .w64 (BitVec.zeroExtend 64 (1#32 <<< idx))] := by
  intro g
  have vrf := extract_vacatedRingFacts hvac
  have hsc48' : g.sc < 48 := hsc48
  have hScLen : g.sc < st.activeRings.length := by
    have := vrf.hrings_len; have : g.sc < 48 := hsc48; omega
  have hMaskTr : BitVec.setWidth 32 (BitVec.zeroExtend 64 (g.freedMask ||| g.availMask)) =
      g.freedMask ||| g.availMask := by
    apply BitVec.eq_of_toNat_eq; simp
  have hSelfTr : BitVec.setWidth 32 (BitVec.zeroExtend 64 (1#32 <<< idx)) = 1#32 <<< idx := by
    apply BitVec.eq_of_toNat_eq; simp
  -- Shared closure for entering `B11` when `g` is already in `activeRings[g.sc]` (`markVacatedSlotFreed_inv`)
  have hMarkB11 : (∀ hsc : g.sc < st.activeRings.length, g.groupId ∈ st.activeRings[g.sc]'hsc) →
      (AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
       sepList MetaSlot st.groups ∗
       sepList (GroupAt x86VmResources vg) st.groups ∗
       sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
       FreeMetaRingSep st.freeMetaRing ∗
       X86.brkOwn st.brkStart st.brkCur ∗
       SlabPool x86VmResources vg physAvail slotsAvail ∗ F) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab
          (fun rets => nfPostStepStrong vg pl physAvail slotsAvail st gPos hvac.1 rets ∗ F)
          (fun rets => nfPostStepStrong vg pl physAvail slotsAvail st gPos hvac.1 rets ∗ F)
          onExit 11 [.int .w64 g.metaAddr, .int .w64 (BitVec.zeroExtend 64 (1#32 <<< idx))] := by
    intro hInRing
    have hMark := Pure.markVacatedSlotFreed_inv hvac ⟨hsc48, hstride, hInRing⟩
    obtain ⟨hInv', hTbl', hMa', hFmr', hMetaMap', hPhys'⟩ := hMark
    let st' := Pure.markVacatedSlotFreedState st gPos idx
    let g' : Pure.GroupDesc := { g with freedMask := g.freedMask ||| (1#32 <<< idx) }
    have hSt'Eq : st' = { st with groups := st.groups.set gPos g' } := by
      unfold st' Pure.markVacatedSlotFreedState
      rw [List.getElem?_eq_getElem hvac.1]
    have hCtxEq : AllocCtx (pl.atomAddr malloc_contextAtomId) st' =
        AllocCtx (pl.atomAddr malloc_contextAtomId) st := by
      have hHead : ∀ k, activeRingHead st' k = activeRingHead st k := by
        intro k; unfold activeRingHead; rw [hSt'Eq]; dsimp only
        cases (st.activeRings.getD k []).head? with
        | none => rfl
        | some gid => exact Pure.find_set_metaAddr_pub st.groups gPos hvac.1 g' rfl rfl gid
      unfold AllocCtx freeMetaHead Pure.NUM_SIZE_CLASSES
      have hM : (List.range 48).map (activeRingHead st') = (List.range 48).map (activeRingHead st) :=
        List.map_congr_left fun k _ => hHead k
      rw [hM, hSt'Eq]
    have hMetaSplit := sepList_extract MetaSlot st.groups gPos hvac.1
    obtain ⟨Fm, hMOpen, hMClose⟩ := metaSlot_focus_masks g
    have hMetaSet : sepList MetaSlot st'.groups =
        (MetaSlot g' ∗ sepList MetaSlot (st.groups.take gPos ++ st.groups.drop (gPos + 1))) := by
      rw [hSt'Eq]; dsimp only
      have := sepList_extract MetaSlot (st.groups.set gPos g') gPos (by simp [hvac.1])
      simpa [List.take_set_of_le (Nat.le_refl _), List.drop_set_of_lt (Nat.lt_succ_self _)] using this
    have hGrpEq : sepList (GroupAt x86VmResources vg) st'.groups =
        sepList (GroupAt x86VmResources vg) st.groups := by
      rw [hSt'Eq]; dsimp only
      refine sepList_congr (by simp) fun k hk1 hk2 => ?_
      by_cases hkg : k = gPos
      · subst k; rw [List.getElem_set_self]; unfold GroupAt; rfl
      · rw [List.getElem_set_ne (Ne.symm hkg)]
    have hMOpen2 : MetaSlot g = (X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
        (X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗ Fm)) := by
      rw [hMOpen]; sep_perm
    rw [hMetaSplit, hMOpen2]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗ _)) ?_
    refine nf_b11_wp (oldFreed := g.freedMask) (selfMask := 1#32 <<< idx) ?_
    dsimp only [nfPostStepStrong]
    refine X86.Entails.trans ?_ (X86.sepConj_mono_left _ (X86.sepExists_intro _ st'))
    refine X86.Entails.trans ?_ (X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left
      ⟨⟨0, rfl, by decide, nf_callPost_markVacated_notAllFree hvac hVa hsc48 hstride hInRing hnall⟩,
       fun m hnf hng => ⟨by rwa [hFmr'], by rwa [hMetaMap']⟩⟩ X86.Entails.rfl))
    refine X86.Entails.trans ?_ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _
      (X86.pure_sepConj_intro_left ⟨hInv', x86VaBounds_markVacatedSlotFreed hVa⟩ X86.Entails.rfl)))
    have hMClose' := hMClose g.availMask (g.freedMask ||| (1#32 <<< idx))
    have hGEq' : { g with availMask := g.availMask, freedMask := g.freedMask ||| (1#32 <<< idx) } = g' := rfl
    rw [hGEq'] at hMClose'
    have hBrkEq : X86.brkOwn st'.brkStart st'.brkCur = X86.brkOwn st.brkStart st.brkCur := by rw [hSt'Eq]
    have hSecEq : st'.secret = st.secret := by rw [hSt'Eq]
    rw [hCtxEq, hMetaSet, hGrpEq, ← hMClose', hMa', hFmr', hBrkEq, hSecEq]
    simp only [beq_self_eq_true, ↓reduceIte, X86.sepConj_emp]
    sep_perm
  -- Enter `B1`: check `(freed_mask ||| avail_mask) != 0`
  wp_erased_enter
  repeat wp_erased_pure
  wp_erased_term
  simp only [W.bits, BitVec.truncate, hMaskTr, BitVec.and_self]
  by_cases hOr0 : (g.freedMask ||| g.availMask) = 0#32
  · simp only [hOr0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hav0 : g.availMask = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i _
      have := congrArg (fun x : BitVec 32 => x.getLsbD i) hOr0
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
      rw [BitVec.getLsbD_zero]; exact this.2
    have hfm0 : g.freedMask = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i _
      have := congrArg (fun x : BitVec 32 => x.getLsbD i) hOr0
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
      rw [BitVec.getLsbD_zero]; exact this.1
    -- B2: `sc <= 47` (`sle 0x2f`) -> B4
    wp_erased_enter
    repeat wp_erased_pure
    wp_erased_term
    have hSle47 : BitVec.sle (BitVec.setWidth 32 (BitVec.ofNat 64 g.sc)) (BitVec.setWidth 32 47#64) = true := by
      have hAll : ∀ s : Fin 48, BitVec.sle (BitVec.setWidth 32 (BitVec.ofNat 64 s.1)) (BitVec.setWidth 32 47#64) = true := by decide
      exact hAll ⟨g.sc, hsc48⟩
    simp only [W.bits, BitVec.truncate, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux,
      List.length_nil, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, ↓reduceDIte, hSle47, ↓reduceIte]
    -- B4: load `ctx.active[g.sc]` and compare `== g.metaAddr`
    have hSextSc : BitVec.signExtend 64 (BitVec.ofNat 32 g.sc) = BitVec.ofNat 64 g.sc := by
      have hAll : ∀ s : Fin 48, BitVec.signExtend 64 (BitVec.ofNat 32 s.1) = BitVec.ofNat 64 s.1 := by decide
      exact hAll ⟨g.sc, hsc48⟩
    have hSextScTr : BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 g.sc)) = BitVec.ofNat 64 g.sc := by
      simpa using hSextSc
    have hActAddr : pl.atomAddr malloc_contextAtomId +
        (BitVec.signExtend 64 (BitVec.ofNat 32 g.sc) <<< 3) + 80#64 =
        pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc) := by
      rw [hSextSc]
      have hShift : BitVec.ofNat 64 g.sc <<< 3 = BitVec.ofNat 64 (8 * g.sc) := by
        have hAll : ∀ s : Fin 48, BitVec.ofNat 64 s.1 <<< 3 = BitVec.ofNat 64 (8 * s.1) := by decide
        exact hAll ⟨g.sc, hsc48⟩
      rw [hShift]; bv_omega
    obtain ⟨Fctx, hCtxOpen, hCtxClose⟩ := allocCtx_focus_active_update (pl.atomAddr malloc_contextAtomId)
      st (Pure.enqueueVacatedGroupState st gPos idx) (sc := g.sc) hsc48
      (by unfold Pure.enqueueVacatedGroupState; rw [List.getElem?_eq_getElem hvac.1])
      (by unfold Pure.enqueueVacatedGroupState; rw [List.getElem?_eq_getElem hvac.1])
      (by unfold Pure.enqueueVacatedGroupState; rw [List.getElem?_eq_getElem hvac.1])
      (by unfold Pure.enqueueVacatedGroupState; rw [List.getElem?_eq_getElem hvac.1])
      (by unfold Pure.enqueueVacatedGroupState; rw [List.getElem?_eq_getElem hvac.1])
      (by unfold Pure.enqueueVacatedGroupState; rw [List.getElem?_eq_getElem hvac.1])
      (by unfold Pure.enqueueVacatedGroupState; rw [List.getElem?_eq_getElem hvac.1])
      (by unfold Pure.enqueueVacatedGroupState; rw [List.getElem?_eq_getElem hvac.1])
      (by unfold Pure.enqueueVacatedGroupState; rw [List.getElem?_eq_getElem hvac.1])
      (by unfold Pure.enqueueVacatedGroupState; rw [List.getElem?_eq_getElem hvac.1])
      (by unfold Pure.enqueueVacatedGroupState; rw [List.getElem?_eq_getElem hvac.1])
      (by unfold Pure.enqueueVacatedGroupState; rw [List.getElem?_eq_getElem hvac.1])
      (by unfold Pure.enqueueVacatedGroupState; rw [List.getElem?_eq_getElem hvac.1])
      (by unfold Pure.enqueueVacatedGroupState; rw [List.getElem?_eq_getElem hvac.1])
      (by unfold Pure.enqueueVacatedGroupState; rw [List.getElem?_eq_getElem hvac.1])
      (by unfold Pure.enqueueVacatedGroupState; rw [List.getElem?_eq_getElem hvac.1])
      (by
        intro k hk hne
        unfold activeRingHead Pure.enqueueVacatedGroupState
        rw [List.getElem?_eq_getElem hvac.1]; dsimp only
        have hget : (st.activeRings.set g.sc (st.activeRings.getD g.sc [] ++ [g.groupId])).getD k [] =
            st.activeRings.getD k [] := by
          simp only [List.getD_eq_getElem?_getD]
          by_cases hkl : k < st.activeRings.length
          · rw [List.getElem?_eq_getElem (by simp [hkl]), List.getElem_set_ne (Ne.symm hne),
                List.getElem?_eq_getElem hkl]
          · have hge : st.activeRings.length ≤ k := by omega
            have hge' : (st.activeRings.set g.sc (st.activeRings[g.sc]?.getD [] ++ [g.groupId])).length ≤ k := by
              simp [hge]
            rw [List.getElem?_eq_none hge', List.getElem?_eq_none hge]
        rw [hget]
        cases (st.activeRings.getD k []).head? with
        | none => rfl
        | some gid =>
          exact Pure.find_map_upd_metaAddr st.groups _ (fun x => by
            unfold Pure.enqueueGroupMap; split
            · exact ⟨rfl, rfl⟩
            · split <;> exact ⟨rfl, rfl⟩) gid)
    rw [hCtxOpen]
    wp_erased_enter
    repeat wp_erased_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc)) .full
             (AsmCore.leBytes64 (activeRingHead st g.sc)) ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
      (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc))
      (dq := .full) (bs := AsmCore.leBytes64 (activeRingHead st g.sc))
      (by simp [envGet, List.getD, Option.getD_some,
          Val.as64, x86V4Arch, x86V4ArchWith, hSym1, BitVec.truncate, hActAddr])
      (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
    repeat wp_erased_pure
    wp_erased_term
    by_cases hIsHead : activeRingHead st g.sc = g.metaAddr
    · simp only [hIsHead, beq_self_eq_true, ↓reduceIte]
      refine X86.Entails.trans ?_ (hMarkB11 (vrf.hhead_in_ring hsc48 hIsHead))
      rw [hCtxOpen, hIsHead]; sep_perm
    · simp only [beq_false_of_ne hIsHead, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hPrev0, hNext0, hNotInRing⟩ := vrf.hzero_not_head_not_in_ring hsc48 hav0 hfm0 hIsHead
      have hEnqInv := Pure.enqueueVacatedGroup_inv hvac hsc48 hstride hav0 hfm0 hNotInRing
      obtain ⟨hInv', hTbl', hMa', hFmr', hMetaMap', hPhys'⟩ := hEnqInv
      let st' := Pure.enqueueVacatedGroupState st gPos idx
      have hGrpEq' : sepList (GroupAt x86VmResources vg) st'.groups =
          sepList (GroupAt x86VmResources vg) st.groups := by
        unfold st' Pure.enqueueVacatedGroupState
        rw [List.getElem?_eq_getElem hvac.1]; dsimp only
        exact sepList_groupAt_enqueue_eq vg st.groups g.groupId idx _ _
      have hB9Addr : pl.atomAddr malloc_contextAtomId +
          ((BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 g.sc)) + 10#64) <<< 3) =
          pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc) := by
        have hSe : BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 g.sc)) = BitVec.ofNat 64 g.sc := hSextScTr
        rw [hSe]
        have hAll : ∀ s : Fin 48, (BitVec.ofNat 64 s.1 + 10#64) <<< 3 = 80#64 + BitVec.ofNat 64 (8 * s.1) := by decide
        rw [hAll ⟨g.sc, hsc48⟩]; bv_omega
      by_cases hEmpty : activeRingHead st g.sc = 0#64
      · -- Empty ring (`B5 -> B7 -> B9 -> B76 -> B11`)
        have hMetaSplit := sepList_extract MetaSlot st.groups gPos hvac.1
        obtain ⟨FmL, hMlO, hMlC⟩ := metaSlot_focus_links g
        have hMOpen3 : MetaSlot g =
            (X86.ptsTo g.metaAddr .full (AsmCore.leBytes64 0#64) ∗
             X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 0#64) ∗
             X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 0#32) ∗
             (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full g.groupAddr ∗
              X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full g.availMask ∗
              X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
                (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages))) := by
          unfold MetaSlot X86.ptsToU64 X86.ptsToU32
          rw [hPrev0, hNext0, hfm0]
          have h0 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV = g.metaAddr := by simp [Pure.META_OFF_PREV]
          have h8 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT = g.metaAddr + 8#64 := rfl
          have h28 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK = g.metaAddr + 28#64 := rfl
          rw [h0, h8, h28]; sep_perm
        rw [hMetaSplit, hMOpen3, hEmpty]
        -- B5: `[g.metaAddr + 8] == 0` -> B7
        wp_erased_enter; repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 0#64) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
          (a := g.metaAddr + 8#64) (dq := .full) (bs := AsmCore.leBytes64 0#64)
          (by simp [envGet, List.getD, Option.getD_some, Val.as64])
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
        repeat wp_erased_pure; wp_erased_term
        simp only [beq_self_eq_true, ↓reduceIte]
        -- B7: `[g.metaAddr + 0] == 0` -> B9
        wp_erased_enter; repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo g.metaAddr .full (AsmCore.leBytes64 0#64) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
          (a := g.metaAddr) (dq := .full) (bs := AsmCore.leBytes64 0#64)
          (by simp [envGet, List.getD, Option.getD_some, Val.as64])
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
        repeat wp_erased_pure; wp_erased_term
        simp only [beq_self_eq_true, ↓reduceIte]
        -- B9: load `ctx.active[g.sc]` (`= 0`) -> B76
        wp_erased_enter; repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc)) .full
                 (AsmCore.leBytes64 0#64) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
          (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc))
          (dq := .full) (bs := AsmCore.leBytes64 0#64)
          (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
              Val.as64, x86V4Arch, x86V4ArchWith, hSym1]; exact hB9Addr)
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
        repeat wp_erased_pure; wp_erased_term
        simp only [beq_self_eq_true, ↓reduceIte]
        -- B76: `[m + 8] := m`, `[m + 0] := m`, `ctx.active[g.sc] := m` -> B11
        wp_erased_enter; repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 0#64) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
          (a := g.metaAddr + 8#64)
          (by simp [envGet, List.getD, Option.getD_some, Val.as64])
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, ProofLib.V4.Tactics.val_encodeLE_w64]
        repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo g.metaAddr .full (AsmCore.leBytes64 0#64) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
          (a := g.metaAddr)
          (by simp [envGet, List.getD, Option.getD_some, Val.as64])
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, ProofLib.V4.Tactics.val_encodeLE_w64]
        repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc)) .full
                 (AsmCore.leBytes64 0#64) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
          (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc))
          (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
              Val.as64, x86V4Arch, x86V4ArchWith, hSym1]; exact hB9Addr)
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, ProofLib.V4.Tactics.val_encodeLE_w64]
        wp_erased_steps; wp_erased_term
        -- B11: `rmwAtm or [m + 28] (1 <<< idx)` -> B12
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 0#32) ∗ _)) ?_
        refine nf_b11_wp (oldFreed := 0#32) (selfMask := 1#32 <<< idx) ?_
        have hOrZero : (0#32 ||| (1#32 <<< idx)) = 1#32 <<< idx := BitVec.zero_or
        rw [hOrZero]
        obtain ⟨hGroupsEq, hRingNil⟩ := sepList_metaSlot_enqueue_empty hvac hsc48 hEmpty
        have hHeadNew : activeRingHead st' g.sc = g.metaAddr := by
          unfold activeRingHead st' Pure.enqueueVacatedGroupState
          rw [List.getElem?_eq_getElem hvac.1]; dsimp only
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hScLen]), List.getElem_set_self]
          have hgetD0 : st.activeRings.getD g.sc [] = [] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hScLen, hRingNil hScLen]; rfl
          rw [hgetD0]; simp only [Option.getD_some, List.nil_append, List.head?_cons]
          refine (find_map_enqueue_metaAddr st.groups _ _ _ _ _).trans ?_
          have hfg : st.groups.find? (fun x => x.groupId == g.groupId) = some g := by
            cases hff : st.groups.find? (fun x => x.groupId == g.groupId) with
            | none => exfalso; have := List.find?_eq_none.mp hff g (List.getElem_mem hvac.1); simp at this
            | some x =>
              have hxM := List.mem_of_find?_eq_some hff
              have hxE : x.groupId = g.groupId := by have hs := List.find?_some hff; exact beq_iff_eq.mp hs
              rcases List.mem_iff_getElem.mp hxM with ⟨k, hk, rfl⟩
              have hkg : k = gPos := Classical.byContradiction fun hne => by
                have hpw := List.pairwise_iff_getElem.mp vrf.hgid_nd
                rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
                · exact hpw k gPos (by simp [hk]) (by simp [hvac.1]) hlt (by simpa [g] using hxE)
                · exact hpw gPos k (by simp [hvac.1]) (by simp [hk]) hgt (by simpa [g] using hxE.symm)
              subst k; rfl
          rw [hfg]
        dsimp only [nfPostStepStrong]
        refine X86.Entails.trans ?_ (X86.sepConj_mono_left _ (X86.sepExists_intro _ st'))
        refine X86.Entails.trans ?_ (X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left
          ⟨⟨0, rfl, by decide, nf_callPost_enqueue hvac hVa hsc48 hstride hav0 hfm0 hNotInRing hnall⟩,
           fun m hnf hng => ⟨by rwa [hFmr'], by rwa [hMetaMap']⟩⟩ X86.Entails.rfl))
        refine X86.Entails.trans ?_ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _
          (X86.pure_sepConj_intro_left ⟨hInv', x86VaBounds_enqueueVacatedGroup hVa⟩ X86.Entails.rfl)))
        have hMetaSet : sepList MetaSlot st'.groups =
            (MetaSlot { g with prevMeta := g.metaAddr, nextMeta := g.metaAddr, freedMask := 1#32 <<< idx } ∗
             sepList MetaSlot (st.groups.take gPos ++ st.groups.drop (gPos + 1))) := by
          rw [← hGroupsEq]
          have := sepList_extract MetaSlot
            (st.groups.set gPos { g with prevMeta := g.metaAddr, nextMeta := g.metaAddr, freedMask := 1#32 <<< idx })
            gPos (by simp [hvac.1])
          simpa [List.take_set_of_le (Nat.le_refl _), List.drop_set_of_lt (Nat.lt_succ_self _)] using this
        have hMClose3 : MetaSlot { g with prevMeta := g.metaAddr, nextMeta := g.metaAddr, freedMask := 1#32 <<< idx } =
            (X86.ptsTo g.metaAddr .full (AsmCore.leBytes64 g.metaAddr) ∗
             X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 g.metaAddr) ∗
             X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 (1#32 <<< idx)) ∗
             (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full g.groupAddr ∗
              X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full g.availMask ∗
              X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
                (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages))) := by
          unfold MetaSlot X86.ptsToU64 X86.ptsToU32
          have h0 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV = g.metaAddr := by simp [Pure.META_OFF_PREV]
          have h8 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT = g.metaAddr + 8#64 := rfl
          have h28 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK = g.metaAddr + 28#64 := rfl
          rw [h0, h8, h28]; sep_perm
        have hBrkEq : X86.brkOwn st'.brkStart st'.brkCur = X86.brkOwn st.brkStart st.brkCur := by
          unfold st' Pure.enqueueVacatedGroupState; rw [List.getElem?_eq_getElem hvac.1]
        have hSecEq : st'.secret = st.secret := by
          unfold st' Pure.enqueueVacatedGroupState; rw [List.getElem?_eq_getElem hvac.1]
        rw [← hCtxClose, hHeadNew, hMetaSet, hMClose3, hGrpEq', hMa', hFmr', hBrkEq, hSecEq]
        simp only [beq_self_eq_true, ↓reduceIte, X86.sepConj_emp]
        sep_perm
      · -- Non-empty ring (`B5 -> B7 -> B9 -> B10 -> B11`)
        obtain ⟨tail, FmR, hMetaO, hMetaC⟩ := sepList_metaSlot_enqueue_nonempty hvac hsc48 hav0 hfm0 hEmpty hIsHead
        let hd := activeRingHead st g.sc
        rw [hMetaO]
        -- B5: `[g.metaAddr + 8] == 0` -> B7
        wp_erased_enter; repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 0#64) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
          (a := g.metaAddr + 8#64) (dq := .full) (bs := AsmCore.leBytes64 0#64)
          (by simp [envGet, List.getD, Option.getD_some, Val.as64])
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
        repeat wp_erased_pure; wp_erased_term
        simp only [beq_self_eq_true, ↓reduceIte]
        -- B7: `[g.metaAddr + 0] == 0` -> B9
        wp_erased_enter; repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo g.metaAddr .full (AsmCore.leBytes64 0#64) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
          (a := g.metaAddr) (dq := .full) (bs := AsmCore.leBytes64 0#64)
          (by simp [envGet, List.getD, Option.getD_some, Val.as64])
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
        repeat wp_erased_pure; wp_erased_term
        simp only [beq_self_eq_true, ↓reduceIte]
        -- B9: load `ctx.active[g.sc]` (`= hd ≠ 0`) -> B10
        wp_erased_enter; repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc)) .full
                 (AsmCore.leBytes64 hd) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
          (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc))
          (dq := .full) (bs := AsmCore.leBytes64 hd)
          (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
              Val.as64, x86V4Arch, x86V4ArchWith, hSym1]; exact hB9Addr)
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
        repeat wp_erased_pure; wp_erased_term
        have hHdNe : (hd == 0#64) = false := beq_false_of_ne hEmpty
        simp only [hHdNe, Bool.false_eq_true, ↓reduceIte]
        -- B10: link `g` between `tail` and `hd` -> B11
        wp_erased_enter; repeat wp_erased_pure
        -- `[g + 8] := hd`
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
        -- `[g + 0] := tail`
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo g.metaAddr .full (AsmCore.leBytes64 0#64) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
          (a := g.metaAddr)
          (by simp [envGet, List.getD, Option.getD_some, Val.as64])
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, ProofLib.V4.Tactics.val_encodeLE_w64]
        repeat wp_erased_pure
        -- `[tail + 8] := g`
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (tail + 8#64) .full (AsmCore.leBytes64 hd) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
          (a := tail + 8#64)
          (by simp [envGet, List.getD, Option.getD_some, Val.as64])
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, ProofLib.V4.Tactics.val_encodeLE_w64]
        repeat wp_erased_pure
        -- `hd' := [g + 8]` (`= hd`)
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 hd) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
          (a := g.metaAddr + 8#64) (dq := .full) (bs := AsmCore.leBytes64 hd)
          (by simp [envGet, List.getD, Option.getD_some, Val.as64])
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
        repeat wp_erased_pure
        -- `[hd + 0] := g`
        change (X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 hd) ∗ _) ⊢ _
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo hd .full (AsmCore.leBytes64 tail) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
          (a := hd)
          (by simp [envGet, List.getD, Option.getD_some, Val.as64])
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, ProofLib.V4.Tactics.val_encodeLE_w64]
        wp_erased_steps; wp_erased_term
        -- B11: `rmwAtm or [g + 28] (1 <<< idx)` -> B12
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 0#32) ∗ _)) ?_
        refine nf_b11_wp (oldFreed := 0#32) (selfMask := 1#32 <<< idx) ?_
        have hOrZero : (0#32 ||| (1#32 <<< idx)) = 1#32 <<< idx := BitVec.zero_or
        rw [hOrZero]
        have hHeadPres : activeRingHead st' g.sc = hd := by
          unfold activeRingHead hd st' Pure.enqueueVacatedGroupState
          rw [List.getElem?_eq_getElem hvac.1]; dsimp only
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hScLen]), List.getElem_set_self]
          simp only [Option.getD_some]
          cases hR : st.activeRings.getD g.sc [] with
          | nil =>
            exfalso; apply hEmpty; unfold activeRingHead; rw [hR]; rfl
          | cons a l =>
            simp only [List.cons_append, List.head?_cons]
            refine (find_map_enqueue_metaAddr st.groups _ _ _ _ _).trans ?_
            unfold activeRingHead; rw [hR]; rfl
        dsimp only [nfPostStepStrong]
        refine X86.Entails.trans ?_ (X86.sepConj_mono_left _ (X86.sepExists_intro _ st'))
        refine X86.Entails.trans ?_ (X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left
          ⟨⟨0, rfl, by decide, nf_callPost_enqueue hvac hVa hsc48 hstride hav0 hfm0 hNotInRing hnall⟩,
           fun m hnf hng => ⟨by rwa [hFmr'], by rwa [hMetaMap']⟩⟩ X86.Entails.rfl))
        refine X86.Entails.trans ?_ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _
          (X86.pure_sepConj_intro_left ⟨hInv', x86VaBounds_enqueueVacatedGroup hVa⟩ X86.Entails.rfl)))
        have hBrkEq : X86.brkOwn st'.brkStart st'.brkCur = X86.brkOwn st.brkStart st.brkCur := by
          unfold st' Pure.enqueueVacatedGroupState; rw [List.getElem?_eq_getElem hvac.1]
        have hSecEq : st'.secret = st.secret := by
          unfold st' Pure.enqueueVacatedGroupState; rw [List.getElem?_eq_getElem hvac.1]
        rw [← hCtxClose, hHeadPres, ← hMetaC, hGrpEq', hMa', hFmr', hBrkEq, hSecEq]
        simp only [beq_self_eq_true, ↓reduceIte, X86.sepConj_emp]
        sep_perm
  · have hOrNe : (g.freedMask ||| g.availMask != 0#32) = true := bne_iff_ne.mpr hOr0
    simp only [hOrNe, ↓reduceIte]
    have hOrComm : (g.availMask ||| g.freedMask) ≠ 0#32 := by rw [BitVec.or_comm]; exact hOr0
    exact hMarkB11 (vrf.hmask_ne0_in_ring hsc48 hOrComm)

/-! ## 4. Nested-Group Recursive Unwind Path (`B47..B74 -> call 5 10 -> B89`) -/

/-- Focus the 4-byte IB header `[gAddr - 4 .. gAddr)` (`[0, (pidx % 32) | 0xc0] ++ leBytes16 off16`)
    from `nestedSlotPrefixSep (pg.slotAddr pidx) pidx (pidx * (pg.stride / 16)) poff` without
    losing ownership of the rest of the prefix. -/
private theorem nestedSlotPrefixSep_focus_hdr (pg : Pure.GroupDesc) (pidx poff : Nat) :
    let p := pg.slotAddr pidx + BitVec.ofNat 64 (Pure.UNIT * poff)
    let off16 := pidx * (pg.stride / 16) + poff
    let b3 := BitVec.ofNat 8 (pidx % 32) ||| 0xc0#8
    ∃ Fp : X86.SepProp,
      nestedSlotPrefixSep (pg.slotAddr pidx) pidx (pidx * (pg.stride / 16)) poff =
        (X86.ptsTo (p - 4#64) .full [0#8] ∗
         X86.ptsTo (p - 3#64) .full [b3] ∗
         X86.ptsTo (p - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 off16)) ∗ Fp) := by
  intro p off16 b3
  have hHdrSplit :
      X86.ptsTo (p - 4#64) .full ([0#8, b3] ++ AsmCore.leBytes16 (BitVec.ofNat 16 off16)) =
        (X86.ptsTo (p - 4#64) .full [0#8] ∗
         X86.ptsTo (p - 3#64) .full [b3] ∗
         X86.ptsTo (p - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 off16))) := by
    have hL : ([0#8, b3] ++ AsmCore.leBytes16 (BitVec.ofNat 16 off16)) =
        ([0#8] ++ [b3]) ++ AsmCore.leBytes16 (BitVec.ofNat 16 off16) := rfl
    rw [hL, X86.ptsTo_append (by simp), X86.ptsTo_append (by simp)]
    have ha1 : (p - 4#64) + BitVec.ofNat 64 ([0#8] : List (BitVec 8)).length = p - 3#64 := by
      simp only [List.length_singleton]; bv_omega
    have ha2 : (p - 4#64) + BitVec.ofNat 64 ([0#8] ++ [b3] : List (BitVec 8)).length = p - 2#64 := by
      simp only [List.length_append, List.length_singleton]; bv_omega
    rw [ha1, ha2]; sep_perm
  unfold nestedSlotPrefixSep
  by_cases h0 : poff = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte]
    have hp0 : pg.slotAddr pidx + BitVec.ofNat 64 (Pure.UNIT * 0) = pg.slotAddr pidx := by simp [Pure.UNIT]
    refine ⟨X86.emp, ?_⟩
    rw [X86.sepConj_emp]
    simpa [p, hp0, off16, b3] using hHdrSplit
  · have hne : (poff == 0) = false := beq_false_of_ne h0
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    refine ⟨X86.ptsTo (pg.slotAddr pidx - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 poff)) ∗
            X86.ptsToUninit (pg.slotAddr pidx) (Pure.UNIT * poff - 4), ?_⟩
    dsimp only [p, off16, b3] at hHdrSplit ⊢
    rw [hHdrSplit]; sep_perm

private theorem slotAt_with_metaAddr (g : Pure.GroupDesc) (m : BitVec 64) (j : Nat)
    (s : Pure.SlotStatus) : SlotAt { g with metaAddr := m } j s = SlotAt g j s := by
  have hStr : ({ g with metaAddr := m } : Pure.GroupDesc).stride = g.stride := rfl
  have hSA : ({ g with metaAddr := m } : Pure.GroupDesc).slotAddr j = g.slotAddr j := by
    unfold Pure.GroupDesc.slotAddr; rw [hStr]
  have hSE : ({ g with metaAddr := m } : Pure.GroupDesc).slotEndAddr j = g.slotEndAddr j := by
    unfold Pure.GroupDesc.slotEndAddr; rw [hStr]
  cases s <;> unfold SlotAt <;> dsimp only <;> rw [hStr, hSA, hSE]

private theorem slotAt_with_slots (g : Pure.GroupDesc) (sls : List Pure.SlotStatus) (j : Nat)
    (s : Pure.SlotStatus) : SlotAt { g with slots := sls } j s = SlotAt g j s := by
  have hStr : ({ g with slots := sls } : Pure.GroupDesc).stride = g.stride := rfl
  have hSA : ({ g with slots := sls } : Pure.GroupDesc).slotAddr j = g.slotAddr j := by
    unfold Pure.GroupDesc.slotAddr; rw [hStr]
  have hSE : ({ g with slots := sls } : Pure.GroupDesc).slotEndAddr j = g.slotEndAddr j := by
    unfold Pure.GroupDesc.slotEndAddr; rw [hStr]
  cases s <;> unfold SlotAt <;> dsimp only <;> rw [hStr, hSA, hSE]

set_option maxRecDepth 2048 in
/-- `B74 -> call 5 10 [pg.metaAddr, pidx, ...] -> B89 -> B12`:
    tiny 5-atom leaf handling the recursive nested-group collapse and `free_meta` push. -/
private theorem nf_b74_nested_call_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {physAvail slotsAvail : Nat}
    {st0 st1 : Pure.MallocngState} {gPos0 pPos' pidx poff : Nat}
    {g gM pg : Pure.GroupDesc} {v1 v4 v5 : Val} {FpgRest F : X86.SepProp}
    (hSym6 : envCtx.symAddr 6 = pl.atomAddr malloc_contextAtomId + 16#64)
    (hgPos0 : gPos0 < st0.groups.length) (hgEq : g = st0.groups[gPos0]'hgPos0)
    (hvac1 : Pure.VacatedSlotState st1 pPos' pidx)
    (hGmMeta : gM.metaAddr = g.metaAddr)
    (hGmGrp : gM.groupAddr = g.groupAddr)
    (hGMap0 : g.mapPages = 0)
    (hGAllFree : ∀ (j : Nat) (hj : j < g.slots.length), ∃ h3, g.slots[j]'hj = .free h3)
    (hGSlotsLen : g.slots.length = g.lastIdx + 1)
    (hGStride4 : 4 ≤ g.stride)
    (hGNestedFit : 12 + (g.lastIdx + 1) * g.stride ≤ g.nestedBytes)
    (hGNested64 : g.nestedBytes ≤ 2 ^ 64)
    (hGAddr : g.groupAddr = pg.slotAddr pidx + BitVec.ofNat 64 (Pure.UNIT * poff))
    (hPidx32 : pidx < 32)
    (hPFit : 16 * poff + g.nestedBytes + 4 ≤ pg.stride)
    (hPStride64 : pg.stride ≤ 2 ^ 64)
    (hGNotFmr : g.metaAddr ∉ st1.freeMetaRing)
    (hGNotGrps : g.metaAddr ∉ st1.groups.map Pure.GroupDesc.metaAddr)
    (hGMa : ∃ ma ∈ st1.metaAreas, ∃ k < ma.carvedSlots,
      g.metaAddr = ma.base + BitVec.ofNat 64 (24 + 40 * k))
    (hGNe0 : g.metaAddr ≠ 0#64)
    (hSt0Rel : NfNestedSt0Rel st0 st1 g)
    (hRepack :
      (SlotAt pg pidx (.free (some (nestedCollapsedHdr3 pg pidx poff))) ∗ FpgRest) ⊢
        VacatedHeapInv x86VmResources vg pl physAvail slotsAvail st1 pPos' pidx)
    (hRecCall : x86V4Arch.hasCall envCtx 5 ccSysv6Ret2
      { cc := ccSysv6Ret2
        pre := fun args =>
          |==> (match args with
          | .int .w64 aMeta :: .int .w64 aIdx :: _ =>
            ⌜aMeta = pg.metaAddr ∧ aIdx = BitVec.ofNat 64 pidx⌝ ∗
            VacatedHeapInv x86VmResources vg pl physAvail slotsAvail st1 pPos' pidx
          | _ => ⌜False⌝)
        post := fun _ rets => nfPostStepStrong vg pl physAvail slotsAvail st1 pPos' hvac1.1 rets }) :
    (MetaSlot gM ∗
     GroupAt x86VmResources vg g ∗
     SlotAt pg pidx (.nestedGroup g.groupId g.nestedBytes poff) ∗
     FpgRest ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab
        (fun rets => |==> (nfPostStepStrong vg pl physAvail slotsAvail st0 gPos0 hgPos0 rets ∗ F))
        (fun rets => |==> (nfPostStepStrong vg pl physAvail slotsAvail st0 gPos0 hgPos0 rets ∗ F))
        onExit 74
        [.int .w64 g.groupAddr, v1, .int .w64 g.metaAddr, .int .w64 pg.metaAddr, v4, v5] := by
  have vrf1 := extract_vacatedRingFacts hvac1
  have hGmOpen : MetaSlot gM =
      (X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
       (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full gM.prevMeta ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full gM.nextMeta ∗
        X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full gM.availMask ∗
        X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full gM.freedMask ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
          (Pure.packMetaFlags gM.lastIdx gM.freeable gM.sc gM.mapPages))) := by
    unfold MetaSlot X86.ptsToU64 X86.ptsToU32
    rw [hGmMeta, hGmGrp]
    have h16 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM = g.metaAddr + 16#64 := rfl
    rw [h16]; sep_perm
  obtain ⟨Fpref, hPrefOpen⟩ := nestedSlotPrefixSep_focus_hdr pg pidx poff
  have hSlotHdr3 : ∃ FslRest : X86.SepProp,
      SlotAt pg pidx (.nestedGroup g.groupId g.nestedBytes poff) =
        (X86.ptsTo (g.groupAddr - 3#64) .full [BitVec.ofNat 8 (pidx % 32) ||| 0xc0#8] ∗ FslRest) := by
    refine ⟨X86.ptsTo (g.groupAddr - 4#64) .full [0#8] ∗
      X86.ptsTo (g.groupAddr - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 (pidx * (pg.stride / 16) + poff))) ∗
      Fpref ∗
      activeSlotSuffixSep (pg.slotAddr pidx + BitVec.ofNat 64 (Pure.UNIT * poff + g.nestedBytes))
        (pg.slotEndAddr pidx) ((pg.stride - Pure.IB) - (Pure.UNIT * poff + g.nestedBytes)), ?_⟩
    unfold SlotAt; dsimp only; rw [hPrefOpen, ← hGAddr]; sep_perm
  obtain ⟨FslRest, hSlotOpen3⟩ := hSlotHdr3
  have hGrpGOpen : GroupAt x86VmResources vg g =
      (X86.ptsTo g.groupAddr .full (AsmCore.leBytes64 g.metaAddr) ∗
       (GroupActiveIdxAt g ∗
        X86.ptsToUninit (g.groupAddr + 9#64) 3 ∗
        sepList (fun p : Pure.SlotStatus × Nat => SlotAt g p.2 p.1) g.slots.zipIdx ∗
        (if 12 + (g.lastIdx + 1) * g.stride < g.nestedBytes then
          X86.ptsToU8 (g.slotEndAddr g.lastIdx) .full 0#8 ∗
          X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + (g.lastIdx + 1) * g.stride))
            (g.nestedBytes - (13 + (g.lastIdx + 1) * g.stride))
         else X86.emp))) := by
    unfold GroupAt X86.ptsToU64; dsimp only; simp only [show ¬(0 < g.mapPages) by omega, ↓reduceIte]
  rw [hGmOpen, hGrpGOpen, hSlotOpen3]
  wp_erased_enter_l2; repeat wp_erased_pure1
  -- Load `g.groupAddr := [g.metaAddr + 16]`
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := g.metaAddr + 16#64) (dq := .full) (bs := AsmCore.leBytes64 g.groupAddr)
    rfl (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  repeat wp_erased_pure1
  -- Load `[g.groupAddr - 3]` (`= (pidx % 32) | 0xc0`)
  change (X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗ _) ⊢ _
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.groupAddr - 3#64) .full [BitVec.ofNat 8 (pidx % 32) ||| 0xc0#8] ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
    (a := g.groupAddr - 3#64) (dq := .full) (bs := [BitVec.ofNat 8 (pidx % 32) ||| 0xc0#8])
    (by change g.groupAddr + 0xfffffffffffffffd#64 = g.groupAddr - 3#64; bv_omega)
    (by simp [MemW.bytes]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
  repeat wp_erased_pure1
  -- Store `[g.groupAddr + 0] := 0#64`
  change (X86.ptsTo (g.groupAddr - 3#64) .full [BitVec.ofNat 8 (pidx % 32) ||| 0xc0#8] ∗ _) ⊢ _
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo g.groupAddr .full (AsmCore.leBytes64 g.metaAddr) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
    (a := g.groupAddr)
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [envGet, List.getD, List.getElem?_cons_zero, 
    Option.getD_some, ProofLib.V4.Tactics.val_encodeLE_w64]
  change (X86.ptsTo g.groupAddr .full (AsmCore.leBytes64 0#64) ∗ _) ⊢ _
  repeat wp_erased_pure1
  -- Collapse `GroupAt g` (`metaAddr = 0`) + `SlotAt pg pidx (.nestedGroup ...)` into `.free`
  have hPidxMask : BitVec.zeroExtend 32 (BitVec.ofNat 8 (pidx % 32) ||| 0xc0#8) &&& 31#32 =
      BitVec.ofNat 32 pidx := by
    have hAll : ∀ i : Fin 32,
        BitVec.zeroExtend 32 (BitVec.ofNat 8 (i.1 % 32) ||| 0xc0#8) &&& 31#32 = BitVec.ofNat 32 i.1 := by decide
    exact hAll ⟨pidx, hPidx32⟩
  have hPidxZ64 : BitVec.zeroExtend 64 (BitVec.ofNat 32 pidx) = BitVec.ofNat 64 pidx := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  let g0 : Pure.GroupDesc := { g with metaAddr := 0#64 }
  have hEqG0 : GroupAt x86VmResources vg g0 =
      (X86.ptsTo g.groupAddr .full (AsmCore.leBytes64 0#64) ∗
       (GroupActiveIdxAt g ∗
        X86.ptsToUninit (g.groupAddr + 9#64) 3 ∗
        sepList (fun p : Pure.SlotStatus × Nat => SlotAt g p.2 p.1) g.slots.zipIdx ∗
        (if 12 + (g.lastIdx + 1) * g.stride < g.nestedBytes then
          X86.ptsToU8 (g.slotEndAddr g.lastIdx) .full 0#8 ∗
          X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + (g.lastIdx + 1) * g.stride))
            (g.nestedBytes - (13 + (g.lastIdx + 1) * g.stride))
         else X86.emp))) := by
    have hStr : g0.stride = g.stride := rfl
    have hSE : g0.slotEndAddr g.lastIdx = g.slotEndAddr g.lastIdx := by
      unfold Pure.GroupDesc.slotEndAddr; rw [hStr]
    unfold GroupAt X86.ptsToU64; dsimp only [g0]
    simp only [show ¬(0 < g.mapPages) by omega, ↓reduceIte]
    have hFn : (fun p : Pure.SlotStatus × Nat => SlotAt { g with metaAddr := 0#64 } p.2 p.1) =
        (fun p : Pure.SlotStatus × Nat => SlotAt g p.2 p.1) :=
      funext fun p => slotAt_with_metaAddr g 0#64 p.2 p.1
    rw [hFn]
    have hStr' : ({ g with metaAddr := 0#64 } : Pure.GroupDesc).stride = g.stride := rfl
    have hSE' : ({ g with metaAddr := 0#64 } : Pure.GroupDesc).slotEndAddr g.lastIdx = g.slotEndAddr g.lastIdx := hSE
    rw [hStr', hSE']
    rfl
  have hCollapseG :
      GroupAt x86VmResources vg g0 ⊢ |==> X86.ptsToUninit g.groupAddr g.nestedBytes :=
    collapseAllFreeNestedGroup_sep g0 hGMap0 hGNestedFit hGStride4 hGNested64 hGSlotsLen hGAllFree
  have hCollapseSlot :
      (SlotAt pg pidx (.nestedGroup g.groupId g.nestedBytes poff) ∗
       X86.ptsToUninit g.groupAddr g.nestedBytes) ⊢
      |==> SlotAt pg pidx (.free (some (nestedCollapsedHdr3 pg pidx poff))) := by
    rw [hGAddr]
    exact nestedSlot_collapse_to_free pg pidx g.groupId g.nestedBytes poff hPFit hPStride64
  -- Invoke recursive `call 5 10 [pg.metaAddr, pidx, ...]` via `wpOps_call_erased_rule`
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit hRecCall
    (F := MetaSlot gM ∗ F) ?_ ?_
  · change _ ⊢ (_ ∗ _)
    conv =>
      arg 2; arg 1
      simp only [envGetList, envGet, List.map, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, evalCorePureOp, evalBinOp, W.bits,
        hPidxMask, hPidxZ64]
    refine X86.Entails.trans (by
      rw [hEqG0, hSlotOpen3, hGmOpen]; sep_perm :
      _ ⊢ ((GroupAt x86VmResources vg g0 ∗
            (SlotAt pg pidx (.nestedGroup g.groupId g.nestedBytes poff) ∗ FpgRest)) ∗
           (MetaSlot gM ∗ F))) ?_
    refine X86.sepConj_mono_left _ ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hCollapseG) ?_
    refine X86.Entails.trans (X86.bupd_frame_r _ _) ?_
    refine X86.Entails.trans (X86.bupd_mono ?_) (X86.bupd_idemp _)
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((SlotAt pg pidx (.nestedGroup g.groupId g.nestedBytes poff) ∗
            X86.ptsToUninit g.groupAddr g.nestedBytes) ∗ FpgRest)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hCollapseSlot) ?_
    refine X86.Entails.trans (X86.bupd_frame_r _ _) ?_
    refine X86.bupd_mono ?_
    refine X86.Entails.trans hRepack ?_
    exact X86.pure_sepConj_intro_left (by simp) X86.Entails.rfl
  · intro retsR
    rcases retsR with _ | ⟨r0, _ | ⟨r1, _ | _⟩⟩
    · exact X86.Entails.trans (X86.sepConj_mono_left _ (by simp [nfPostStepStrong]; exact X86.Entails.rfl))
        (X86.pure_sepConj_elim_left False.elim)
    · exact X86.Entails.trans (X86.sepConj_mono_left _ (by simp [nfPostStepStrong]; exact X86.Entails.rfl))
        (X86.pure_sepConj_elim_left False.elim)
    · cases r0 with
      | int w0 miBase =>
        cases w0 with
        | w64 =>
          cases r1 with
          | int w1 miLen =>
            cases w1 with
            | w64 =>
              refine ProofLib.V4.Tactics.wpOps_nil_erased ?_
              simp only [wpTerm, envGetList, envGet, List.getD]
              dsimp only [nfPostStepStrong]
              change (_ ∗ _) ⊢ _
              rw [X86.sepExists_sepConj_left]
              refine X86.sepExists_elim fun st2 => ?_
              rw [X86.sepConj_assoc]
              refine X86.pure_sepConj_elim_left fun ⟨⟨unmapPages, hMiEq, hMiLt, hCall2⟩, hFresh2⟩ => ?_
              rw [X86.sepConj_assoc, X86.sepConj_assoc]
              refine X86.pure_sepConj_elim_left fun ⟨hInv2, hVa2⟩ => ?_
              have ⟨hGNotFmr2, hGNotGrps2⟩ := hFresh2 g.metaAddr hGNotFmr hGNotGrps
              have hInit2 : st2.initDone = 1 := by
                have hInit1 : st1.initDone = 1 := vrf1.hinit1
                by_cases h0 : st2.initDone = 0
                · exfalso
                  have hMaNil := (hInv2.2.2.2.2.2.2.2.2.1 h0).2.2.2.2.1
                  rw [hCall2.metaAreas_eq] at hMaNil
                  obtain ⟨ma', hma'M, _⟩ := hGMa
                  rw [hMaNil] at hma'M; simp at hma'M
                · have := hInv2.1; omega
              have hGMa2 : ∃ ma ∈ st2.metaAreas, ∃ k < ma.carvedSlots,
                  g.metaAddr = ma.base + BitVec.ofNat 64 (24 + 40 * k) := by
                rw [hCall2.metaAreas_eq]; exact hGMa
              have hPushInv := Pure.pushFreeMeta_inv hInv2 hInit2 hGNe0 hGMa2 hGNotFmr2 hGNotGrps2
              have hNz2 : ∀ m ∈ st2.freeMetaRing, m ≠ 0#64 :=
                fun m hm => (hInv2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m hm).1
              rw [← hGmMeta]
              refine X86.Entails.trans (by sep_perm :
                _ ⊢ (MetaSlot gM ∗
                     AllocCtx (pl.atomAddr malloc_contextAtomId) st2 ∗
                     FreeMetaRingSep st2.freeMetaRing ∗ _)) ?_
              refine nf_b89_free_meta_wp hSym6 hNz2 ?_
              rw [hGmMeta]
              let st3 := Pure.pushFreeMetaState st2 g.metaAddr
              dsimp only [nfPostStepStrong]
              refine X86.Entails.trans ?_ (X86.sepConj_mono_left _ (X86.sepExists_intro _ st3))
              refine X86.Entails.trans ?_ (X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left
                ⟨⟨unmapPages, hMiEq, hMiLt,
                  nf_callPost_nested hgPos0 hgEq hvac1.1 hPushInv.1 (x86VaBounds_pushFreeMeta hVa2)
                    hGMap0 hSt0Rel hCall2⟩,
                 fun m hnf0 hng0 => by
                   have ⟨hnf1, hng1, hneG⟩ := hSt0Rel.fresh m hnf0 hng0
                   have ⟨hnf2, hng2⟩ := hFresh2 m hnf1 hng1
                   refine ⟨?_, by dsimp only [st3, Pure.pushFreeMetaState]; exact hng2⟩
                   dsimp only [st3, Pure.pushFreeMetaState]
                   cases hR2 : st2.freeMetaRing with
                   | nil => simpa using hneG
                   | cons a l =>
                     rw [hR2] at hnf2
                     simp only [List.mem_append, List.mem_singleton, not_or]
                     exact ⟨hnf2, hneG⟩⟩ X86.Entails.rfl))
              refine X86.Entails.trans ?_ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _
                (X86.pure_sepConj_intro_left ⟨hPushInv.1, x86VaBounds_pushFreeMeta hVa2⟩ X86.Entails.rfl)))
              have hGrps3 : st3.groups = st2.groups := rfl
              have hMa3 : st3.metaAreas = st2.metaAreas := rfl
              have hSec3 : st3.secret = st2.secret := rfl
              have hBrk3 : X86.brkOwn st3.brkStart st3.brkCur = X86.brkOwn st2.brkStart st2.brkCur := rfl
              rw [hGrps3, hMa3, hSec3, hBrk3]; sep_perm
            | _ => exact X86.Entails.trans (X86.sepConj_mono_left _ (by simp [nfPostStepStrong]; exact X86.Entails.rfl))
                    (X86.pure_sepConj_elim_left False.elim)
          | _ => exact X86.Entails.trans (X86.sepConj_mono_left _ (by simp [nfPostStepStrong]; exact X86.Entails.rfl))
                  (X86.pure_sepConj_elim_left False.elim)
        | _ => exact X86.Entails.trans (X86.sepConj_mono_left _ (by simp [nfPostStepStrong]; exact X86.Entails.rfl))
                (X86.pure_sepConj_elim_left False.elim)
      | _ => exact X86.Entails.trans (X86.sepConj_mono_left _ (by simp [nfPostStepStrong]; exact X86.Entails.rfl))
              (X86.pure_sepConj_elim_left False.elim)
    · exact X86.Entails.trans (X86.sepConj_mono_left _ (by simp [nfPostStepStrong]; exact X86.Entails.rfl))
        (X86.pure_sepConj_elim_left False.elim)

set_option maxHeartbeats 600000 in
set_option maxRecDepth 2048 in
/-- `B47..B74 -> call 5 10 [pg.metaAddr, pidx, ...] -> B89 -> B12`:
    walks inlined `get_meta(g.groupAddr)` on the parent slot `(pg, pidx, poff)`, zeroes
    `g->meta` (`[g.groupAddr + 0] := 0`), collapses the all-free nested group `g` into
    `SlotAt pg pidx (.free (some (nestedCollapsedHdr3 pg pidx poff)))`, recursively invokes
    `nontrivial_free(pg.metaAddr, pidx)` via `hRecCall`, and pushes `g.metaAddr` onto
    `freeMetaRing` in `B89`. -/
private theorem nf_b47_nested_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {physAvail slotsAvail : Nat}
    {st0 st1 : Pure.MallocngState} {gPos0 pPos' pidx poff : Nat}
    {g gM pg : Pure.GroupDesc} {v3 : Val} {F : X86.SepProp}
    (hSym1 : envCtx.symAddr 1 = pl.atomAddr malloc_contextAtomId)
    (hSym2 : envCtx.symAddr 2 = pl.atomAddr malloc_size_classesAtomId)
    (hSym6 : envCtx.symAddr 6 = pl.atomAddr malloc_contextAtomId + 16#64)
    (hgPos0 : gPos0 < st0.groups.length) (hgEq : g = st0.groups[gPos0]'hgPos0)
    (hvac1 : Pure.VacatedSlotState st1 pPos' pidx)
    (hVa1 : X86VaBounds st1)
    (hGmMeta : gM.metaAddr = g.metaAddr)
    (hGmGrp : gM.groupAddr = g.groupAddr)
    (hGMap0 : g.mapPages = 0)
    (hGAlign16 : g.groupAddr.toNat % 16 = 0)
    (hGAllFree : ∀ (j : Nat) (hj : j < g.slots.length), ∃ h3, g.slots[j]'hj = .free h3)
    (_hGLast32 : g.lastIdx < 32)
    (hGSlotsLen : g.slots.length = g.lastIdx + 1)
    (hGStride4 : 4 ≤ g.stride)
    (hGNestedFit : 12 + (g.lastIdx + 1) * g.stride ≤ g.nestedBytes)
    (hGNested64 : g.nestedBytes ≤ 2 ^ 64)
    (hGAddr : g.groupAddr = pg.slotAddr pidx + BitVec.ofNat 64 (Pure.UNIT * poff))
    (hpidx_lt : pidx < pg.slots.length)
    (hPgEq : st1.groups[pPos']'hvac1.1 =
      { pg with slots := pg.slots.set pidx (.free (some (nestedCollapsedHdr3 pg pidx poff))) })
    (hPgSl : pg.slots[pidx]'hpidx_lt = .nestedGroup g.groupId g.nestedBytes poff)
    (hPgSc48 : pg.sc < 48)
    (hPoff255 : poff ≤ 255)
    (hPFit : 16 * poff + g.nestedBytes + 4 ≤ pg.stride)
    (hPStride64 : pg.stride ≤ 2 ^ 64)
    (hGNotFmr : g.metaAddr ∉ st1.freeMetaRing)
    (hGNotGrps : g.metaAddr ∉ st1.groups.map Pure.GroupDesc.metaAddr)
    (hGMa : ∃ ma ∈ st1.metaAreas, ∃ k < ma.carvedSlots,
      g.metaAddr = ma.base + BitVec.ofNat 64 (24 + 40 * k))
    (hGNe0 : g.metaAddr ≠ 0#64)
    (hSt0Rel : NfNestedSt0Rel st0 st1 g)
    (hRecCall : x86V4Arch.hasCall envCtx 5 ccSysv6Ret2
      { cc := ccSysv6Ret2
        pre := fun args =>
          |==> (match args with
          | .int .w64 aMeta :: .int .w64 aIdx :: _ =>
            ⌜aMeta = pg.metaAddr ∧ aIdx = BitVec.ofNat 64 pidx⌝ ∗
            VacatedHeapInv x86VmResources vg pl physAvail slotsAvail st1 pPos' pidx
          | _ => ⌜False⌝)
        post := fun _ rets => nfPostStepStrong vg pl physAvail slotsAvail st1 pPos' hvac1.1 rets }) :
    (RODataAtomLoaded malloc_size_classesAtom pl ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st1 ∗
     MetaSlot gM ∗
     GroupAt x86VmResources vg g ∗
     sepList MetaSlot st1.groups ∗
     GroupAt x86VmResources vg pg ∗
     sepList (GroupAt x86VmResources vg) (st1.groups.take pPos' ++ st1.groups.drop (pPos' + 1)) ∗
     sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
     FreeMetaRingSep st1.freeMetaRing ∗
     X86.brkOwn st1.brkStart st1.brkCur ∗
     SlabPool x86VmResources vg physAvail slotsAvail ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab
        (fun rets => |==> (nfPostStepStrong vg pl physAvail slotsAvail st0 gPos0 hgPos0 rets ∗ F))
        (fun rets => |==> (nfPostStepStrong vg pl physAvail slotsAvail st0 gPos0 hgPos0 rets ∗ F))
        onExit 47 [.int .w64 g.metaAddr, v3] := by
  have vrf1 := extract_vacatedRingFacts hvac1
  have hPgMetaEq : (st1.groups[pPos']'hvac1.1).metaAddr = pg.metaAddr := by rw [hPgEq]
  have hPgGrpEq : (st1.groups[pPos']'hvac1.1).groupAddr = pg.groupAddr := by rw [hPgEq]
  have hPgLast32 : pg.lastIdx < 32 := by have := vrf1.hlast32; rw [hPgEq] at this; exact this
  have hPidxLe : pidx ≤ pg.lastIdx := by have := vrf1.hidx_le; rw [hPgEq] at this; exact this
  have hPidx32 : pidx < 32 := by omega
  have hPgAvF : pg.availMask.getLsbD pidx = false := by have := vrf1.hav_false; rw [hPgEq] at this; exact this
  have hPgFmF : pg.freedMask.getLsbD pidx = false := by have := vrf1.hfm_false; rw [hPgEq] at this; exact this
  have hPgSlLen : pg.slots.length = pg.lastIdx + 1 := by
    have := vrf1.hslots_len; rw [hPgEq] at this; simpa using this
  -- Extract `pg`'s GroupWf / MetaArea / stride facts from `hvac1`
  have hPgFacts :
      (∃ ma ∈ st1.metaAreas, ∃ k < ma.carvedSlots, pg.metaAddr = ma.base + BitVec.ofNat 64 (24 + 40 * k) ∧
        ma.base.toNat % 4096 = 0 ∧ ma.carvedSlots ≤ Pure.META_AREA_NSLOTS) ∧
      pg.stride % 16 = 0 ∧
      (0 < pg.mapPages → pg.mapPages * 4096 ≤ Pure.PURE_USER_VA_LIMIT ∧ 16 + (pg.lastIdx + 1) * pg.stride ≤ pg.mapPages * 4096) ∧
      (pg.lastIdx = 0 → 0 < pg.mapPages → 28 ≤ pg.sc ∨ (pg.sc = 27 ∧ pg.mapPages = 1)) ∧
      ((pg.lastIdx + 1) * pg.stride ≤ 0xfffff ∨ pg.lastIdx = 0) := by
    obtain ⟨hp1, _, _, req1, off1, _, hinv1⟩ := hvac1
    let pg1 := st1.groups[pPos']'hp1
    let pgw : Pure.GroupDesc := { pg1 with slots := pg1.slots.set pidx (.userAlloc st1.nextAllocId req1 off1) }
    have hwd : Pure.withDummyUserAlloc st1 pPos' pidx req1 off1 =
        { st1 with groups := st1.groups.set pPos' pgw, nextAllocId := st1.nextAllocId + 1 } := by
      simp [Pure.withDummyUserAlloc, hp1, pg1, pgw]
    rw [hwd] at hinv1
    have h21 := hinv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h27 := hinv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h32c := hinv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hmem : pgw ∈ st1.groups.set pPos' pgw := List.mem_of_getElem (i := pPos') (h := by simp [hp1]) (by simp)
    have hwf := h27 pgw hmem
    obtain ⟨_, _, ⟨ma, hma, k, hk, hmaEq⟩, _, _, _, _, _, _, _, _, hmpPos, _, _, hlimF, _⟩ := hwf
    have hmaInv := h21 ma hma
    have hsc_or : pg.sc < 48 ∨ 0 < pg.mapPages := Or.inl hPgSc48
    have hStrEq : pgw.stride = pg.stride := by dsimp only [pgw, pg1]; rw [hPgEq]; rfl
    have hSng := h32c pgw hmem
    refine ⟨⟨ma, hma, k, hk, ?_, hmaInv.2.1, hmaInv.2.2.2.2⟩, ?_, ?_, ?_, ?_⟩
    · dsimp only [pgw, pg1] at hmaEq; rw [hPgEq] at hmaEq; exact hmaEq
    · exact Pure.groupStride_mod16 hsc_or
    · intro hpos
      have hmp := hmpPos (by dsimp only [pgw, pg1]; rw [hPgEq]; exact hpos)
      have hmpLim : pg.mapPages * 4096 ≤ Pure.PURE_USER_VA_LIMIT := by
        have h := hmp.2.2.2.2; dsimp only [pgw, pg1] at h; rw [hPgEq] at h; dsimp only at h; omega
      have hmpFit : 16 + (pg.lastIdx + 1) * pg.stride ≤ pg.mapPages * 4096 := by
        have h := hmp.2.2.2.1; rw [hStrEq] at h; dsimp only [pgw, pg1] at h; rw [hPgEq] at h; exact h
      exact ⟨hmpLim, hmpFit⟩
    · intro hl0 hpos
      have := hSng (by dsimp only [pgw, pg1]; rw [hPgEq]; exact hPgSc48)
        (by dsimp only [pgw, pg1]; rw [hPgEq]; exact hl0)
        (by dsimp only [pgw, pg1]; rw [hPgEq]; exact hpos)
      dsimp only [pgw, pg1] at this; rw [hPgEq] at this; exact this
    · dsimp only [pgw, pg1] at hlimF; rw [hPgEq] at hlimF; exact hlimF
  obtain ⟨⟨ma, hmaMem, kMa, hkMa, hPgMaAddr, hMaAlign, hMaLim⟩, hPgStrMod16, hPgMpBounds, hPgSng28, hPgLimF⟩ := hPgFacts
  have hPoffLtU : poff < Pure.sizeClassUnits pg.sc :=
    Pure.userAlloc_off_lt_units_of_le258 hPgSc48 hPgSng28 (by omega) hPFit
  let off16 := pidx * (pg.stride / 16) + poff
  have hOff16Eq : off16 = pidx * Pure.sizeClassUnits pg.sc + poff := by
    dsimp only [off16]
    by_cases hSingle : pg.lastIdx = 0 ∧ 0 < pg.mapPages
    · have hp0 : pidx = 0 := by omega
      simp [hp0]
    · have hOr : pg.lastIdx ≠ 0 ∨ pg.mapPages = 0 := by omega
      have hStr := Pure.groupStride_multi_slot hPgSc48 hOr
      have hDiv : pg.stride / 16 = Pure.sizeClassUnits pg.sc := by
        dsimp only [Pure.GroupDesc.stride]; rw [hStr]; unfold Pure.sizeClassStride Pure.UNIT; omega
      rw [hDiv]
  have hMulOff16 : 16 * off16 = pidx * pg.stride + 16 * poff := by
    dsimp only [off16]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 16 pidx, Nat.mul_assoc,
      Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hPgStrMod16)]
  have hOff16Lt65536 : off16 < 65536 := by
    by_cases hl0 : pg.lastIdx = 0
    · have hp0 : pidx = 0 := by omega
      have hU : Pure.sizeClassUnits pg.sc ≤ 8191 := Pure.sizeClassUnits_le hPgSc48
      simp [off16, hp0]; omega
    · have hF : (pg.lastIdx + 1) * pg.stride ≤ 0xfffff := by rcases hPgLimF with h | h; exact h; omega
      have hPoffStride : 16 * poff ≤ pg.stride := by omega
      have h2 : (pidx + 1) * pg.stride ≤ (pg.lastIdx + 1) * pg.stride := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h2
      omega
  have hPgBackAddr :
      g.groupAddr - BitVec.signExtend 64 (BitVec.ofNat 32 off16 <<< 4) - 16#64 = pg.groupAddr := by
    rw [hGAddr]; unfold Pure.GroupDesc.slotAddr Pure.UNIT
    have hSext : BitVec.signExtend 64 (BitVec.ofNat 32 off16 <<< 4) = BitVec.ofNat 64 (16 * off16) := by
      have hsh : BitVec.ofNat 32 off16 <<< 4 = BitVec.ofNat 32 (16 * off16) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
      rw [hsh]
      have hmsb : (BitVec.ofNat 32 (16 * off16)).msb = false := by
        rw [BitVec.msb_eq_decide]; simp [BitVec.toNat_ofNat]; omega
      rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    rw [hSext, hMulOff16]; bv_omega
  -- Split `MetaSlot gM` (+16 for `g.groupAddr`), `MetaSlot pg`, `GroupAt pg`, `MetaAreaAt ma`, `AllocCtx` secret
  have hGmOpen : MetaSlot gM =
      (X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
       (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full gM.prevMeta ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full gM.nextMeta ∗
        X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full gM.availMask ∗
        X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full gM.freedMask ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
          (Pure.packMetaFlags gM.lastIdx gM.freeable gM.sc gM.mapPages))) := by
    unfold MetaSlot X86.ptsToU64 X86.ptsToU32
    rw [hGmMeta, hGmGrp]
    have h16 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM = g.metaAddr + 16#64 := rfl
    rw [h16]; sep_perm
  -- B47: load `g.groupAddr` from `[g.metaAddr + 16]`, check `(g.groupAddr &&& 0x0f) == 0` -> B49
  rw [hGmOpen]
  wp_erased_enter_l2; repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := g.metaAddr + 16#64) (dq := .full) (bs := AsmCore.leBytes64 g.groupAddr)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  repeat wp_erased_pure; wp_erased_term
  have hAlign0 : ((BitVec.setWidth 8 g.groupAddr &&& 15#8) == 0#8) = true := by
    rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have h15 : 15 % 256 = 15 := rfl
    rw [h15, show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have : g.groupAddr.toNat % 256 % 16 = g.groupAddr.toNat % 16 := by omega
    rw [this, hGAlign16]
  simp only [BitVec.truncate, hAlign0, ↓reduceIte]
  -- Extract `SlotAt pg pidx (.nestedGroup ...)` & `nestedSlotPrefixSep_focus_hdr` from `GroupAt pg`
  have hPgGrpSplit := groupAt_extract_slot (vm := x86VmResources) (vg := vg) hpidx_lt
  rw [hPgSl] at hPgGrpSplit
  obtain ⟨Fpref, hPrefOpen⟩ := nestedSlotPrefixSep_focus_hdr pg pidx poff
  have hPgMetaSplit := sepList_extract MetaSlot st1.groups pPos' hvac1.1
  have hPgMetaEqSlot : MetaSlot (st1.groups[pPos']'hvac1.1) = MetaSlot pg := by
    rw [hPgEq]; unfold MetaSlot; rfl
  rw [hPgMetaEqSlot] at hPgMetaSplit
  have hPgMOpen : MetaSlot pg =
      (X86.ptsTo (pg.metaAddr + 16#64) .full (AsmCore.leBytes64 pg.groupAddr) ∗
       X86.ptsTo (pg.metaAddr + 24#64) .full (AsmCore.leBytes32 pg.availMask) ∗
       X86.ptsTo (pg.metaAddr + 28#64) .full (AsmCore.leBytes32 pg.freedMask) ∗
       X86.ptsTo (pg.metaAddr + 32#64) .full
         (AsmCore.leBytes64 (Pure.packMetaFlags pg.lastIdx pg.freeable pg.sc pg.mapPages)) ∗
       X86.ptsToU64 (pg.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full pg.prevMeta ∗
       X86.ptsToU64 (pg.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full pg.nextMeta) := by
    unfold MetaSlot X86.ptsToU64 X86.ptsToU32
    have h16 : pg.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM = pg.metaAddr + 16#64 := rfl
    have h24 : pg.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK = pg.metaAddr + 24#64 := rfl
    have h28 : pg.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK = pg.metaAddr + 28#64 := rfl
    have h32 : pg.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS = pg.metaAddr + 32#64 := rfl
    rw [h16, h24, h28, h32]; sep_perm
  -- Open `AllocCtx st1` secret (`+0`) and `MetaAreaAt ma` check (`ma.base + 0`)
  obtain ⟨maPos, hmaPos, rfl⟩ := List.mem_iff_getElem.mp hmaMem
  have hMaSplit := sepList_extract (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas maPos hmaPos
  have hMaCheckAddr : pg.metaAddr &&& 0xfffffffffffff000#64 = (st1.metaAreas[maPos]'hmaPos).base := by
    rw [hPgMaAddr]
    have hOffLt : 24 + 40 * kMa < 4096 := by unfold Pure.META_AREA_NSLOTS at hMaLim; omega
    have hMaskBits : ∀ i : Fin 64, (0xfffffffffffff000#64 : BitVec 64).getLsbD i.val = decide (12 ≤ i.val) := by decide
    have hMaskEq : ∀ x : BitVec 64, x &&& 0xfffffffffffff000#64 = (x >>> 12) <<< 12 := by
      intro x; apply BitVec.eq_of_getLsbD_eq; intro i hi64
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
        hMaskBits ⟨i, hi64⟩, hi64, decide_true, Bool.true_and]
      by_cases hi : i < 12
      · simp [hi, show ¬(12 ≤ i) by omega]
      · simp [hi, show 12 ≤ i by omega, Nat.add_sub_cancel' (by omega : 12 ≤ i)]
    rw [hMaskEq]
    apply BitVec.eq_of_toNat_eq
    have hBaseLt := (st1.metaAreas[maPos]'hmaPos).base.isLt
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    have h212 : (2 : Nat) ^ 12 = 4096 := rfl
    have hOmod : (24 + 40 * kMa) % 2 ^ 64 = 24 + 40 * kMa := Nat.mod_eq_of_lt (by omega)
    have hNoOv : (st1.metaAreas[maPos]'hmaPos).base.toNat + (24 + 40 * kMa) < 2 ^ 64 := by omega
    rw [h212, hOmod, Nat.mod_eq_of_lt hNoOv]
    have hDiv : ((st1.metaAreas[maPos]'hmaPos).base.toNat + (24 + 40 * kMa)) / 4096 * 4096 =
        (st1.metaAreas[maPos]'hmaPos).base.toNat := by omega
    rw [hDiv, Nat.mod_eq_of_lt hBaseLt]
  have hCtxSecret : ∃ Fsec : X86.SepProp,
      AllocCtx (pl.atomAddr malloc_contextAtomId) st1 =
        (X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full (AsmCore.leBytes64 st1.secret) ∗ Fsec) := by
    unfold AllocCtx X86.ptsToU64
    have h0 : pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_SECRET =
        pl.atomAddr malloc_contextAtomId := by simp [Pure.CTX_OFF_SECRET]
    rw [h0]; exact ⟨_, rfl⟩
  obtain ⟨Fsec, hCtxSecO⟩ := hCtxSecret
  -- Rewrite spatial components in place for B49..B74
  rw [hPgGrpSplit, hPgMetaSplit, hPgMOpen, hMaSplit, hCtxSecO]
  have hSlotOpen : SlotAt pg pidx (.nestedGroup g.groupId g.nestedBytes poff) =
      (X86.ptsTo (g.groupAddr - 4#64) .full [0#8] ∗
       X86.ptsTo (g.groupAddr - 3#64) .full [BitVec.ofNat 8 (pidx % 32) ||| 0xc0#8] ∗
       X86.ptsTo (g.groupAddr - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 off16)) ∗
       Fpref ∗
       activeSlotSuffixSep (pg.slotAddr pidx + BitVec.ofNat 64 (Pure.UNIT * poff + g.nestedBytes))
         (pg.slotEndAddr pidx) ((pg.stride - Pure.IB) - (Pure.UNIT * poff + g.nestedBytes))) := by
    unfold SlotAt; dsimp only; rw [hPrefOpen, ← hGAddr]; sep_perm
  rw [hSlotOpen]
  -- B49: load `[g.groupAddr - 3]`, `[g.groupAddr - 2]`, `[g.groupAddr - 4]` (`= 0`) -> B54
  wp_erased_enter_l2; repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.groupAddr - 3#64) .full [BitVec.ofNat 8 (pidx % 32) ||| 0xc0#8] ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
    (a := g.groupAddr - 3#64) (dq := .full) (bs := [BitVec.ofNat 8 (pidx % 32) ||| 0xc0#8])
    (by simp [envGet, List.getD, Option.getD_some, Val.as64]; bv_omega)
    (by simp [MemW.bytes]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.groupAddr - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 off16)) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w16)
    (a := g.groupAddr - 2#64) (dq := .full) (bs := AsmCore.leBytes16 (BitVec.ofNat 16 off16))
    (by simp [envGet, List.getD, Option.getD_some, Val.as64]; bv_omega)
    (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w16]
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.groupAddr - 4#64) .full [0#8] ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
    (a := g.groupAddr - 4#64) (dq := .full) (bs := [0#8])
    (by simp [envGet, List.getD, Option.getD_some, Val.as64]; bv_omega)
    (by simp [MemW.bytes]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
  repeat wp_erased_pure; wp_erased_term
  simp only [beq_self_eq_true, ↓reduceIte]
  -- Simplify `(zext ((pidx % 32) | 0xc0)) &&& 31 = pidx`
  have hPidxMask : BitVec.zeroExtend 32 (BitVec.ofNat 8 (pidx % 32) ||| 0xc0#8) &&& 31#32 =
      BitVec.ofNat 32 pidx := by
    have hAll : ∀ i : Fin 32,
        BitVec.zeroExtend 32 (BitVec.ofNat 8 (i.1 % 32) ||| 0xc0#8) &&& 31#32 = BitVec.ofNat 32 i.1 := by decide
    exact hAll ⟨pidx, hPidx32⟩
  have hPidxZ64 : BitVec.zeroExtend 64 (BitVec.ofNat 32 pidx) = BitVec.ofNat 64 pidx := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have hOffTr32 : BitVec.setWidth 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 off16)) = BitVec.ofNat 32 off16 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  -- B54: compute `pg.groupAddr`, load `pg.metaAddr := [pg.groupAddr]`, load `[pg.metaAddr + 16]` (`= pg.groupAddr`) -> B56
  wp_erased_enter_l2; repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsToU64 pg.groupAddr .full pg.metaAddr ∗ _)) ?_
  change (X86.ptsTo pg.groupAddr .full (AsmCore.leBytes64 pg.metaAddr) ∗ _) ⊢ _
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := pg.groupAddr) (dq := .full) (bs := AsmCore.leBytes64 pg.metaAddr)
    (by
      simp only [envGet, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        Val.as64, W.bits, BitVec.truncate, ↓reduceDIte, hOffTr32]
      rw [← hPgBackAddr]; bv_omega)
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  repeat wp_erased_pure
  change (X86.ptsTo pg.groupAddr .full (AsmCore.leBytes64 pg.metaAddr) ∗ _) ⊢ _
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (pg.metaAddr + 16#64) .full (AsmCore.leBytes64 pg.groupAddr) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := pg.metaAddr + 16#64) (dq := .full) (bs := AsmCore.leBytes64 pg.groupAddr)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  repeat wp_erased_pure; wp_erased_term
  have hPgBackEq : (g.groupAddr - BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 off16)) <<< 4) - 16#64 == pg.groupAddr) = true := by
    rw [beq_iff_eq, hOffTr32]; exact hPgBackAddr
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    W.bits, BitVec.truncate, ↓reduceDIte, hPgBackEq, ↓reduceIte]
  -- B56: load `lo8(pg.flags)` at `pg.metaAddr + 32`, verify `pidx <= pg.lastIdx` -> B58
  wp_erased_enter_l2; repeat wp_erased_pure
  change (X86.ptsTo (pg.metaAddr + 16#64) .full (AsmCore.leBytes64 pg.groupAddr) ∗ _) ⊢ _
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (pg.metaAddr + 32#64) .full
           (AsmCore.leBytes64 (Pure.packMetaFlags pg.lastIdx pg.freeable pg.sc pg.mapPages)) ∗ _)) ?_
  refine nf_load_u64_lo8 (base := pg.metaAddr + 32#64) (dq := .full)
    (v := Pure.packMetaFlags pg.lastIdx pg.freeable pg.sc pg.mapPages)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64]) ?_
  repeat wp_erased_pure; wp_erased_term
  have hPgLastLo : BitVec.zeroExtend 32
      ((Pure.packMetaFlags pg.lastIdx pg.freeable pg.sc pg.mapPages).truncate 8) &&& 31#32 =
      BitVec.ofNat 32 pg.lastIdx := by
    have h8 := packMetaFlags_lastIdx (lastIdx := pg.lastIdx) (freeable := pg.freeable)
      (sc := pg.sc) (mapPages := pg.mapPages) hPgLast32
    have hEq (v : BitVec 8) : BitVec.zeroExtend 32 v &&& 31#32 = BitVec.zeroExtend 32 (v &&& 31#8) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat,
        hi, decide_true, Bool.true_and]
      by_cases h8i : i < 8
      · simp [h8i]
      · have h31 : (31 : Nat).testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 31 < 2 ^ 8)
            (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [h8i, h31]
    rw [hEq, h8]; bv_omega
  have hSleLast : BitVec.sle (BitVec.ofNat 32 pidx) (BitVec.ofNat 32 pg.lastIdx) = true := by
    have hAll : ∀ a b : Fin 32, a.1 ≤ b.1 → BitVec.sle (BitVec.ofNat 32 a.1) (BitVec.ofNat 32 b.1) = true := by decide
    exact hAll ⟨pidx, hPidx32⟩ ⟨pg.lastIdx, hPgLast32⟩ hPidxLe
  simp only [BitVec.truncate, hPidxMask, hPidxZ64, hPgLastLo,
    show BitVec.setWidth 32 (BitVec.ofNat 64 pidx) = BitVec.ofNat 32 pidx by apply BitVec.eq_of_toNat_eq; simp,
    hSleLast, ↓reduceIte]
  -- B58: load `pg.availMask` (`+24`), verify `(availMask >>> pidx) &&& 1 == 0` -> B60
  wp_erased_enter_l2; repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (pg.metaAddr + 24#64) .full (AsmCore.leBytes32 pg.availMask) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w32)
    (a := pg.metaAddr + 24#64) (dq := .full) (bs := AsmCore.leBytes32 pg.availMask)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w32]
  repeat wp_erased_pure; wp_erased_term
  have hAvBit0 : (((pg.availMask >>> (BitVec.ofNat 32 pidx).toNat) &&& 1#32) == 0#32) = true := by
    rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : pidx < 2 ^ 32), show (1 : Nat) % 4294967296 = 1 from rfl]
    have htb : pg.availMask.toNat.testBit pidx = false := by simpa [BitVec.getLsbD] using hPgAvF
    rw [Nat.testBit_eq_decide_div_mod_eq] at htb
    have hmod : (pg.availMask.toNat / 2 ^ pidx) % 2 = 0 := by
      by_cases h0 : (pg.availMask.toNat / 2 ^ pidx) % 2 = 1
      · simp [h0] at htb
      · omega
    rw [Nat.shiftRight_eq_div_pow, show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hmod]
  simp only [W.bits, BitVec.truncate,
    show BitVec.setWidth 32 (BitVec.ofNat 64 pidx) = BitVec.ofNat 32 pidx by apply BitVec.eq_of_toNat_eq; simp,
    show (BitVec.ofNat 32 pidx).toNat % 32 = (BitVec.ofNat 32 pidx).toNat by simp; omega,
    hAvBit0, ↓reduceIte]
  -- B60: load `pg.freedMask` (`+28`), verify `(freedMask >>> pidx) &&& 1 == 0` -> B62
  wp_erased_enter_l2; repeat wp_erased_pure
  change (X86.ptsTo (pg.metaAddr + 24#64) .full (AsmCore.leBytes32 pg.availMask) ∗ _) ⊢ _
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (pg.metaAddr + 28#64) .full (AsmCore.leBytes32 pg.freedMask) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w32)
    (a := pg.metaAddr + 28#64) (dq := .full) (bs := AsmCore.leBytes32 pg.freedMask)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w32]
  repeat wp_erased_pure; wp_erased_term
  have hFmBit0 : (((pg.freedMask >>> (BitVec.ofNat 32 pidx).toNat) &&& 1#32) == 0#32) = true := by
    rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : pidx < 2 ^ 32), show (1 : Nat) % 4294967296 = 1 from rfl]
    have htb : pg.freedMask.toNat.testBit pidx = false := by simpa [BitVec.getLsbD] using hPgFmF
    rw [Nat.testBit_eq_decide_div_mod_eq] at htb
    have hmod : (pg.freedMask.toNat / 2 ^ pidx) % 2 = 0 := by
      by_cases h0 : (pg.freedMask.toNat / 2 ^ pidx) % 2 = 1
      · simp [h0] at htb
      · omega
    rw [Nat.shiftRight_eq_div_pow, show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hmod]
  simp only [W.bits, BitVec.truncate,
    show BitVec.setWidth 32 (BitVec.ofNat 64 pidx) = BitVec.ofNat 32 pidx by apply BitVec.eq_of_toNat_eq; simp,
    show (BitVec.ofNat 32 pidx).toNat % 32 = (BitVec.ofNat 32 pidx).toNat by simp; omega,
    hFmBit0, ↓reduceIte]
  -- B62: load `ctx.secret` (`symAddr 1`) and `ma.check` (`pg.metaAddr &&& -4096`), verify equal -> B64
  have hMaOpen : ∃ Fma : X86.SepProp,
      MetaAreaAt x86VmResources vg st1.secret (st1.metaAreas[maPos]'hmaPos) =
        (X86.ptsTo (st1.metaAreas[maPos]'hmaPos).base .full (AsmCore.leBytes64 st1.secret) ∗ Fma) := by
    unfold MetaAreaAt X86.ptsToU64; exact ⟨_, rfl⟩
  obtain ⟨Fma, hMaOpenEq⟩ := hMaOpen
  rw [hMaOpenEq]
  wp_erased_enter_l2; repeat wp_erased_pure
  change (X86.ptsTo (pg.metaAddr + 28#64) .full (AsmCore.leBytes32 pg.freedMask) ∗ _) ⊢ _
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full (AsmCore.leBytes64 st1.secret) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := pl.atomAddr malloc_contextAtomId) (dq := .full) (bs := AsmCore.leBytes64 st1.secret)
    (by simp [envGet, List.getD, Option.getD_some,
        Val.as64, x86V4Arch, x86V4ArchWith, hSym1])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  repeat wp_erased_pure
  change (X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full (AsmCore.leBytes64 st1.secret) ∗ _) ⊢ _
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (st1.metaAreas[maPos]'hmaPos).base .full (AsmCore.leBytes64 st1.secret) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := (st1.metaAreas[maPos]'hmaPos).base) (dq := .full) (bs := AsmCore.leBytes64 st1.secret)
    (by simp [envGet, List.getD, Option.getD_some,
        Val.as64]; exact hMaCheckAddr)
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  repeat wp_erased_pure; wp_erased_term
  simp only [beq_self_eq_true, ↓reduceIte]
  -- B64: load `lo16(pg.flags)` (`+32`), extract `pg.sc < 48` -> B65
  wp_erased_enter_l2; repeat wp_erased_pure
  change (X86.ptsTo (st1.metaAreas[maPos]'hmaPos).base .full (AsmCore.leBytes64 st1.secret) ∗ _) ⊢ _
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (pg.metaAddr + 32#64) .full
           (AsmCore.leBytes64 (Pure.packMetaFlags pg.lastIdx pg.freeable pg.sc pg.mapPages)) ∗ _)) ?_
  refine nf_load_u64_lo16 (base := pg.metaAddr + 32#64) (dq := .full)
    (v := Pure.packMetaFlags pg.lastIdx pg.freeable pg.sc pg.mapPages)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64]) ?_
  repeat wp_erased_pure; wp_erased_term
  have hPgScIns := packMetaFlags_sc_insert16 (lastIdx := pg.lastIdx) (freeable := pg.freeable)
    (sc := pg.sc) (mapPages := pg.mapPages) hPgLast32 (by omega)
  dsimp only [W.bits] at hPgScIns
  have hNotUgt47 : (47#8).ult (BitVec.setWidth 8 (BitVec.ofNat 32 pg.sc)) = false := by
    have hAll : ∀ s : Fin 48, (47#8).ult (BitVec.setWidth 8 (BitVec.ofNat 32 s.1)) = false := by decide
    exact hAll ⟨pg.sc, hPgSc48⟩
  simp only [W.bits, BitVec.truncate, hPgScIns, hNotUgt47, Bool.false_eq_true, ↓reduceIte]
  -- B65: load `size_classes[pg.sc]` via `rodata_size_classes_u16`, verify `off16 >= pidx * units` -> B67
  have hDupSc : RODataAtomLoaded malloc_size_classesAtom pl ⊢
      (X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * pg.sc)) .discarded
         (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits pg.sc))) ∗
       RODataAtomLoaded malloc_size_classesAtom pl) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup (RODataAtomLoaded malloc_size_classesAtom pl)))
      (X86.sepConj_mono_left _ (rodata_size_classes_u16 pl hPgSc48))
  refine X86.Entails.trans (by sep_perm : _ ⊢ (RODataAtomLoaded malloc_size_classesAtom pl ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ hDupSc) ?_
  have hScAddr : pl.atomAddr malloc_size_classesAtomId +
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 pg.sc)) &&& 63#32) <<< 1) =
      pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * pg.sc) := by
    have hAll : ∀ s : Fin 48,
        BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 s.1)) &&& 63#32) <<< 1 =
          BitVec.ofNat 64 (2 * s.1) := by decide
    rw [hAll ⟨pg.sc, hPgSc48⟩]
  wp_erased_enter_l2; repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * pg.sc)) .discarded
           (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits pg.sc))) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w16)
    (a := pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * pg.sc)) (dq := .discarded)
    (bs := AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits pg.sc)))
    (by
      simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
        Val.as64, show x86V4Arch.symAddr envCtx 2 = pl.atomAddr malloc_size_classesAtomId from hSym2,
        hScAddr])
    (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w16]
  repeat wp_erased_pure; wp_erased_term
  have hUnitsLt : Pure.sizeClassUnits pg.sc < 65536 := by
    have hAll : ∀ s : Fin 48, Pure.sizeClassUnits s.1 < 65536 := by decide
    exact hAll ⟨pg.sc, hPgSc48⟩
  have hUnitsZ32 : BitVec.zeroExtend 32 (BitVec.ofNat 16 (Pure.sizeClassUnits pg.sc)) =
      BitVec.ofNat 32 (Pure.sizeClassUnits pg.sc) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  have hSgeLow : BitVec.sle (BitVec.ofNat 32 pidx * BitVec.ofNat 32 (Pure.sizeClassUnits pg.sc))
      (BitVec.ofNat 32 off16) = true := by
    rw [BitVec.sle, decide_eq_true_eq]
    have hProdLt : pidx * Pure.sizeClassUnits pg.sc < 2 ^ 31 := by
      have : pidx * Pure.sizeClassUnits pg.sc ≤ 32 * 65536 := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hMulEq : (BitVec.ofNat 32 pidx * BitVec.ofNat 32 (Pure.sizeClassUnits pg.sc)).toNat =
        pidx * Pure.sizeClassUnits pg.sc := by
      simp [BitVec.toNat_mul]; omega
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
    simp only [hMulEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off16 < 2 ^ 32),
      show 2 * (pidx * Pure.sizeClassUnits pg.sc) < 2 ^ 32 by omega,
      show 2 * off16 < 2 ^ 32 by omega, ↓reduceIte]
    omega
  simp only [W.bits, BitVec.truncate, hOffTr32, hUnitsZ32,
    show BitVec.setWidth 32 (BitVec.ofNat 64 pidx) = BitVec.ofNat 32 pidx by apply BitVec.eq_of_toNat_eq; simp,
    hSgeLow, ↓reduceIte]
  -- B67: verify `off16 < (pidx + 1) * units` -> B71
  wp_erased_enter_l2
  repeat wp_erased_pure
  wp_erased_term
  have hSltHi : BitVec.slt (BitVec.ofNat 32 off16)
      ((BitVec.ofNat 32 pidx + 1#32) * BitVec.ofNat 32 (Pure.sizeClassUnits pg.sc)) = true := by
    rw [BitVec.slt, decide_eq_true_eq]
    have hProdLt : (pidx + 1) * Pure.sizeClassUnits pg.sc < 2 ^ 31 := by
      have : (pidx + 1) * Pure.sizeClassUnits pg.sc ≤ 32 * 65536 := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hMulEq : ((BitVec.ofNat 32 pidx + 1#32) * BitVec.ofNat 32 (Pure.sizeClassUnits pg.sc)).toNat =
        (pidx + 1) * Pure.sizeClassUnits pg.sc := by
      have hA : BitVec.ofNat 32 pidx + 1#32 = BitVec.ofNat 32 (pidx + 1) := by
        apply BitVec.eq_of_toNat_eq; simp
      rw [hA]; simp [BitVec.toNat_mul]; omega
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
    simp only [hMulEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off16 < 2 ^ 32),
      show 2 * ((pidx + 1) * Pure.sizeClassUnits pg.sc) < 2 ^ 32 by omega,
      show 2 * off16 < 2 ^ 32 by omega, ↓reduceIte]
    have hLt : off16 < (pidx + 1) * Pure.sizeClassUnits pg.sc := by
      rw [hOff16Eq, Nat.add_mul, Nat.one_mul]; omega
    omega
  have hUnitsTr32 : BitVec.setWidth 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 (Pure.sizeClassUnits pg.sc))) =
      BitVec.ofNat 32 (Pure.sizeClassUnits pg.sc) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte,
    W.bits, BitVec.truncate, hOffTr32, hUnitsTr32,
    show BitVec.setWidth 32 (BitVec.ofNat 64 pidx) = BitVec.ofNat 32 pidx by apply BitVec.eq_of_toNat_eq; simp,
    hSltHi, ↓reduceIte]
  -- Shared B74 continuation: repack small pieces back and delegate to `nf_b74_nested_call_wp`
  let pg' : Pure.GroupDesc := { pg with slots := pg.slots.set pidx (.free (some (nestedCollapsedHdr3 pg pidx poff))) }
  have hPg'Grp : GroupAt x86VmResources vg pg' =
      (X86.ptsTo pg.groupAddr .full (AsmCore.leBytes64 pg.metaAddr) ∗
       SlotAt pg pidx (.free (some (nestedCollapsedHdr3 pg pidx poff))) ∗
       GroupActiveIdxAt pg ∗
       X86.ptsToUninit (pg.groupAddr + 9#64) 3 ∗
       sepList (fun p : Pure.SlotStatus × Nat => SlotAt pg p.2 p.1)
         (pg.slots.zipIdx.take pidx ++ pg.slots.zipIdx.drop (pidx + 1)) ∗
       (if 0 < pg.mapPages then
         X86.ptsToU8 (pg.slotEndAddr pg.lastIdx) .full 0#8 ∗
         X86.ptsToUninit (pg.groupAddr + BitVec.ofNat 64 (13 + (pg.lastIdx + 1) * pg.stride))
           (pg.physBytes - (13 + (pg.lastIdx + 1) * pg.stride)) ∗
         x86VmResources.anonRange pg.groupAddr pg.physBytes ∗
         x86VmResources.vmaTokenAt vg pg.groupAddr pg.physBytes
        else if 12 + (pg.lastIdx + 1) * pg.stride < pg.nestedBytes then
         X86.ptsToU8 (pg.slotEndAddr pg.lastIdx) .full 0#8 ∗
         X86.ptsToUninit (pg.groupAddr + BitVec.ofNat 64 (13 + (pg.lastIdx + 1) * pg.stride))
           (pg.nestedBytes - (13 + (pg.lastIdx + 1) * pg.stride))
        else X86.emp)) := by
    have hp' : pidx < pg'.slots.length := by simpa [pg'] using hpidx_lt
    have hEx := groupAt_extract_slot (vm := x86VmResources) (vg := vg) hp'
    have hSlEq : pg'.slots[pidx]'hp' = .free (some (nestedCollapsedHdr3 pg pidx poff)) := by
      simp [pg', List.getElem_set_self]
    have hZip : pg'.slots.zipIdx.take pidx ++ pg'.slots.zipIdx.drop (pidx + 1) =
        pg.slots.zipIdx.take pidx ++ pg.slots.zipIdx.drop (pidx + 1) := by
      dsimp only [pg']
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        by_cases hlt : k < pidx
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
          simp [List.getElem_take, List.getElem_zipIdx, List.getElem_set_ne (by omega : pidx ≠ k)]
        · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
          have h1 : ((pg.slots.set pidx (.free (some (nestedCollapsedHdr3 pg pidx poff)))).zipIdx.take pidx).length = pidx := by simp; omega
          have h2 : (pg.slots.zipIdx.take pidx).length = pidx := by simp; omega
          simp [h1, h2, List.getElem_drop, List.getElem_zipIdx, List.getElem_set_ne (by omega : pidx ≠ pidx + 1 + (k - pidx))]
    rw [hEx, hSlEq, hZip]
    have hFn : (fun p : Pure.SlotStatus × Nat => SlotAt pg' p.2 p.1) =
        (fun p : Pure.SlotStatus × Nat => SlotAt pg p.2 p.1) :=
      funext fun p => slotAt_with_slots pg _ p.2 p.1
    rw [hFn, slotAt_with_slots]
    have hStr' : pg'.stride = pg.stride := rfl
    have hSE' : pg'.slotEndAddr pg.lastIdx = pg.slotEndAddr pg.lastIdx := by
      unfold Pure.GroupDesc.slotEndAddr; rw [hStr']
    have hPB' : pg'.physBytes = pg.physBytes := rfl
    unfold X86.ptsToU64; dsimp only [pg']
    have hStr'' : ({ pg with slots := pg.slots.set pidx (.free (some (nestedCollapsedHdr3 pg pidx poff))) } : Pure.GroupDesc).stride = pg.stride := rfl
    have hSE'' : ({ pg with slots := pg.slots.set pidx (.free (some (nestedCollapsedHdr3 pg pidx poff))) } : Pure.GroupDesc).slotEndAddr pg.lastIdx = pg.slotEndAddr pg.lastIdx := hSE'
    have hPB'' : ({ pg with slots := pg.slots.set pidx (.free (some (nestedCollapsedHdr3 pg pidx poff))) } : Pure.GroupDesc).physBytes = pg.physBytes := rfl
    rw [hStr'', hSE'', hPB'']; sep_perm
  have hSt1Grps : sepList (GroupAt x86VmResources vg) st1.groups =
      (GroupAt x86VmResources vg pg' ∗
       sepList (GroupAt x86VmResources vg) (st1.groups.take pPos' ++ st1.groups.drop (pPos' + 1))) := by
    have := sepList_extract (GroupAt x86VmResources vg) st1.groups pPos' hvac1.1
    rw [hPgEq] at this; exact this
  let FpgBody : X86.SepProp :=
    X86.ptsTo pg.groupAddr .full (AsmCore.leBytes64 pg.metaAddr) ∗
    GroupActiveIdxAt pg ∗
    X86.ptsToUninit (pg.groupAddr + 9#64) 3 ∗
    sepList (fun p : Pure.SlotStatus × Nat => SlotAt pg p.2 p.1)
      (pg.slots.zipIdx.take pidx ++ pg.slots.zipIdx.drop (pidx + 1)) ∗
    (if 0 < pg.mapPages then
      X86.ptsToU8 (pg.slotEndAddr pg.lastIdx) .full 0#8 ∗
      X86.ptsToUninit (pg.groupAddr + BitVec.ofNat 64 (13 + (pg.lastIdx + 1) * pg.stride))
        (pg.physBytes - (13 + (pg.lastIdx + 1) * pg.stride)) ∗
      x86VmResources.anonRange pg.groupAddr pg.physBytes ∗
      x86VmResources.vmaTokenAt vg pg.groupAddr pg.physBytes
     else if 12 + (pg.lastIdx + 1) * pg.stride < pg.nestedBytes then
      X86.ptsToU8 (pg.slotEndAddr pg.lastIdx) .full 0#8 ∗
      X86.ptsToUninit (pg.groupAddr + BitVec.ofNat 64 (13 + (pg.lastIdx + 1) * pg.stride))
        (pg.nestedBytes - (13 + (pg.lastIdx + 1) * pg.stride))
     else X86.emp)
  let FpgRest : X86.SepProp :=
    AllocCtx (pl.atomAddr malloc_contextAtomId) st1 ∗
    sepList MetaSlot st1.groups ∗
    FpgBody ∗
    sepList (GroupAt x86VmResources vg) (st1.groups.take pPos' ++ st1.groups.drop (pPos' + 1)) ∗
    sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
    FreeMetaRingSep st1.freeMetaRing ∗
    X86.brkOwn st1.brkStart st1.brkCur ∗
    SlabPool x86VmResources vg physAvail slotsAvail
  have hRepack :
      (SlotAt pg pidx (.free (some (nestedCollapsedHdr3 pg pidx poff))) ∗ FpgRest) ⊢
        VacatedHeapInv x86VmResources vg pl physAvail slotsAvail st1 pPos' pidx := by
    unfold VacatedHeapInv
    refine X86.Entails.trans ?_ (X86.pure_sepConj_intro_left ⟨hvac1, hVa1⟩ X86.Entails.rfl)
    have hGrpPack : (SlotAt pg pidx (.free (some (nestedCollapsedHdr3 pg pidx poff))) ∗ FpgBody) =
        GroupAt x86VmResources vg pg' := by
      dsimp only [FpgBody]; rw [hPg'Grp]; sep_perm
    dsimp only [FpgRest]
    rw [hSt1Grps, ← hGrpPack]; sep_perm
  -- B71: load `pg.flags` (`+32`), then immediately repack all opened pieces into the 5-atom
  -- `MetaSlot gM ∗ GroupAt g ∗ SlotAt pg pidx ∗ FpgRest ∗ F` BEFORE branching on `pg.mapPages = 0`!
  wp_erased_enter_l2; repeat wp_erased_pure
  change (X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * pg.sc)) .discarded _ ∗ _) ⊢ _
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (pg.metaAddr + 32#64) .full
           (AsmCore.leBytes64 (Pure.packMetaFlags pg.lastIdx pg.freeable pg.sc pg.mapPages)) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := pg.metaAddr + 32#64) (dq := .full)
    (bs := AsmCore.leBytes64 (Pure.packMetaFlags pg.lastIdx pg.freeable pg.sc pg.mapPages))
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  repeat wp_erased_pure; wp_erased_term
  -- Repack opened heap pieces cleanly (small incremental steps, never >10 atoms per `sep_perm`)
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * pg.sc)) .discarded
            (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits pg.sc))) ∗
          RODataAtomLoaded malloc_size_classesAtom pl) ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full (AsmCore.leBytes64 st1.secret) ∗ Fsec) ∗ _)) ?_
  rw [← hCtxSecO]
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((X86.ptsTo (st1.metaAreas[maPos]'hmaPos).base .full (AsmCore.leBytes64 st1.secret) ∗ Fma) ∗ _)) ?_
  rw [← hMaOpenEq]
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((MetaAreaAt x86VmResources vg st1.secret (st1.metaAreas[maPos]'hmaPos) ∗
          sepList (MetaAreaAt x86VmResources vg st1.secret)
            (st1.metaAreas.take maPos ++ st1.metaAreas.drop (maPos + 1))) ∗ _)) ?_
  rw [← hMaSplit]
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((X86.ptsTo (pg.metaAddr + 16#64) .full (AsmCore.leBytes64 pg.groupAddr) ∗
          X86.ptsTo (pg.metaAddr + 24#64) .full (AsmCore.leBytes32 pg.availMask) ∗
          X86.ptsTo (pg.metaAddr + 28#64) .full (AsmCore.leBytes32 pg.freedMask) ∗
          X86.ptsTo (pg.metaAddr + 32#64) .full
            (AsmCore.leBytes64 (Pure.packMetaFlags pg.lastIdx pg.freeable pg.sc pg.mapPages)) ∗
          X86.ptsToU64 (pg.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full pg.prevMeta ∗
          X86.ptsToU64 (pg.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full pg.nextMeta) ∗ _)) ?_
  rw [← hPgMOpen]
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((MetaSlot pg ∗ sepList MetaSlot (st1.groups.take pPos' ++ st1.groups.drop (pPos' + 1))) ∗ _)) ?_
  rw [← hPgMetaSplit]
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
          (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full gM.prevMeta ∗
           X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full gM.nextMeta ∗
           X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full gM.availMask ∗
           X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full gM.freedMask ∗
           X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
             (Pure.packMetaFlags gM.lastIdx gM.freeable gM.sc gM.mapPages))) ∗ _)) ?_
  rw [← hGmOpen]
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((X86.ptsTo (g.groupAddr - 4#64) .full [0#8] ∗
          X86.ptsTo (g.groupAddr - 3#64) .full [BitVec.ofNat 8 (pidx % 32) ||| 0xc0#8] ∗
          X86.ptsTo (g.groupAddr - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 off16)) ∗
          Fpref ∗
          activeSlotSuffixSep (pg.slotAddr pidx + BitVec.ofNat 64 (Pure.UNIT * poff + g.nestedBytes))
            (pg.slotEndAddr pidx) ((pg.stride - Pure.IB) - (Pure.UNIT * poff + g.nestedBytes))) ∗ _)) ?_
  rw [← hSlotOpen]
  refine X86.Entails.trans (by
    dsimp only [FpgRest, FpgBody]; sep_perm :
    _ ⊢ (MetaSlot gM ∗ GroupAt x86VmResources vg g ∗
         SlotAt pg pidx (.nestedGroup g.groupId g.nestedBytes poff) ∗ FpgRest ∗ F)) ?_
  by_cases hMp0 : pg.mapPages = 0
  · have hHi0 : (Pure.packMetaFlags pg.lastIdx pg.freeable pg.sc pg.mapPages &&& 0xfffffffffffff000#64) = 0#64 := by
      rw [packMetaFlags_mapBytes, hMp0]
    simp only [hHi0, beq_self_eq_true, ↓reduceIte]
    exact nf_b74_nested_call_wp hSym6 hgPos0 hgEq hvac1 hGmMeta hGmGrp hGMap0 hGAllFree
      hGSlotsLen hGStride4 hGNestedFit hGNested64 hGAddr hPidx32 hPFit hPStride64 hGNotFmr hGNotGrps
      hGMa hGNe0 hSt0Rel hRepack hRecCall
  · have hMpPos : 0 < pg.mapPages := by omega
    obtain ⟨hMpLim, hMpFit⟩ := hPgMpBounds hMpPos
    have hHiEq : (Pure.packMetaFlags pg.lastIdx pg.freeable pg.sc pg.mapPages &&& 0xfffffffffffff000#64) =
        BitVec.ofNat 64 (pg.mapPages * 4096) := packMetaFlags_mapBytes
    have hHiNe : (Pure.packMetaFlags pg.lastIdx pg.freeable pg.sc pg.mapPages &&& 0xfffffffffffff000#64 == 0#64) = false := by
      rw [hHiEq]; exact beq_false_of_ne fun h => by
        have ht := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at ht
        rw [Nat.mod_eq_of_lt (by unfold Pure.PURE_USER_VA_LIMIT at hMpLim; omega)] at ht; omega
    simp only [hHiNe, Bool.false_eq_true, ↓reduceIte]
    -- B72: verify `off16 <= (pg.mapPages * 4096 >>> 4) - 1` -> B74
    wp_erased_enter_l2
    repeat wp_erased_pure
    wp_erased_term
    have hUleMp : BitVec.ule (BitVec.signExtend 64 (BitVec.ofNat 32 off16))
        ((BitVec.ofNat 64 (pg.mapPages * 4096) >>> 4) - 1#64) = true := by
      rw [BitVec.ule, decide_eq_true_eq]
      have hSextOff : (BitVec.signExtend 64 (BitVec.ofNat 32 off16)).toNat = off16 := by
        have hmsb : (BitVec.ofNat 32 off16).msb = false := by
          rw [BitVec.msb_eq_decide]; simp [BitVec.toNat_ofNat]; omega
        rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb]
        simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      have hRhs : ((BitVec.ofNat 64 (pg.mapPages * 4096) >>> 4) - 1#64).toNat = pg.mapPages * 256 - 1 := by
        have hSh : (BitVec.ofNat 64 (pg.mapPages * 4096) >>> 4).toNat = pg.mapPages * 256 := by
          simp [BitVec.toNat_ushiftRight]
          rw [Nat.mod_eq_of_lt (by unfold Pure.PURE_USER_VA_LIMIT at hMpLim; omega), Nat.shiftRight_eq_div_pow]; omega
        rw [BitVec.toNat_sub, hSh]; simp; omega
      rw [hSextOff, hRhs]
      have h1 : 16 * off16 + 16 ≤ 16 + (pg.lastIdx + 1) * pg.stride := by
        have hPoffStride : 16 * poff ≤ pg.stride := by omega
        have h2 : (pidx + 1) * pg.stride ≤ (pg.lastIdx + 1) * pg.stride := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h2
        omega
      omega
    simp only [W.bits, BitVec.truncate, Bool.false_eq_true, ↓reduceIte,
      show (BitVec.ofNat 64 (4#8).toNat).toNat % 64 = 4 from rfl,
      hOffTr32, hHiEq, hUleMp]
    exact nf_b74_nested_call_wp hSym6 hgPos0 hgEq hvac1 hGmMeta hGmGrp hGMap0 hGAllFree
      hGSlotsLen hGStride4 hGNestedFit hGNested64 hGAddr hPidx32 hPFit hPStride64 hGNotFmr hGNotGrps
      hGMa hGNe0 hSt0Rel hRepack hRecCall

/-! ## 5. All-Free Group Teardown (`B83`, `B20`, `B82`, `B81`, `B14..B36`, `B77..B80`) -/

/-- `B83 -> B84..B88 -> B89 -> B12` (`0 < g.mapPages`):
    updates `ctx.seq`/`ctx.unmap_seq`, zeros and pushes `g.metaAddr` onto `freeMetaRing`,
    collapses `GroupAt g` into `ptsToUninit g.groupAddr g.physBytes ∗ vmaTokenAt vg g.groupAddr g.physBytes`,
    and packs `nfPostStrong`. -/
private theorem nf_b83_mmap_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {physAvail slotsAvail : Nat}
    {st0 st1 : Pure.MallocngState} {gPos0 : Nat}
    {g gM : Pure.GroupDesc} {v2 : Val} {F : X86.SepProp}
    (hSym1 : envCtx.symAddr 1 = pl.atomAddr malloc_contextAtomId)
    (hSym3 : envCtx.symAddr 3 = pl.atomAddr malloc_contextAtomId + 848#64)
    (hSym4 : envCtx.symAddr 4 = pl.atomAddr malloc_contextAtomId + 912#64)
    (hSym6 : envCtx.symAddr 6 = pl.atomAddr malloc_contextAtomId + 16#64)
    (hgPos0 : gPos0 < st0.groups.length) (hgEq : g = st0.groups[gPos0]'hgPos0)
    (hInv1 : Pure.MallocngStateInv st1)
    (hVa1 : X86VaBounds st1)
    (hInit1 : st1.initDone = 1)
    (hGmMeta : gM.metaAddr = g.metaAddr)
    (hGmGrp : gM.groupAddr = g.groupAddr)
    (hGmLast : gM.lastIdx = g.lastIdx)
    (hGmFreeable : gM.freeable = g.freeable)
    (hGmSc : gM.sc = g.sc)
    (hGmMap : gM.mapPages = g.mapPages)
    (hGSc64 : g.sc < 64)
    (hGLast32 : g.lastIdx < 32)
    (hGMpPos : 0 < g.mapPages)
    (hGMpLim : g.mapPages * 4096 ≤ Pure.PURE_USER_VA_LIMIT)
    (hGAlign : g.groupAddr.toNat % AsmCore.PAGE_SIZE = 0)
    (hGVaLim : g.groupAddr.toNat + g.mapPages * 4096 ≤ X86_USER_VA_LIMIT.toNat)
    (hGFit : 16 + (g.lastIdx + 1) * g.stride ≤ g.mapPages * 4096)
    (hGStride4 : 4 ≤ g.stride)
    (hGSlotsLen : g.slots.length = g.lastIdx + 1)
    (hGAllFree : ∀ (j : Nat) (hj : j < g.slots.length), ∃ h3, g.slots[j]'hj = .free h3)
    (hGNotFmr : g.metaAddr ∉ st1.freeMetaRing)
    (hGNotGrps : g.metaAddr ∉ st1.groups.map Pure.GroupDesc.metaAddr)
    (hGMa : ∃ ma ∈ st1.metaAreas, ∃ k < ma.carvedSlots,
      g.metaAddr = ma.base + BitVec.ofNat 64 (24 + 40 * k))
    (hGNe0 : g.metaAddr ≠ 0#64)
    (hSt0Rel : NfMmapSt0Rel st0 st1 g) :
    (MetaSlot gM ∗
     GroupAt x86VmResources vg g ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st1 ∗
     sepList MetaSlot st1.groups ∗
     sepList (GroupAt x86VmResources vg) st1.groups ∗
     sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
     FreeMetaRingSep st1.freeMetaRing ∗
     X86.brkOwn st1.brkStart st1.brkCur ∗
     SlabPool x86VmResources vg physAvail slotsAvail ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab
        (fun rets => |==> (nfPostStepStrong vg pl physAvail slotsAvail st0 gPos0 hgPos0 rets ∗ F))
        (fun rets => |==> (nfPostStepStrong vg pl physAvail slotsAvail st0 gPos0 hgPos0 rets ∗ F))
        onExit 83 [.int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.metaAddr, v2] := by
  let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
  have hGmFlags : Pure.packMetaFlags gM.lastIdx gM.freeable gM.sc gM.mapPages = flags := by
    simp only [flags, hGmLast, hGmFreeable, hGmSc, hGmMap]
  have hGmOpen : MetaSlot gM =
      (X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗
       (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full gM.prevMeta ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full gM.nextMeta ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full gM.groupAddr ∗
        X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full gM.availMask ∗
        X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full gM.freedMask)) := by
    unfold MetaSlot X86.ptsToU64; rw [hGmMeta, hGmFlags]
    have h32 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS = g.metaAddr + 32#64 := rfl
    rw [h32]; sep_perm
  rw [hGmOpen]
  wp_erased_enter; repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := g.metaAddr + 32#64) (dq := .full) (bs := AsmCore.leBytes64 flags)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  repeat wp_erased_pure
  wp_erased_term
  have hHiEq : (flags &&& 0xfffffffffffff000#64) = BitVec.ofNat 64 (g.mapPages * 4096) :=
    packMetaFlags_mapBytes
  have hMp64 : g.mapPages * 4096 < 2 ^ 64 := by unfold Pure.PURE_USER_VA_LIMIT at hGMpLim; omega
  have hHiNe : (flags &&& 0xfffffffffffff000#64 == 0#64) = false := by
    rw [hHiEq]
    exact beq_false_of_ne fun h => by
      have ht := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMp64] at ht; omega
  simp only [hHiNe, Bool.false_eq_true, ↓reduceIte]
  -- Repack `MetaSlot gM` and delegate to `nf_b84_mmap_wp`
  have hPbEq : gM.physBytes = g.physBytes := by unfold Pure.GroupDesc.physBytes; rw [hGmMap]
  have hPbVal : g.physBytes = g.mapPages * 4096 := rfl
  refine X86.Entails.trans (by rw [hGmOpen]; sep_perm :
    _ ⊢ (MetaSlot gM ∗ AllocCtx (pl.atomAddr malloc_contextAtomId) st1 ∗ _)) ?_
  rw [← hGmSc, ← hGmMeta]
  refine nf_b84_mmap_wp hSym1 hSym3 hSym4 (by rwa [hGmSc]) (by rwa [hGmLast])
    (by rwa [hGmMap]) (by rwa [hGmMap]) hInv1.2.2.2.2.2.1 ?_
  intro unmapSeq' seq' hLen'
  let st2 : Pure.MallocngState := { st1 with unmapSeq := unmapSeq', seq := seq' }
  have hInv2 : Pure.MallocngStateInv st2 :=
    (Pure.updateFreeCounters_inv hInv1 hInv1.2.2.2.2.1 hLen').1
  have hVa2 : X86VaBounds st2 := x86VaBounds_updateCounters hVa1
  have hNz2 : ∀ m ∈ st2.freeMetaRing, m ≠ 0#64 :=
    fun m hm => (hInv2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m hm).1
  have hPushInv := Pure.pushFreeMeta_inv hInv2 hInit1 hGNe0 hGMa hGNotFmr hGNotGrps
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (MetaSlot gM ∗ AllocCtx (pl.atomAddr malloc_contextAtomId) st2 ∗
         FreeMetaRingSep st2.freeMetaRing ∗ _)) ?_
  refine X86.Entails.trans ?_
    (ProofLib.V4.wpBlockTerm_mono x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab
      (fun _ => X86.bupd_idemp _) (fun _ => X86.bupd_idemp _) (fun _ _ h => h) _ _)
  refine nf_b89_free_meta_wp hSym6 hNz2 ?_
  rw [hGmGrp, hPbEq, hGmMeta]
  let st3 := Pure.pushFreeMetaState st2 g.metaAddr
  have hCollapse : GroupAt x86VmResources vg g ⊢
      |==> (X86.ptsToUninit g.groupAddr g.physBytes ∗ X86.vmaTokenAt vg g.groupAddr g.physBytes) :=
    collapseAllFreeMmapGroup_sep g hGMpPos hGFit hGStride4 (by omega) hGSlotsLen hGAllFree
  refine X86.Entails.trans (by sep_perm : _ ⊢ (GroupAt x86VmResources vg g ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ hCollapse) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
  have hPbToNat : (BitVec.ofNat 64 g.physBytes).toNat = g.physBytes := by
    simp [BitVec.toNat_ofNat]; omega
  have hPbNe0 : (BitVec.ofNat 64 g.physBytes == 0#64) = false :=
    beq_false_of_ne fun h => by
      have ht := congrArg BitVec.toNat h
      rw [hPbToNat] at ht; simp [hPbVal] at ht; omega
  dsimp only [nfPostStepStrong]
  simp only [hPbNe0, Bool.false_eq_true, ↓reduceIte, hPbToNat]
  refine X86.Entails.trans ?_ (X86.sepConj_mono_left _ (X86.sepExists_intro _ st3))
  refine X86.Entails.trans ?_ (X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left
    ⟨⟨g.mapPages, rfl, hMp64,
      nf_callPost_mmap hgPos0 hgEq rfl (by simpa [st3, hGmMeta] using hPushInv.1)
        (x86VaBounds_pushFreeMeta hVa2) hGMpPos hSt0Rel⟩,
     fun m hnf0 hng0 => by
       have ⟨hnf1, hng1, hneG⟩ := hSt0Rel.fresh m hnf0 hng0
       refine ⟨?_, by dsimp only [st3, Pure.pushFreeMetaState, st2]; exact hng1⟩
       dsimp only [st3, Pure.pushFreeMetaState, st2]
       cases hR1 : st1.freeMetaRing with
       | nil => simpa using hneG
       | cons a l =>
         rw [hR1] at hnf1
         simp only [List.mem_append, List.mem_singleton, not_or]
         exact ⟨hnf1, hneG⟩⟩ X86.Entails.rfl))
  refine X86.Entails.trans ?_ (X86.sepConj_mono_left _ (X86.sepConj_mono
    (X86.pure_sepConj_intro_left ⟨by simpa [st3, hGmMeta] using hPushInv.1,
      x86VaBounds_pushFreeMeta hVa2⟩ X86.Entails.rfl)
    (X86.sepExists_intro _ (X86.ptsToUninit g.groupAddr g.physBytes))))
  refine X86.Entails.trans ?_ (X86.sepConj_mono_left _ (X86.sepConj_mono_right _
    (X86.pure_sepConj_intro_left
      ⟨X86.MunmapRegion.uninit g.groupAddr g.physBytes (by omega),
       by omega, hGAlign,
       by rw [hPbVal]; unfold AsmCore.PAGE_SIZE; omega,
       by rw [hPbVal]; exact hGVaLim⟩ X86.Entails.rfl)))
  have hGrps3 : st3.groups = st1.groups := rfl
  have hMa3 : st3.metaAreas = st1.metaAreas := rfl
  have hSec3 : st3.secret = st1.secret := rfl
  have hBrk3 : X86.brkOwn st3.brkStart st3.brkCur = X86.brkOwn st1.brkStart st1.brkCur := rfl
  rw [hGrps3, hMa3, hSec3, hBrk3]; sep_perm

/-- `B83 -> B47..B74 -> call 5 10 -> B89 -> B12` (`g.mapPages = 0`):
    loads `flags`, confirms `mapBytes = 0`, and delegates to `nf_b47_nested_wp`. -/
private theorem nf_b83_nested_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {physAvail slotsAvail : Nat}
    {st0 st1 : Pure.MallocngState} {gPos0 pPos' pidx poff : Nat}
    {g gM pg : Pure.GroupDesc} {v2 : Val} {F : X86.SepProp}
    (hSym1 : envCtx.symAddr 1 = pl.atomAddr malloc_contextAtomId)
    (hSym2 : envCtx.symAddr 2 = pl.atomAddr malloc_size_classesAtomId)
    (hSym6 : envCtx.symAddr 6 = pl.atomAddr malloc_contextAtomId + 16#64)
    (hgPos0 : gPos0 < st0.groups.length) (hgEq : g = st0.groups[gPos0]'hgPos0)
    (hvac1 : Pure.VacatedSlotState st1 pPos' pidx)
    (hVa1 : X86VaBounds st1)
    (hGmMeta : gM.metaAddr = g.metaAddr)
    (hGmGrp : gM.groupAddr = g.groupAddr)
    (hGmMap0 : gM.mapPages = 0)
    (hGMap0 : g.mapPages = 0)
    (hGAlign16 : g.groupAddr.toNat % 16 = 0)
    (hGAllFree : ∀ (j : Nat) (hj : j < g.slots.length), ∃ h3, g.slots[j]'hj = .free h3)
    (hGLast32 : g.lastIdx < 32)
    (hGSlotsLen : g.slots.length = g.lastIdx + 1)
    (hGStride4 : 4 ≤ g.stride)
    (hGNestedFit : 12 + (g.lastIdx + 1) * g.stride ≤ g.nestedBytes)
    (hGNested64 : g.nestedBytes ≤ 2 ^ 64)
    (hGAddr : g.groupAddr = pg.slotAddr pidx + BitVec.ofNat 64 (Pure.UNIT * poff))
    (hpidx_lt : pidx < pg.slots.length)
    (hPgEq : st1.groups[pPos']'hvac1.1 =
      { pg with slots := pg.slots.set pidx (.free (some (nestedCollapsedHdr3 pg pidx poff))) })
    (hPgSl : pg.slots[pidx]'hpidx_lt = .nestedGroup g.groupId g.nestedBytes poff)
    (hPgSc48 : pg.sc < 48)
    (hPoff255 : poff ≤ 255)
    (hPFit : 16 * poff + g.nestedBytes + 4 ≤ pg.stride)
    (hPStride64 : pg.stride ≤ 2 ^ 64)
    (hGNotFmr : g.metaAddr ∉ st1.freeMetaRing)
    (hGNotGrps : g.metaAddr ∉ st1.groups.map Pure.GroupDesc.metaAddr)
    (hGMa : ∃ ma ∈ st1.metaAreas, ∃ k < ma.carvedSlots,
      g.metaAddr = ma.base + BitVec.ofNat 64 (24 + 40 * k))
    (hGNe0 : g.metaAddr ≠ 0#64)
    (hSt0Rel : NfNestedSt0Rel st0 st1 g)
    (hRecCall : x86V4Arch.hasCall envCtx 5 ccSysv6Ret2
      { cc := ccSysv6Ret2
        pre := fun args =>
          |==> (match args with
          | .int .w64 aMeta :: .int .w64 aIdx :: _ =>
            ⌜aMeta = pg.metaAddr ∧ aIdx = BitVec.ofNat 64 pidx⌝ ∗
            VacatedHeapInv x86VmResources vg pl physAvail slotsAvail st1 pPos' pidx
          | _ => ⌜False⌝)
        post := fun _ rets => nfPostStepStrong vg pl physAvail slotsAvail st1 pPos' hvac1.1 rets }) :
    (RODataAtomLoaded malloc_size_classesAtom pl ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st1 ∗
     MetaSlot gM ∗
     GroupAt x86VmResources vg g ∗
     sepList MetaSlot st1.groups ∗
     GroupAt x86VmResources vg pg ∗
     sepList (GroupAt x86VmResources vg) (st1.groups.take pPos' ++ st1.groups.drop (pPos' + 1)) ∗
     sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
     FreeMetaRingSep st1.freeMetaRing ∗
     X86.brkOwn st1.brkStart st1.brkCur ∗
     SlabPool x86VmResources vg physAvail slotsAvail ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab
        (fun rets => |==> (nfPostStepStrong vg pl physAvail slotsAvail st0 gPos0 hgPos0 rets ∗ F))
        (fun rets => |==> (nfPostStepStrong vg pl physAvail slotsAvail st0 gPos0 hgPos0 rets ∗ F))
        onExit 83 [.int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.metaAddr, v2] := by
  let flags := Pure.packMetaFlags gM.lastIdx gM.freeable gM.sc gM.mapPages
  have hGmOpen : MetaSlot gM =
      (X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗
       (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full gM.prevMeta ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full gM.nextMeta ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full gM.groupAddr ∗
        X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full gM.availMask ∗
        X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full gM.freedMask)) := by
    unfold MetaSlot X86.ptsToU64; rw [hGmMeta]
    have h32 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS = g.metaAddr + 32#64 := rfl
    rw [h32]; sep_perm
  rw [hGmOpen]
  wp_erased_enter; repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := g.metaAddr + 32#64) (dq := .full) (bs := AsmCore.leBytes64 flags)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  repeat wp_erased_pure
  wp_erased_term
  have hHi0 : (flags &&& 0xfffffffffffff000#64) = 0#64 := by
    dsimp only [flags]; rw [packMetaFlags_mapBytes, hGmMap0]
  simp only [hHi0, beq_self_eq_true, ↓reduceIte]
  refine X86.Entails.trans (by rw [hGmOpen]; sep_perm :
    _ ⊢ (RODataAtomLoaded malloc_size_classesAtom pl ∗
         AllocCtx (pl.atomAddr malloc_contextAtomId) st1 ∗
         MetaSlot gM ∗
         GroupAt x86VmResources vg g ∗
         sepList MetaSlot st1.groups ∗
         GroupAt x86VmResources vg pg ∗
         sepList (GroupAt x86VmResources vg) (st1.groups.take pPos' ++ st1.groups.drop (pPos' + 1)) ∗
         sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
         FreeMetaRingSep st1.freeMetaRing ∗
         X86.brkOwn st1.brkStart st1.brkCur ∗
         SlabPool x86VmResources vg physAvail slotsAvail ∗ F)) ?_
  exact nf_b47_nested_wp hSym1 hSym2 hSym6 hgPos0 hgEq hvac1 hVa1 hGmMeta hGmGrp hGMap0 hGAlign16
    hGAllFree hGLast32 hGSlotsLen hGStride4 hGNestedFit hGNested64 hGAddr hpidx_lt hPgEq hPgSl
    hPgSc48 hPoff255 hPFit hPStride64 hGNotFmr hGNotGrps hGMa hGNe0 hSt0Rel hRecCall

/-- `B20 -> B83`: atomically subtracts `lastIdx + 1` from `ctx.usage_by_class[sc]` and
    branches to `B83`. -/
private theorem nf_b20_usage_wp {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {st : Pure.MallocngState} {sc lastIdx : Nat} {gMeta : BitVec 64} {v2 : Val} {F : X86.SepProp}
    (hSc48 : sc < 48) (hUsageLen : st.usageByClass.length = 48) (hLast32 : lastIdx < 32)
    (hToB83 :
      let u' := st.usageByClass.set sc
        (st.usageByClass[sc]'(by omega) - BitVec.ofNat 64 (lastIdx + 1))
      (AllocCtx (pl.atomAddr malloc_contextAtomId) { st with usageByClass := u' } ∗ F) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab post post onExit 83
          [.int .w64 (BitVec.ofNat 64 sc), .int .w64 gMeta, v2]) :
    (AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab post post onExit 20
        [.int .w64 (BitVec.ofNat 64 sc),
         .int .w64 (BitVec.signExtend 64 (BitVec.ofNat 32 sc)),
         .int .w64 gMeta,
         .int .w64 (pl.atomAddr malloc_contextAtomId),
         v2,
         .int .w64 (BitVec.ofNat 64 lastIdx)] := by
  have hScU : sc < st.usageByClass.length := by omega
  obtain ⟨Fctx, hCtxOpen, hCtxClose⟩ := allocCtx_focus_usage (pl.atomAddr malloc_contextAtomId) st hScU
  rw [hCtxOpen]
  simp only [X86.sepConj_assoc]
  have hAddrEq : pl.atomAddr malloc_contextAtomId +
      (BitVec.signExtend 64 (BitVec.ofNat 32 sc) <<< 3) + 0x1d0#64 =
      pl.atomAddr malloc_contextAtomId + 464#64 + BitVec.ofNat 64 (8 * sc) := by
    have hAll : ∀ s : Fin 48, BitVec.signExtend 64 (BitVec.ofNat 32 s.1) <<< 3 = BitVec.ofNat 64 (8 * s.1) := by decide
    rw [hAll ⟨sc, hSc48⟩]; bv_omega
  have hDeltaEq : BitVec.signExtend 64 (BitVec.ofNat 32 lastIdx + 1#32) =
      BitVec.ofNat 64 (lastIdx + 1) := by
    have hAll : ∀ l : Fin 32,
        BitVec.signExtend 64 (BitVec.ofNat 32 l.1 + 1#32) = BitVec.ofNat 64 (l.1 + 1) := by decide
    exact hAll ⟨lastIdx, hLast32⟩
  wp_erased_enter; repeat wp_erased_pure
  refine nf_rmw_sub64
    (a := pl.atomAddr malloc_contextAtomId + 464#64 + BitVec.ofNat 64 (8 * sc))
    (oldV := st.usageByClass[sc]'hScU) (deltaV := BitVec.ofNat 64 (lastIdx + 1))
    (by simp [envGet, List.getD, Option.getD_some, Val.as64, hAddrEq])
    (by
      have hAlias : L2.Fact.resolveAlias [] (L2.Fact.resolveAlias [] (L2.Fact.resolveAlias [] 0)) = 0 := rfl
      simp [envGet, List.getD, hAlias, W.bits, BitVec.truncate, hDeltaEq]) ?_
  wp_erased_steps; wp_erased_term
  refine X86.Entails.trans ?_ hToB83
  rw [← X86.sepConj_assoc, hCtxClose]; exact X86.Entails.rfl

/-- `B82 -> {B43 -> B20 -> B83 | B83}`: loads `g.sc` (`[g + 32]` u16), subtracts `g.lastIdx + 1`
    from `ctx.usage_by_class[g.sc]` if `g.sc < 48`, and jumps to `B83`. -/
private theorem nf_b82_usage_wp {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {gM : Pure.GroupDesc} {st : Pure.MallocngState} {v2 : Val} {F : X86.SepProp}
    (hUsageLen : st.usageByClass.length = 48)
    (hSc64 : gM.sc < 64) (hLast32 : gM.lastIdx < 32)
    (hToB83 :
      let u' := if hsc : gM.sc < 48 then
        st.usageByClass.set gM.sc
          (st.usageByClass[gM.sc]'(by omega) - BitVec.ofNat 64 (gM.lastIdx + 1))
        else st.usageByClass
      (MetaSlot gM ∗ AllocCtx (pl.atomAddr malloc_contextAtomId) { st with usageByClass := u' } ∗ F) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab post post onExit 83
          [.int .w64 (BitVec.ofNat 64 gM.sc), .int .w64 gM.metaAddr, v2]) :
    (MetaSlot gM ∗ AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab post post onExit 82
        [.int .w64 gM.metaAddr, .int .w64 (pl.atomAddr malloc_contextAtomId), v2] := by
  let flags := Pure.packMetaFlags gM.lastIdx gM.freeable gM.sc gM.mapPages
  have hGmOpen : MetaSlot gM =
      (X86.ptsTo (gM.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗
       (X86.ptsToU64 (gM.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full gM.prevMeta ∗
        X86.ptsToU64 (gM.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full gM.nextMeta ∗
        X86.ptsToU64 (gM.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full gM.groupAddr ∗
        X86.ptsToU32 (gM.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full gM.availMask ∗
        X86.ptsToU32 (gM.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full gM.freedMask)) := by
    unfold MetaSlot X86.ptsToU64
    have h32 : gM.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS = gM.metaAddr + 32#64 := rfl
    rw [h32]; sep_perm
  rw [hGmOpen]
  wp_erased_enter; repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (gM.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗ _)) ?_
  refine nf_load_u64_lo16 (base := gM.metaAddr + 32#64) (dq := .full) (v := flags)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64]) ?_
  repeat wp_erased_pure
  wp_erased_term
  have hScExt32 : BitVec.truncate 32 (bvInsertBits 0 16 (BitVec.zeroExtend 64 (flags.truncate 16))
      (BitVec.zeroExtend 64 (flags.truncate 16 >>> 6))) &&& 63#32 = BitVec.ofNat 32 gM.sc := by
    simpa [W.bits] using packMetaFlags_sc_insert16 (lastIdx := gM.lastIdx) (freeable := gM.freeable)
      (sc := gM.sc) (mapPages := gM.mapPages) hLast32 hSc64
  have hScExt : BitVec.zeroExtend 64 (BitVec.ofNat 32 gM.sc) = BitVec.ofNat 64 gM.sc := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  have h47 : BitVec.truncate 32 47#64 = 47#32 := rfl
  by_cases hSc48 : gM.sc < 48
  · have hSle : BitVec.sle (BitVec.ofNat 32 gM.sc) 47#32 = true := by
      have hAll : ∀ s : Fin 48, BitVec.sle (BitVec.ofNat 32 s.1) 47#32 = true := by decide
      exact hAll ⟨gM.sc, hSc48⟩
    simp only [hScExt32, hScExt, h47, hSle, ↓reduceIte]
    -- B43: load `[gM.metaAddr + 32]` u8, extract `lastIdx`, jump to `B20`
    wp_erased_enter; repeat wp_erased_pure
    refine nf_load_u64_lo8 (base := gM.metaAddr + 32#64) (dq := .full) (v := flags)
      (by simp [envGet, List.getD, Option.getD_some, Val.as64]) ?_
    repeat wp_erased_pure
    wp_erased_term
    have hLastEq : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (flags.truncate 8) &&& 31#32) =
        BitVec.ofNat 64 gM.lastIdx := by
      have h := packMetaFlags_lastIdx (lastIdx := gM.lastIdx) (freeable := gM.freeable)
        (sc := gM.sc) (mapPages := gM.mapPages) hLast32
      have h8 : BitVec.zeroExtend 32 (flags.truncate 8) &&& 31#32 = BitVec.zeroExtend 32 (BitVec.ofNat 8 gM.lastIdx) := by
        rw [← h]
        have hAll : ∀ b : BitVec 8, BitVec.zeroExtend 32 b &&& 31#32 = BitVec.zeroExtend 32 (b &&& 31#8) := by
          intro b; apply BitVec.eq_of_getLsbD_eq; intro i hi
          by_cases h8i : i < 8
          · simp [h8i, hi]
          · simp [hi]
        exact hAll _
      rw [h8]; apply BitVec.eq_of_toNat_eq; simp; omega
    have hScTr32 : BitVec.truncate 32 (BitVec.ofNat 64 gM.sc) = BitVec.ofNat 32 gM.sc := by
      apply BitVec.eq_of_toNat_eq; simp
    simp only [hLastEq, hScTr32]
    refine X86.Entails.trans (by rw [hGmOpen]; sep_perm :
      _ ⊢ (AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗ (MetaSlot gM ∗ F))) ?_
    refine nf_b20_usage_wp hSc48 hUsageLen hLast32 ?_
    dsimp only at hToB83; simp only [hSc48, ↓reduceDIte] at hToB83
    exact X86.Entails.trans (by sep_perm) hToB83
  · have hSleF : BitVec.sle (BitVec.ofNat 32 gM.sc) 47#32 = false := by
      have hAll : ∀ s : Fin 64, 48 ≤ s.1 → BitVec.sle (BitVec.ofNat 32 s.1) 47#32 = false := by decide
      exact hAll ⟨gM.sc, hSc64⟩ (Nat.le_of_not_lt hSc48)
    simp only [hScExt32, hScExt, h47, hSleF, Bool.false_eq_true, ↓reduceIte]
    refine X86.Entails.trans (by rw [hGmOpen]; sep_perm :
      _ ⊢ (MetaSlot gM ∗ AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗ F)) ?_
    dsimp only at hToB83; simp only [hSc48, ↓reduceDIte] at hToB83; exact hToB83

/-- `B81 -> {B37 -> B82 | B82}`: clears `g.nextMeta := 0` and `g.prevMeta := 0`, and if
    `oldHead == g.metaAddr` activates the new ring head via `nf_b37_activate_wp`, then
    proceeds to `B82`. -/
private theorem nf_b81_clear_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {g : Pure.GroupDesc} {st : Pure.MallocngState} {oldHead : BitVec 64} {v3 : Val} {F : X86.SepProp}
    (hSc48 : g.sc < 48)
    (hHeadInfo : oldHead = g.metaAddr →
      ∀ (hAddr : BitVec 64), activeRingHead st g.sc = hAddr → hAddr ≠ 0#64 →
      ∃ (hPos : Nat) (hhPos : hPos < st.groups.length),
        let hg := st.groups[hPos]'hhPos
        hg.metaAddr = hAddr ∧ hg.availMask = 0#32 ∧ hg.activeIdx < 32 ∧
        ((hg.freedMask &&& (0#32 - (2#32 <<< BitVec.zeroExtend 32 (BitVec.ofNat 8 hg.activeIdx)))) =
          (hg.freedMask &&& ~~~Pure.fullSlotMask32 hg.activeIdx)) ∧
        ((hg.freedMask &&& ((2#32 <<< BitVec.zeroExtend 32 (BitVec.ofNat 8 hg.activeIdx)) - 1#32)) =
          (hg.freedMask &&& Pure.fullSlotMask32 hg.activeIdx)))
    (hToB82NoAct : (oldHead ≠ g.metaAddr ∨ activeRingHead st g.sc = 0#64) →
      ∀ (v3' : Val),
      (MetaSlot { g with prevMeta := 0#64, nextMeta := 0#64 } ∗
       AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
       sepList MetaSlot st.groups ∗
       sepList (GroupAt x86VmResources vg) st.groups ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab post post onExit 82
        [.int .w64 g.metaAddr, .int .w64 (pl.atomAddr malloc_contextAtomId), v3'])
    (hToB82Act : oldHead = g.metaAddr →
      ∀ (hPos : Nat) (hhPos : hPos < st.groups.length) (v3' : Val),
      let hg := st.groups[hPos]'hhPos
      let mask := Pure.fullSlotMask32 hg.activeIdx
      let hg' : Pure.GroupDesc := { hg with
        availMask := hg.freedMask &&& mask
        freedMask := hg.freedMask &&& ~~~mask }
      let st' : Pure.MallocngState := { st with groups := st.groups.set hPos hg' }
      activeRingHead st g.sc = hg.metaAddr → hg.metaAddr ≠ 0#64 →
      (MetaSlot { g with prevMeta := 0#64, nextMeta := 0#64 } ∗
       AllocCtx (pl.atomAddr malloc_contextAtomId) st' ∗
       sepList MetaSlot st'.groups ∗
       sepList (GroupAt x86VmResources vg) st'.groups ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab post post onExit 82
        [.int .w64 g.metaAddr, .int .w64 (pl.atomAddr malloc_contextAtomId), v3']) :
    (MetaSlot g ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
     sepList MetaSlot st.groups ∗
     sepList (GroupAt x86VmResources vg) st.groups ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab post post onExit 81
        [.int .w64 oldHead, .int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.metaAddr,
         .int .w64 (pl.atomAddr malloc_contextAtomId), v3] := by
  obtain ⟨Fm, hMOpen, hMClose⟩ := metaSlot_focus_links g
  rw [hMOpen]
  wp_erased_enter; repeat wp_erased_pure
  -- `[g + 8] := 0`
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 g.nextMeta) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
    (a := g.metaAddr + 8#64)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  change (X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 0#64) ∗ _) ⊢ _
  repeat wp_erased_pure
  -- `[g + 0] := 0`
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo g.metaAddr .full (AsmCore.leBytes64 g.prevMeta) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
    (a := g.metaAddr)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  change (X86.ptsTo g.metaAddr .full (AsmCore.leBytes64 0#64) ∗ _) ⊢ _
  repeat wp_erased_pure
  wp_erased_term
  let g0 : Pure.GroupDesc := { g with prevMeta := 0#64, nextMeta := 0#64 }
  have hRepackG0 :
      (X86.ptsTo g.metaAddr .full (AsmCore.leBytes64 0#64) ∗
       X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 0#64) ∗ Fm) = MetaSlot g0 :=
    hMClose 0#64 0#64
  by_cases hEq : g.metaAddr = oldHead
  · have hBeq : (g.metaAddr == oldHead) = true := beq_iff_eq.mpr hEq
    simp only [hBeq, ↓reduceIte]
    refine X86.Entails.trans (by rw [← hRepackG0]; sep_perm :
      _ ⊢ (AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
           sepList MetaSlot st.groups ∗
           sepList (GroupAt x86VmResources vg) st.groups ∗ (MetaSlot g0 ∗ F))) ?_
    refine nf_b37_activate_wp hSc48 (hHeadInfo hEq.symm)
      (fun hEm => X86.Entails.trans (by sep_perm) (hToB82NoAct (Or.inr hEm) v3))
      (fun hPos hhPos v3' hHd hNe =>
        X86.Entails.trans (by sep_perm) (hToB82Act hEq.symm hPos hhPos v3' hHd hNe))
  · have hNe : (g.metaAddr == oldHead) = false := beq_false_of_ne hEq
    simp only [hNe, Bool.false_eq_true, ↓reduceIte]
    refine X86.Entails.trans (by rw [← hRepackG0]; sep_perm :
      _ ⊢ (MetaSlot g0 ∗ AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
           sepList MetaSlot st.groups ∗ sepList (GroupAt x86VmResources vg) st.groups ∗ F)) ?_
    exact hToB82NoAct (Or.inl (Ne.symm hEq)) v3

/-! ### 5.1 Unified Post-Unlink `B83` Dispatcher & `B11` Keep-in-Ring Helper -/

private theorem nodup_getElem_inj {α : Type} {xs : List α} (hnd : xs.Nodup)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length)
    (heq : xs[i]'hi = xs[j]'hj) : i = j := by
  induction xs generalizing i j with
  | nil => nomatch hi
  | cons a rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj)) hnot
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq.symm ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi)) hnot
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (ih hnd' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

private theorem dequeueGroupMap_of_not_mem (gid0 : Nat) (restAddrs : List (BitVec 64))
    (rest : List Nat) (x : Pure.GroupDesc) (hne : x.groupId ≠ gid0) (hnot : x.groupId ∉ rest) :
    Pure.dequeueGroupMap gid0 restAddrs rest x = x := by
  unfold Pure.dequeueGroupMap
  have h1 : (x.groupId == gid0) = false := beq_false_of_ne hne
  have h2 : rest.findIdx? (fun id => id == x.groupId) = none := by
    rw [List.findIdx?_eq_none_iff]
    intro id hid
    simp only [beq_eq_false_iff_ne]
    exact fun h => hnot (h ▸ hid)
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  split
  · next h =>
    have := List.findIdx?_eq_some_iff_getElem.mp h
    exact absurd (by rw [← beq_iff_eq.mp this.2.1]; exact List.getElem_mem this.1) hnot
  · rfl

private theorem nf_b83_after_unlink_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {physAvail slotsAvail : Nat}
    {st0 : Pure.MallocngState} {gPos0 idx : Nat}
    {gM : Pure.GroupDesc} {optRIdx : Option Nat} {usage' : List (BitVec 64)}
    {stSp : Pure.MallocngState} {v2 : Val} {F : X86.SepProp}
    (hSym1 : envCtx.symAddr 1 = pl.atomAddr malloc_contextAtomId)
    (hSym2 : envCtx.symAddr 2 = pl.atomAddr malloc_size_classesAtomId)
    (hSym3 : envCtx.symAddr 3 = pl.atomAddr malloc_contextAtomId + 848#64)
    (hSym4 : envCtx.symAddr 4 = pl.atomAddr malloc_contextAtomId + 912#64)
    (hSym6 : envCtx.symAddr 6 = pl.atomAddr malloc_contextAtomId + 16#64)
    (hvac : Pure.VacatedSlotState st0 gPos0 idx)
    (hVa0 : X86VaBounds st0)
    (hall : (1#32 <<< idx) +
      ((st0.groups[gPos0]'hvac.1).freedMask ||| (st0.groups[gPos0]'hvac.1).availMask) =
      Pure.fullSlotMask32 (st0.groups[gPos0]'hvac.1).lastIdx)
    (hGmMeta : gM.metaAddr = (st0.groups[gPos0]'hvac.1).metaAddr)
    (hGmGrp : gM.groupAddr = (st0.groups[gPos0]'hvac.1).groupAddr)
    (hGmLast : gM.lastIdx = (st0.groups[gPos0]'hvac.1).lastIdx)
    (hGmFreeable : gM.freeable = (st0.groups[gPos0]'hvac.1).freeable)
    (hGmSc : gM.sc = (st0.groups[gPos0]'hvac.1).sc)
    (hGmMap : gM.mapPages = (st0.groups[gPos0]'hvac.1).mapPages)
    (hopt : match optRIdx with
      | none => (st0.groups[gPos0]'hvac.1).sc = Pure.MMAP_SC ∨
          ∀ (hsc : (st0.groups[gPos0]'hvac.1).sc < st0.activeRings.length),
            (st0.groups[gPos0]'hvac.1).groupId ∉ st0.activeRings[(st0.groups[gPos0]'hvac.1).sc]'hsc
      | some rIdx =>
          (st0.groups[gPos0]'hvac.1).sc < 48 ∧
          ∃ (hsc : (st0.groups[gPos0]'hvac.1).sc < st0.activeRings.length)
            (hrIdx : rIdx < (st0.activeRings[(st0.groups[gPos0]'hvac.1).sc]'hsc).length),
            (st0.activeRings[(st0.groups[gPos0]'hvac.1).sc]'hsc)[rIdx]'hrIdx =
              (st0.groups[gPos0]'hvac.1).groupId)
    (husage : NfUsageOk st0 (st0.groups[gPos0]'hvac.1) usage')
    (hStSp :
      let stBase := Pure.unlinkAndEraseMmapGroupState st0 gPos0 optRIdx usage'
      stSp = stBase ∨
      ∃ (hPos : Nat) (hhPos : hPos < stBase.groups.length) (rest : List Nat),
        let hg := stBase.groups[hPos]'hhPos
        let mask := Pure.fullSlotMask32 hg.activeIdx
        let hg' : Pure.GroupDesc := { hg with availMask := hg.freedMask &&& mask, freedMask := hg.freedMask &&& ~~~mask }
        (st0.groups[gPos0]'hvac.1).sc < 48 ∧
        stBase.activeRings[(st0.groups[gPos0]'hvac.1).sc]? = some (hg.groupId :: rest) ∧
        hg.availMask = 0#32 ∧
        stSp = { stBase with groups := stBase.groups.set hPos hg' })
    (hRecAll : ∀ (st1 : Pure.MallocngState) (pPos' pidx : Nat)
        (hvac1 : Pure.VacatedSlotState st1 pPos' pidx),
        let pg1 := st1.groups[pPos']'hvac1.1
        (st0.groups[gPos0]'hvac.1).sc < pg1.sc → pg1.sc < 48 →
        x86V4Arch.hasCall envCtx 5 ccSysv6Ret2
          { cc := ccSysv6Ret2
            pre := fun args =>
              |==> (match args with
              | .int .w64 aMeta :: .int .w64 aIdx :: _ =>
                ⌜aMeta = pg1.metaAddr ∧ aIdx = BitVec.ofNat 64 pidx⌝ ∗
                VacatedHeapInv x86VmResources vg pl physAvail slotsAvail st1 pPos' pidx
              | _ => ⌜False⌝)
            post := fun _ rets => nfPostStepStrong vg pl physAvail slotsAvail st1 pPos' hvac1.1 rets }) :
    let g := st0.groups[gPos0]'hvac.1
    (RODataAtomLoaded malloc_size_classesAtom pl ∗
     MetaSlot gM ∗
     GroupAt x86VmResources vg g ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) stSp ∗
     sepList MetaSlot stSp.groups ∗
     sepList (GroupAt x86VmResources vg) stSp.groups ∗
     sepList (MetaAreaAt x86VmResources vg stSp.secret) stSp.metaAreas ∗
     FreeMetaRingSep stSp.freeMetaRing ∗
     X86.brkOwn stSp.brkStart stSp.brkCur ∗
     SlabPool x86VmResources vg physAvail slotsAvail ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab
        (fun rets => |==> (nfPostStepStrong vg pl physAvail slotsAvail st0 gPos0 hvac.1 rets ∗ F))
        (fun rets => |==> (nfPostStepStrong vg pl physAvail slotsAvail st0 gPos0 hvac.1 rets ∗ F))
        onExit 83 [.int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.metaAddr, v2] := by
  intro g
  have vrf0 := extract_vacatedRingFacts hvac
  have husage_len : usage'.length = 48 := by
    rcases husage with ⟨_, _, rfl⟩ | ⟨_, rfl⟩
    · simp [vrf0.husage_len]
    · exact vrf0.husage_len
  have hua0 : g.userAllocCount = 0 := userAllocCount_eq_zero_of_all_free hvac hall
  have hDeqCore : ∀ (gid : Nat) (ra : List (BitVec 64)) (r : List Nat) (x : Pure.GroupDesc),
      (Pure.dequeueGroupMap gid ra r x).groupId = x.groupId ∧
      (Pure.dequeueGroupMap gid ra r x).sc = x.sc ∧
      (Pure.dequeueGroupMap gid ra r x).userAllocCount = x.userAllocCount := by
    intro gid ra r x; unfold Pure.dequeueGroupMap
    split; exact ⟨rfl, rfl, rfl⟩; split <;> exact ⟨rfl, rfl, rfl⟩
  have hFilterEraseZero : ∀ (p : Pure.GroupDesc → Bool) (gs : List Pure.GroupDesc) (i : Nat)
      (hi : i < gs.length), (gs[i]'hi).userAllocCount = 0 →
      (((Pure.eraseAt gs i).filter p).map Pure.GroupDesc.userAllocCount).sum =
      ((gs.filter p).map Pure.GroupDesc.userAllocCount).sum := by
    intro p gs i hi hz
    induction gs generalizing i with
    | nil => nomatch hi
    | cons a tl ih =>
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero] at hz
        simp only [Pure.eraseAt, List.take_zero, List.drop_succ_cons, List.drop_zero,
          List.nil_append, List.filter_cons]
        cases p a <;> simp [hz]
      | succ k =>
        simp only [List.getElem_cons_succ] at hz
        have hErCons : Pure.eraseAt (a :: tl) (k + 1) = a :: Pure.eraseAt tl k := rfl
        rw [hErCons, List.filter_cons, List.filter_cons]
        cases p a <;> simp [ih k (Nat.lt_of_succ_lt_succ hi) hz]
  have hFilterMapEq : ∀ (f : Pure.GroupDesc → Pure.GroupDesc) (p : Pure.GroupDesc → Bool)
      (gs : List Pure.GroupDesc),
      (∀ x, p (f x) = p x ∧ (f x).userAllocCount = x.userAllocCount) →
      (((gs.map f).filter p).map Pure.GroupDesc.userAllocCount).sum =
      ((gs.filter p).map Pure.GroupDesc.userAllocCount).sum := by
    intro f p gs hf
    induction gs with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.map_cons, List.filter_cons, (hf a).1]
      cases p a <;> simp [(hf a).2, ih]
  have hAllFree := (Pure.vacated_all_slots_free hvac hall).1
  have hGwfW : ∃ (req0 off0 : Nat), Pure.GroupWf (Pure.withDummyUserAlloc st0 gPos0 idx req0 off0)
      { g with slots := g.slots.set idx (.userAlloc st0.nextAllocId req0 off0) } := by
    obtain ⟨hgPos, hidx, hdr3, req0, off0, hsl_free, hinv_w⟩ := hvac
    refine ⟨req0, off0, ?_⟩
    let gw : Pure.GroupDesc := { g with slots := g.slots.set idx (.userAlloc st0.nextAllocId req0 off0) }
    have hwd : Pure.withDummyUserAlloc st0 gPos0 idx req0 off0 =
        { st0 with nextAllocId := st0.nextAllocId + 1, groups := st0.groups.set gPos0 gw } := by
      unfold Pure.withDummyUserAlloc; simp [List.getElem?_eq_getElem hgPos, g, gw]
    have hmem : gw ∈ (Pure.withDummyUserAlloc st0 gPos0 idx req0 off0).groups := by
      rw [hwd]; exact List.mem_of_getElem (i := gPos0) (h := by simp [hgPos]) (by simp)
    exact hinv_w.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 gw hmem
  obtain ⟨_, _, hGwf⟩ := hGwfW
  have hGAlign16_0 : g.groupAddr.toNat % 16 = 0 := hGwf.2.2.2.2.1
  have hGScValid : g.sc < 48 ∨ g.sc = Pure.MMAP_SC := hGwf.2.2.2.2.2.2.2.2.1
  have hGSc64 : g.sc < 64 := by
    rcases hGScValid with h | h
    · omega
    · unfold Pure.MMAP_SC at h; omega
  have hGSlotsLen : g.slots.length = g.lastIdx + 1 := vrf0.hslots_len
  have hGStride4 : 4 ≤ g.stride := by
    have h16 : ∀ s : Fin 48, 16 ≤ Pure.sizeClassStride s.1 := by decide
    unfold Pure.GroupDesc.stride Pure.groupStride
    split
    · next hsc =>
      split
      · next h1 =>
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
        omega
      · exact Nat.le_trans (by decide) (h16 ⟨g.sc, hsc⟩)
    · next hsc =>
      have h63 : g.sc = Pure.MMAP_SC := by rcases hGScValid with h | h; exact absurd h hsc; exact h
      have hmp : 0 < g.mapPages := (hGwf.2.2.2.2.2.2.2.2.2.1 h63).2.1
      omega
  by_cases hMp : 0 < g.mapPages
  · -- Case 1: Mmap group (`0 < g.mapPages`) -> `nf_b83_mmap_wp`
    have hErase := Pure.unlinkAndEraseMmapGroup_inv hvac hall hMp hopt husage_len
    dsimp only at hErase
    let stBase := Pure.unlinkAndEraseMmapGroupState st0 gPos0 optRIdx usage'
    have hVaBase : X86VaBounds stBase := x86VaBounds_unlinkAndEraseMmapGroup hVa0
    have hGVa : g.groupAddr.toNat + g.mapPages * 4096 ≤ X86_USER_VA_LIMIT.toNat := by
      have h := (hVa0.2.1 g (List.getElem_mem hvac.1)).2
      simpa [hMp, Pure.GroupDesc.physBytes] using h
    have hMpProps := hGwf.2.2.2.2.2.2.2.2.2.2.2.1 hMp
    dsimp only at hMpProps
    have hGAlign : g.groupAddr.toNat % AsmCore.PAGE_SIZE = 0 := by
      simpa [AsmCore.PAGE_SIZE] using hMpProps.2.2.1
    have hGMpLim : g.mapPages * 4096 ≤ Pure.PURE_USER_VA_LIMIT := by
      have := hMpProps.2.2.2.2; omega
    have hGFit : 16 + (g.lastIdx + 1) * g.stride ≤ g.mapPages * 4096 :=
      hMpProps.2.2.2.1
    have hMetaSub : ∀ m, m ∉ st0.groups.map Pure.GroupDesc.metaAddr →
        m ∉ stBase.groups.map Pure.GroupDesc.metaAddr := by
      intro m hm hmem
      apply hm
      unfold stBase Pure.unlinkAndEraseMmapGroupState at hmem
      rw [List.getElem?_eq_getElem hvac.1] at hmem; dsimp only at hmem
      cases optRIdx with
      | none =>
        rcases List.mem_map.mp hmem with ⟨x, hx, rfl⟩
        exact List.mem_map.mpr ⟨x, (Pure.eraseAt_sublist _ _).subset hx, rfl⟩
      | some rIdx =>
        rcases List.mem_map.mp hmem with ⟨x, hx, rfl⟩
        rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        have hEqM : ∀ ra r, (Pure.dequeueGroupMap g.groupId ra r y).metaAddr = y.metaAddr := by
          intro ra r; unfold Pure.dequeueGroupMap; split
          · rfl
          · split <;> rfl
        rw [hEqM]
        exact List.mem_map.mpr ⟨y, (Pure.eraseAt_sublist _ _).subset hy, rfl⟩
    have hBaseFields :
        stBase.initDone = 1 ∧
        stBase.availMetaAreas = st0.availMetaAreas ∧
        stBase.availMetaAreaBrk = st0.availMetaAreaBrk ∧
        stBase.brkStart = st0.brkStart ∧
        stBase.nextGroupId = st0.nextGroupId ∧
        stBase.availMetaCount = st0.availMetaCount ∧
        stBase.groups.length + stBase.freeMetaRing.length + 1 =
          st0.groups.length + st0.freeMetaRing.length := by
      unfold stBase Pure.unlinkAndEraseMmapGroupState
      rw [List.getElem?_eq_getElem hvac.1]
      have hErLen : (Pure.eraseAt st0.groups gPos0).length = st0.groups.length - 1 :=
        Pure.eraseAt_length hvac.1
      have hLenPos : 0 < st0.groups.length := by have := hvac.1; omega
      cases optRIdx <;> exact ⟨vrf0.hinit1, rfl, rfl, rfl, rfl, rfl, by simp [hErLen]; omega⟩
    have hPoolBase : ∀ k, Pure.PoolStructInvWithInFlight st0 k →
        Pure.PoolStructInvWithInFlight stBase (k + 1) := fun k hp0 => by
      have h := Pure.PoolStructInvWithInFlight_eraseMmapGroup (optRIdx := optRIdx)
        hp0 vrf0.hgid_nd hvac.1 hua0
        (by
          cases optRIdx with
          | none => trivial
          | some rIdx =>
            rcases hopt with ⟨_, hsc, hrIdx, hrEq⟩
            have hgetD : st0.activeRings.getD (st0.groups[gPos0]'hvac.1).sc [] =
                st0.activeRings[(st0.groups[gPos0]'hvac.1).sc]'hsc := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsc, Option.getD_some]
            exact ⟨hsc, by rw [hgetD]; exact hrIdx,
              by simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsc, Option.getD_some]; exact hrEq⟩)
        husage
      simpa [stBase, unlinkAndEraseMmapGroupState_eq_eraseMmapGroupState] using h.1
    have hCountsBase : UserAllocCountsEq stBase st0 := by
      unfold stBase Pure.unlinkAndEraseMmapGroupState
      rw [List.getElem?_eq_getElem hvac.1]; dsimp only
      cases optRIdx with
      | none =>
        refine ⟨hFilterEraseZero _ st0.groups gPos0 hvac.1 hua0,
          hFilterEraseZero _ st0.groups gPos0 hvac.1 hua0,
          fun _ => hFilterEraseZero _ st0.groups gPos0 hvac.1 hua0⟩
      | some rIdx =>
        refine ⟨(hFilterMapEq _ _ _ fun x => ⟨by simp [(hDeqCore _ _ _ x).2.1], (hDeqCore _ _ _ x).2.2⟩).trans
            (hFilterEraseZero _ st0.groups gPos0 hvac.1 hua0),
          (hFilterMapEq _ _ _ fun x => ⟨by simp [(hDeqCore _ _ _ x).2.1], (hDeqCore _ _ _ x).2.2⟩).trans
            (hFilterEraseZero _ st0.groups gPos0 hvac.1 hua0),
          fun _ => (hFilterMapEq _ _ _ fun x => ⟨by simp [(hDeqCore _ _ _ x).1, (hDeqCore _ _ _ x).2.1], (hDeqCore _ _ _ x).2.2⟩).trans
            (hFilterEraseZero _ st0.groups gPos0 hvac.1 hua0)⟩
    have hGErasedBase : ∀ x ∈ stBase.groups, x.groupId ≠ g.groupId := by
      have hErNe : ∀ y ∈ Pure.eraseAt st0.groups gPos0, y.groupId ≠ g.groupId := by
        intro y hy heq
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
        have hErLen : (Pure.eraseAt st0.groups gPos0).length = st0.groups.length - 1 := Pure.eraseAt_length hvac.1
        by_cases hlt : j < gPos0
        · have hj0 : j < st0.groups.length := by omega
          rw [Pure.getElem_eraseAt_lt st0.groups hj0 hvac.1 hlt] at heq
          have hjeq := nodup_getElem_inj vrf0.hgid_nd
            (by rw [List.length_map]; exact hj0) (by rw [List.length_map]; exact hvac.1)
            (by simp only [List.getElem_map]; exact heq)
          omega
        · have hj1 : j + 1 < st0.groups.length := by omega
          have hgt : gPos0 < j + 1 := by omega
          have hget := Pure.getElem_eraseAt_gt st0.groups hj1 hvac.1 hgt (by simpa using hj)
          simp only [Nat.add_sub_cancel] at hget
          rw [hget] at heq
          have hjeq := nodup_getElem_inj vrf0.hgid_nd
            (by rw [List.length_map]; exact hj1) (by rw [List.length_map]; exact hvac.1)
            (by simp only [List.getElem_map]; exact heq)
          omega
      intro x hx
      unfold stBase Pure.unlinkAndEraseMmapGroupState at hx
      rw [List.getElem?_eq_getElem hvac.1] at hx; dsimp only at hx
      cases optRIdx with
      | none => exact hErNe x hx
      | some rIdx =>
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        rw [(hDeqCore _ _ _ y).1]
        exact hErNe y hy
    have hInvSp : Pure.MallocngStateInv stSp ∧ X86VaBounds stSp ∧ stSp.initDone = 1 ∧
        g.metaAddr ∉ stSp.freeMetaRing ∧ g.metaAddr ∉ stSp.groups.map Pure.GroupDesc.metaAddr ∧
        (∃ ma ∈ stSp.metaAreas, ∃ k < ma.carvedSlots, g.metaAddr = ma.base + BitVec.ofNat 64 (24 + 40 * k)) ∧
        NfMmapSt0Rel st0 stSp g := by
      rcases hStSp with rfl | ⟨hPos, hhPos, rest, hsc48, hring, hav0, rfl⟩
      · refine ⟨hErase.1, hVaBase, hBaseFields.1, hErase.2.2.2.2.1, hErase.2.2.2.2.2.1,
          hErase.2.2.2.2.2.2.1,
          ⟨hPoolBase, hErase.2.1, hErase.2.2.1, hBaseFields.2.1, hBaseFields.2.2.1,
           hBaseFields.2.2.2.1, hCountsBase, ⟨hBaseFields.2.2.2.2.1, hBaseFields.2.2.2.2.2.1⟩,
           hBaseFields.2.2.2.2.2.2,
           GroupsSubPreserved_unlinkAndEraseMmapGroup st0 gPos0 optRIdx usage',
           hErase.2.2.2.2.2.2.2.2, hGErasedBase, List.getElem_mem hvac.1,
           fun m hnf hng => ⟨by rw [hErase.2.2.2.1]; exact hnf, hMetaSub m hng,
             fun hEq => hng (hEq ▸ List.mem_map.mpr ⟨g, List.getElem_mem hvac.1, rfl⟩)⟩⟩⟩
      · have hAct := Pure.activateNewHead_inv hErase.1 hsc48 hhPos hring rfl hav0
        have hVaAct := x86VaBounds_activateNewHead (hhPos := hhPos) hVaBase
        let hg := stBase.groups[hPos]'hhPos
        let mask := Pure.fullSlotMask32 hg.activeIdx
        let hg' : Pure.GroupDesc :=
          { hg with availMask := hg.freedMask &&& mask, freedMask := hg.freedMask &&& ~~~mask }
        have hActLt : hg.activeIdx < 32 := by
          have hgw : Pure.GroupWf stBase hg :=
            hErase.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hg (List.getElem_mem hhPos)
          have h1 := hgw.2.2.2.2.2.1
          have h2 := hgw.2.2.2.2.2.2.1
          omega
        have hActEq : Pure.activateHeadGroupState stBase hPos hg.activeIdx =
            { stBase with groups := stBase.groups.set hPos hg' } := by
          have hNeg : (0#32 - (2#32 <<< BitVec.ofNat 32 hg.activeIdx)) = ~~~mask := by
            have hAll : ∀ a : Fin 32, (0#32 - (2#32 <<< BitVec.ofNat 32 a.1)) = ~~~Pure.fullSlotMask32 a.1 := by
              decide
            exact hAll ⟨hg.activeIdx, hActLt⟩
          unfold Pure.activateHeadGroupState
          rw [List.getElem?_eq_getElem hhPos]
          dsimp only [hg', hg, mask]
          congr 1; congr 1; congr 1
          · exact BitVec.and_comm _ _
          · rw [hNeg]
        have hMapMeta : (stBase.groups.set hPos hg').map Pure.GroupDesc.metaAddr =
            stBase.groups.map Pure.GroupDesc.metaAddr := by
          apply List.ext_getElem (by simp)
          intro k hk1 hk2
          by_cases hk : k = hPos
          · subst hk; simp [hg', hg]
          · simp [List.getElem_set_ne (Ne.symm hk)]
        have hMapPb : (stBase.groups.set hPos hg').map Pure.GroupDesc.physBytes =
            stBase.groups.map Pure.GroupDesc.physBytes := by
          apply List.ext_getElem (by simp)
          intro k hk1 hk2
          by_cases hk : k = hPos
          · subst hk; simp [hg', hg, Pure.GroupDesc.physBytes]
          · simp [List.getElem_set_ne (Ne.symm hk)]
        have hGErasedAct : ∀ x ∈ stBase.groups.set hPos hg', x.groupId ≠ g.groupId := by
          intro x hx
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
          by_cases hjh : j = hPos
          · subst hjh; rw [List.getElem_set_self]
            exact hGErasedBase hg (List.getElem_mem hhPos)
          · rw [List.getElem_set_ne (Ne.symm hjh)]
            exact hGErasedBase _ (List.getElem_mem (by simpa using hj))
        refine ⟨hActEq ▸ hAct.1, hVaAct, hBaseFields.1, hErase.2.2.2.2.1,
          by rw [hMapMeta]; exact hErase.2.2.2.2.2.1,
          hErase.2.2.2.2.2.2.1,
          ⟨fun k hp0 => hActEq ▸ PoolStructInvWithInFlight_activateHeadGroup_any (hPoolBase k hp0) hhPos hav0 hActLt,
           (hActEq ▸ hAct.2.1).trans hErase.2.1, hErase.2.2.1, hBaseFields.2.1,
           hBaseFields.2.2.1, hBaseFields.2.2.2.1,
           UserAllocCountsEq.trans (hActEq ▸ UserAllocCountsEq_activateHeadGroup stBase hPos hg.activeIdx) hCountsBase,
           ⟨hBaseFields.2.2.2.2.1, hBaseFields.2.2.2.2.2.1⟩,
           by simpa using hBaseFields.2.2.2.2.2.2,
           GroupsSubPreserved.trans (hActEq ▸ GroupsSubPreserved_activateHeadGroup stBase hPos hg.activeIdx)
             (GroupsSubPreserved_unlinkAndEraseMmapGroup st0 gPos0 optRIdx usage'),
           by rw [hMapPb]; exact hErase.2.2.2.2.2.2.2.2,
           hGErasedAct, List.getElem_mem hvac.1,
           fun m hnf hng => ⟨by rw [hErase.2.2.2.1]; exact hnf,
             by rw [hMapMeta]; exact hMetaSub m hng,
             fun hEq => hng (hEq ▸ List.mem_map.mpr ⟨g, List.getElem_mem hvac.1, rfl⟩)⟩⟩⟩
    refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
    exact nf_b83_mmap_wp hSym1 hSym3 hSym4 hSym6 hvac.1 rfl hInvSp.1 hInvSp.2.1 hInvSp.2.2.1
      hGmMeta hGmGrp hGmLast hGmFreeable hGmSc hGmMap hGSc64 vrf0.hlast32 hMp hGMpLim hGAlign
      hGVa hGFit hGStride4 hGSlotsLen hAllFree hInvSp.2.2.2.1 hInvSp.2.2.2.2.1
      hInvSp.2.2.2.2.2.1 hErase.2.2.2.2.2.2.2.1 hInvSp.2.2.2.2.2.2
  · -- Case 2: Nested group (`g.mapPages = 0`) -> `nf_b83_nested_wp`
    have hMap0 : g.mapPages = 0 := by omega
    obtain ⟨pPos, pidx, hpPos, hpidx, hp_ne_g, hps, poff, hpg_sl, hpoff255, hpoff_str,
      hsc_lt, hpg_sc48, _, _, hGAddr, _⟩ := Pure.vacated_nested_parent_wit hvac hall hMap0
    let pg := st0.groups[pPos]'hpPos
    let phdr3 := nestedCollapsedHdr3 pg pidx poff
    let pPos' := if pPos < gPos0 then pPos else pPos - 1
    have hGSc48 : g.sc < 48 := Nat.lt_trans hsc_lt hpg_sc48
    have hEraseN := Pure.unlinkAndEraseNestedGroup_inv hvac hall hMap0 hp_ne_g hps phdr3 (optRIdx := optRIdx)
      (by
        cases optRIdx with
        | none =>
          rcases hopt with h63 | hnot
          · exact absurd h63 (by unfold Pure.MMAP_SC; dsimp only [g] at hGSc48; omega)
          · exact hnot
        | some _ => exact hopt) husage_len
    dsimp only at hEraseN
    let stBase := Pure.unlinkAndEraseMmapGroupState st0 gPos0 optRIdx usage'
    let stNBase := Pure.unlinkAndEraseNestedGroupState st0 gPos0 pPos pidx phdr3 optRIdx usage'
    have hVaNBase : X86VaBounds stNBase := x86VaBounds_unlinkAndEraseNestedGroup hVa0
    have hpPos'_lt_er : pPos' < (Pure.eraseAt st0.groups gPos0).length := by
      rw [Pure.eraseAt_length hvac.1]; dsimp only [pPos']
      have hgLt : gPos0 < st0.groups.length := hvac.1
      by_cases hlt : pPos < gPos0 <;> simp only [hlt, ↓reduceIte] <;> omega
    have hPgNotInRing : ∀ (hsc : g.sc < st0.activeRings.length),
        pg.groupId ∉ st0.activeRings[g.sc]'hsc := by
      intro hsc hmem
      obtain ⟨hgPos, hidx, hdr3, req0, off0, hsl_free, hinv_w⟩ := hvac
      let gw : Pure.GroupDesc := { g with slots := g.slots.set idx (.userAlloc st0.nextAllocId req0 off0) }
      have hwd : Pure.withDummyUserAlloc st0 gPos0 idx req0 off0 =
          { st0 with nextAllocId := st0.nextAllocId + 1, groups := st0.groups.set gPos0 gw } := by
        unfold Pure.withDummyUserAlloc; simp [List.getElem?_eq_getElem hgPos, g, gw]
      rw [hwd] at hinv_w
      have hRingInv := hinv_w.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g.sc hsc
      obtain ⟨x, hxM, hxId, hxSc⟩ := hRingInv.2.1 pg.groupId hmem
      rcases List.mem_iff_getElem.mp hxM with ⟨k, hk, rfl⟩
      rw [List.length_set] at hk
      have hxId0 : (st0.groups[k]'hk).groupId = pg.groupId := by
        by_cases hkg : k = gPos0
        · subst hkg; simp at hxId; exact hxId
        · simpa [List.getElem_set_ne (Ne.symm hkg)] using hxId
      have hEqK : k = pPos :=
        nodup_getElem_inj vrf0.hgid_nd (by simp [hk]) (by simp [hpPos]) (by simp [hxId0, pg])
      subst hEqK
      have hxSc0 : pg.sc = g.sc := by simpa [List.getElem_set_ne (Ne.symm hp_ne_g), pg] using hxSc
      dsimp only [pg, g] at hxSc0; omega
    have hPgNeGid : pg.groupId ≠ g.groupId := by
      intro hEq
      exact hp_ne_g (nodup_getElem_inj vrf0.hgid_nd (by simp [hpPos]) (by simp [hvac.1]) (by simp [pg, g, hEq]))
    let pg' : Pure.GroupDesc := { pg with slots := pg.slots.set pidx (.free (some phdr3)) }
    -- `stBase` and `stNBase` differ ONLY at `groups[pPos']` (`pg` vs `pg'`).
    have hBaseLenEq : stBase.groups.length = stNBase.groups.length := by
      unfold stBase stNBase Pure.unlinkAndEraseMmapGroupState Pure.unlinkAndEraseNestedGroupState
      rw [List.getElem?_eq_getElem hvac.1, List.getElem?_eq_getElem hpPos]
      cases optRIdx <;> simp [Pure.eraseAt_length, hvac.1]
    have hBaseGetNe : ∀ (k : Nat) (hk1 : k < stBase.groups.length) (hk2 : k < stNBase.groups.length),
        k ≠ pPos' → stBase.groups[k]'hk1 = stNBase.groups[k]'hk2 := by
      intro k hk1 hk2 hne
      have hgLt : gPos0 < st0.groups.length := hvac.1
      have hkEr1 : k < (Pure.eraseAt st0.groups gPos0).length := by
        unfold stBase Pure.unlinkAndEraseMmapGroupState at hk1
        rw [List.getElem?_eq_getElem hgLt] at hk1
        cases optRIdx <;> simpa using hk1
      have hkEr2 : k < (Pure.eraseAt (st0.groups.set pPos pg') gPos0).length := by
        unfold stNBase Pure.unlinkAndEraseNestedGroupState at hk2
        rw [List.getElem?_eq_getElem hgLt, List.getElem?_eq_getElem hpPos] at hk2
        cases optRIdx <;> simpa using hk2
      have hErNe : (Pure.eraseAt st0.groups gPos0)[k]'hkEr1 =
          (Pure.eraseAt (st0.groups.set pPos pg') gPos0)[k]'hkEr2 := by
        by_cases hlt : k < gPos0
        · rw [Pure.getElem_eraseAt_lt _ (by omega) hgLt hlt,
              Pure.getElem_eraseAt_lt _ (by simp; omega) (by simp [hgLt]) hlt]
          have hkp : pPos ≠ k := by
            by_cases hpgLt : pPos < gPos0 <;> simp only [pPos', hpgLt, ↓reduceIte] at hne <;> omega
          simp [List.getElem_set_ne hkp]
        · have hgt : gPos0 < k + 1 := by omega
          have hk1' : k + 1 < st0.groups.length := by rw [Pure.eraseAt_length hgLt] at hkEr1; omega
          have e1 := Pure.getElem_eraseAt_gt st0.groups (p := k + 1) hk1' hgLt hgt (by simpa using hkEr1)
          have e2 := Pure.getElem_eraseAt_gt (st0.groups.set pPos pg') (p := k + 1) (by simp [hk1']) (by simp [hgLt]) hgt (by simpa using hkEr2)
          simp only [Nat.add_sub_cancel] at e1 e2
          rw [e1, e2]
          have hkp : pPos ≠ k + 1 := by
            by_cases hpgLt : pPos < gPos0 <;> simp only [pPos', hpgLt, ↓reduceIte] at hne <;> omega
          simp [List.getElem_set_ne hkp]
      cases hOpt : optRIdx with
      | none =>
        have h1 : stBase.groups = Pure.eraseAt st0.groups gPos0 := by
          unfold stBase Pure.unlinkAndEraseMmapGroupState; rw [List.getElem?_eq_getElem hgLt, hOpt]
        have h2 : stNBase.groups = Pure.eraseAt (st0.groups.set pPos pg') gPos0 := by
          unfold stNBase Pure.unlinkAndEraseNestedGroupState; rw [List.getElem?_eq_getElem hgLt, List.getElem?_eq_getElem hpPos, hOpt]
        simpa [h1, h2] using hErNe
      | some rIdx =>
        let rest := Pure.eraseAt (st0.activeRings.getD g.sc []) rIdx
        let restAddrs := rest.map fun gid =>
          match st0.groups.find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64
        have h1 : stBase.groups = (Pure.eraseAt st0.groups gPos0).map (Pure.dequeueGroupMap g.groupId restAddrs rest) := by
          unfold stBase Pure.unlinkAndEraseMmapGroupState; rw [List.getElem?_eq_getElem hgLt, hOpt]; rfl
        have h2 : stNBase.groups = (Pure.eraseAt (st0.groups.set pPos pg') gPos0).map (Pure.dequeueGroupMap g.groupId restAddrs rest) := by
          unfold stNBase Pure.unlinkAndEraseNestedGroupState
          rw [List.getElem?_eq_getElem hgLt, List.getElem?_eq_getElem hpPos, hOpt]; dsimp only
          have hFindEq : ∀ gid,
              (match (st0.groups.set pPos pg').find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64) =
              (match st0.groups.find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64) :=
            Pure.find_set_metaAddr_pub st0.groups pPos hpPos pg' rfl rfl
          rfl
        simp only [h1, h2, List.getElem_map, hErNe]
    have hBaseGetP : ∀ (hp1 : pPos' < stBase.groups.length) (hp2 : pPos' < stNBase.groups.length),
        stBase.groups[pPos']'hp1 = pg ∧ stNBase.groups[pPos']'hp2 = pg' := by
      intro hp1 hp2
      have hgLt : gPos0 < st0.groups.length := hvac.1
      have hEr1 : (Pure.eraseAt st0.groups gPos0)[pPos']'hpPos'_lt_er = pg := by
        dsimp only [pPos']
        by_cases hlt : pPos < gPos0
        · simp only [hlt, ↓reduceIte]
          exact Pure.getElem_eraseAt_lt st0.groups hpPos hgLt hlt _
        · have hgt : gPos0 < pPos := by omega
          simp only [hlt, ↓reduceIte]
          exact Pure.getElem_eraseAt_gt st0.groups hpPos hgLt hgt _
      have hpPos'_lt_er2 : pPos' < (Pure.eraseAt (st0.groups.set pPos pg') gPos0).length := by
        rw [Pure.eraseAt_length (by simp [hgLt]), List.length_set]; dsimp only [pPos']
        by_cases hlt : pPos < gPos0 <;> simp only [hlt, ↓reduceIte] <;> omega
      have hEr2 : (Pure.eraseAt (st0.groups.set pPos pg') gPos0)[pPos']'hpPos'_lt_er2 = pg' := by
        dsimp only [pPos']
        by_cases hlt : pPos < gPos0
        · simp only [hlt, ↓reduceIte]
          rw [Pure.getElem_eraseAt_lt (st0.groups.set pPos pg') (by simp [hpPos]) (by simp [hgLt]) hlt]
          simp
        · have hgt : gPos0 < pPos := by omega
          simp only [hlt, ↓reduceIte]
          rw [Pure.getElem_eraseAt_gt (st0.groups.set pPos pg') (by simp [hpPos]) (by simp [hgLt]) hgt]
          simp
      cases hOpt : optRIdx with
      | none =>
        have h1 : stBase.groups = Pure.eraseAt st0.groups gPos0 := by
          unfold stBase Pure.unlinkAndEraseMmapGroupState; rw [List.getElem?_eq_getElem hgLt, hOpt]
        have h2 : stNBase.groups = Pure.eraseAt (st0.groups.set pPos pg') gPos0 := by
          unfold stNBase Pure.unlinkAndEraseNestedGroupState; rw [List.getElem?_eq_getElem hgLt, List.getElem?_eq_getElem hpPos, hOpt]
        exact ⟨by simpa [h1] using hEr1, by simpa [h2] using hEr2⟩
      | some rIdx =>
        let rest := Pure.eraseAt (st0.activeRings.getD g.sc []) rIdx
        let restAddrs := rest.map fun gid =>
          match st0.groups.find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64
        have h1 : stBase.groups = (Pure.eraseAt st0.groups gPos0).map (Pure.dequeueGroupMap g.groupId restAddrs rest) := by
          unfold stBase Pure.unlinkAndEraseMmapGroupState; rw [List.getElem?_eq_getElem hgLt, hOpt]; rfl
        have h2 : stNBase.groups = (Pure.eraseAt (st0.groups.set pPos pg') gPos0).map (Pure.dequeueGroupMap g.groupId restAddrs rest) := by
          unfold stNBase Pure.unlinkAndEraseNestedGroupState; rw [List.getElem?_eq_getElem hgLt, List.getElem?_eq_getElem hpPos, hOpt]; rfl
        have hScLen : g.sc < st0.activeRings.length := by have := vrf0.hrings_len; omega
        have hNotRest : pg.groupId ∉ rest := by
          intro hmem
          have hm0 := (Pure.eraseAt_sublist _ _).subset hmem
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hScLen, Option.getD_some] at hm0
          exact hPgNotInRing hScLen hm0
        exact ⟨by simp only [h1, List.getElem_map, hEr1]; exact dequeueGroupMap_of_not_mem _ _ _ pg hPgNeGid hNotRest,
               by simp only [h2, List.getElem_map, hEr2]; exact dequeueGroupMap_of_not_mem _ _ _ pg' hPgNeGid hNotRest⟩
    have hBaseMetaSame : ∀ (k : Nat) (hk1 : k < stBase.groups.length) (hk2 : k < stNBase.groups.length),
        (stBase.groups[k]'hk1).metaAddr = (stNBase.groups[k]'hk2).metaAddr ∧
        (stBase.groups[k]'hk1).groupId = (stNBase.groups[k]'hk2).groupId ∧
        MetaSlot (stBase.groups[k]'hk1) = MetaSlot (stNBase.groups[k]'hk2) := by
      intro k hk1 hk2
      by_cases hkp : k = pPos'
      · subst hkp
        obtain ⟨e1, e2⟩ := hBaseGetP hk1 hk2
        rw [e1, e2]; exact ⟨rfl, rfl, rfl⟩
      · rw [hBaseGetNe k hk1 hk2 hkp]; exact ⟨rfl, rfl, rfl⟩
    have hBaseRingsEq : stBase.activeRings = stNBase.activeRings := by
      unfold stBase stNBase Pure.unlinkAndEraseMmapGroupState Pure.unlinkAndEraseNestedGroupState
      rw [List.getElem?_eq_getElem hvac.1, List.getElem?_eq_getElem hpPos]
      cases optRIdx <;> rfl
    -- Build `stN` (with optional head activation matching `stSp`)
    have hNestedMain : ∃ (stN : Pure.MallocngState) (hvacN : Pure.VacatedSlotState stN pPos' pidx),
        X86VaBounds stN ∧
        (stN.groups[pPos']'hvacN.1) = pg' ∧
        g.metaAddr ∉ stN.freeMetaRing ∧
        g.metaAddr ∉ stN.groups.map Pure.GroupDesc.metaAddr ∧
        (∃ ma ∈ stN.metaAreas, ∃ k < ma.carvedSlots, g.metaAddr = ma.base + BitVec.ofNat 64 (24 + 40 * k)) ∧
        AllocCtx (pl.atomAddr malloc_contextAtomId) stSp = AllocCtx (pl.atomAddr malloc_contextAtomId) stN ∧
        sepList MetaSlot stSp.groups = sepList MetaSlot stN.groups ∧
        sepList (GroupAt x86VmResources vg) stSp.groups =
          (GroupAt x86VmResources vg pg ∗
           sepList (GroupAt x86VmResources vg) (stN.groups.take pPos' ++ stN.groups.drop (pPos' + 1))) ∧
        stSp.metaAreas = stN.metaAreas ∧ stSp.secret = stN.secret ∧
        stSp.freeMetaRing = stN.freeMetaRing ∧ stSp.brkStart = stN.brkStart ∧ stSp.brkCur = stN.brkCur ∧
        NfNestedSt0Rel st0 stN g := by
      have husageN : g.sc < 48 ∧ g.sc < st0.usageByClass.length ∧
          usage' = st0.usageByClass.set g.sc
            (st0.usageByClass.getD g.sc 0#64 - BitVec.ofNat 64 (g.lastIdx + 1)) := by
        rcases husage with h | ⟨h63, _⟩
        · exact h
        · exfalso; unfold Pure.MMAP_SC at h63; dsimp only [g] at hGSc48; omega
      have hPoolNBase : ∀ k, Pure.PoolStructInvWithInFlight st0 k →
          Pure.PoolStructInvWithInFlight stNBase (k + 1) := fun k hp0 => by
        have h := Pure.PoolStructInvWithInFlight_eraseNestedGroup (optRIdx := optRIdx)
          phdr3 hp0 vrf0.hgid_nd hvac.1
          hpPos hp_ne_g hpidx hpg_sl hMap0 hua0
          (by
            cases optRIdx with
            | none => trivial
            | some rIdx =>
              rcases hopt with ⟨_, hsc, hrIdx, hrEq⟩
              have hgetD : st0.activeRings.getD (st0.groups[gPos0]'hvac.1).sc [] =
                  st0.activeRings[(st0.groups[gPos0]'hvac.1).sc]'hsc := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsc, Option.getD_some]
              exact ⟨hsc, by rw [hgetD]; exact hrIdx,
              by simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsc, Option.getD_some]; exact hrEq⟩)
          husageN
        simpa [stNBase, unlinkAndEraseNestedGroupState_eq_eraseNestedGroupState] using h.1
      have hPg'UaEq : pg'.userAllocCount = pg.userAllocCount := by
        unfold Pure.GroupDesc.userAllocCount; dsimp only [pg']
        have hgo : ∀ (xs : List Pure.SlotStatus) (i : Nat) (hi : i < xs.length),
            xs[i]'hi = .nestedGroup g.groupId g.nestedBytes poff →
            ((xs.set i (.free (some phdr3))).map Pure.slotUserAllocCount).sum =
            (xs.map Pure.slotUserAllocCount).sum := by
          intro xs i hi hs
          induction xs generalizing i with
          | nil => nomatch hi
          | cons x tl ih =>
            cases i with
            | zero => simp only [List.getElem_cons_zero] at hs; simp [hs, Pure.slotUserAllocCount]
            | succ m =>
              simp only [List.getElem_cons_succ] at hs
              simp only [List.set_cons_succ, List.map_cons, List.sum_cons,
                ih m (Nat.lt_of_succ_lt_succ hi) hs]
        exact hgo pg.slots pidx hpidx hpg_sl
      have hSetFilterSum : ∀ p : Pure.GroupDesc → Bool, p pg' = p pg →
          (((st0.groups.set pPos pg').filter p).map Pure.GroupDesc.userAllocCount).sum =
          ((st0.groups.filter p).map Pure.GroupDesc.userAllocCount).sum := by
        intro p hp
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
        exact hgo st0.groups pPos hpPos pg' hp hPg'UaEq
      have hgSetUa0 : ((st0.groups.set pPos pg')[gPos0]'(by simp [hvac.1])).userAllocCount = 0 := by
        rw [List.getElem_set_ne hp_ne_g]; exact hua0
      have hCountsNBase : UserAllocCountsEq stNBase st0 := by
        unfold stNBase Pure.unlinkAndEraseNestedGroupState
        rw [List.getElem?_eq_getElem hvac.1, List.getElem?_eq_getElem hpPos]; dsimp only
        cases optRIdx with
        | none =>
          refine ⟨(hFilterEraseZero _ (st0.groups.set pPos pg') gPos0 (by simp [hvac.1]) hgSetUa0).trans
              (hSetFilterSum _ rfl),
            (hFilterEraseZero _ (st0.groups.set pPos pg') gPos0 (by simp [hvac.1]) hgSetUa0).trans
              (hSetFilterSum _ rfl),
            fun _ => (hFilterEraseZero _ (st0.groups.set pPos pg') gPos0 (by simp [hvac.1]) hgSetUa0).trans
              (hSetFilterSum _ rfl)⟩
        | some rIdx =>
          refine ⟨(hFilterMapEq _ _ _ fun x => ⟨by simp [(hDeqCore _ _ _ x).2.1], (hDeqCore _ _ _ x).2.2⟩).trans
              ((hFilterEraseZero _ (st0.groups.set pPos pg') gPos0 (by simp [hvac.1]) hgSetUa0).trans
                (hSetFilterSum _ rfl)),
            (hFilterMapEq _ _ _ fun x => ⟨by simp [(hDeqCore _ _ _ x).2.1], (hDeqCore _ _ _ x).2.2⟩).trans
              ((hFilterEraseZero _ (st0.groups.set pPos pg') gPos0 (by simp [hvac.1]) hgSetUa0).trans
                (hSetFilterSum _ rfl)),
            fun _ => (hFilterMapEq _ _ _ fun x => ⟨by simp [(hDeqCore _ _ _ x).1, (hDeqCore _ _ _ x).2.1], (hDeqCore _ _ _ x).2.2⟩).trans
              ((hFilterEraseZero _ (st0.groups.set pPos pg') gPos0 (by simp [hvac.1]) hgSetUa0).trans
                (hSetFilterSum _ rfl))⟩
      have hNBaseNextLen : stNBase.nextGroupId = st0.nextGroupId ∧
          stNBase.availMetaCount = st0.availMetaCount ∧
          stNBase.groups.length + stNBase.freeMetaRing.length + 1 =
            st0.groups.length + st0.freeMetaRing.length := by
        unfold stNBase Pure.unlinkAndEraseNestedGroupState
        rw [List.getElem?_eq_getElem hvac.1, List.getElem?_eq_getElem hpPos]
        have hLenPos : 0 < st0.groups.length := by have := hvac.1; omega
        cases optRIdx with
        | none =>
          exact ⟨rfl, rfl, by
            dsimp only
            rw [Pure.eraseAt_length (by rw [List.length_set]; exact hvac.1), List.length_set]
            omega⟩
        | some rIdx =>
          exact ⟨rfl, rfl, by
            dsimp only
            rw [List.length_map, Pure.eraseAt_length (by rw [List.length_set]; exact hvac.1), List.length_set]
            omega⟩
      have hMetaSubN : ∀ m, m ∉ st0.groups.map Pure.GroupDesc.metaAddr →
          m ∉ stNBase.groups.map Pure.GroupDesc.metaAddr := by
        intro m hm hmem
        apply hm
        rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, hEqM⟩
        rw [List.length_map] at hk
        rw [List.getElem_map] at hEqM
        have hkB : k < stBase.groups.length := by have := hBaseLenEq; omega
        have hmemB : m ∈ stBase.groups.map Pure.GroupDesc.metaAddr := by
          rw [← hEqM, ← (hBaseMetaSame k hkB hk).1]
          exact List.mem_map.mpr ⟨stBase.groups[k]'hkB, List.getElem_mem hkB, rfl⟩
        unfold stBase Pure.unlinkAndEraseMmapGroupState at hmemB
        rw [List.getElem?_eq_getElem hvac.1] at hmemB; dsimp only at hmemB
        cases optRIdx with
        | none =>
          rcases List.mem_map.mp hmemB with ⟨x, hx, hEq⟩
          exact List.mem_map.mpr ⟨x, (Pure.eraseAt_sublist _ _).subset hx, hEq⟩
        | some rIdx =>
          rcases List.mem_map.mp hmemB with ⟨x, hx, hEq⟩
          rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
          have hEqM' : ∀ ra r, (Pure.dequeueGroupMap g.groupId ra r y).metaAddr = y.metaAddr := by
            intro ra r; unfold Pure.dequeueGroupMap; split
            · rfl
            · split <;> rfl
          rw [hEqM'] at hEq
          exact List.mem_map.mpr ⟨y, (Pure.eraseAt_sublist _ _).subset hy, hEq⟩
      have hNBaseFields :
          stNBase.availMetaAreas = st0.availMetaAreas ∧
          stNBase.availMetaAreaBrk = st0.availMetaAreaBrk ∧
          stNBase.brkStart = st0.brkStart ∧
          stBase.metaAreas = stNBase.metaAreas ∧ stBase.secret = stNBase.secret ∧
          stBase.freeMetaRing = stNBase.freeMetaRing ∧
          stBase.brkStart = stNBase.brkStart ∧ stBase.brkCur = stNBase.brkCur := by
        unfold stBase stNBase Pure.unlinkAndEraseMmapGroupState Pure.unlinkAndEraseNestedGroupState
        rw [List.getElem?_eq_getElem hvac.1, List.getElem?_eq_getElem hpPos]
        cases optRIdx <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hCtxBaseEq : AllocCtx (pl.atomAddr malloc_contextAtomId) stBase =
          AllocCtx (pl.atomAddr malloc_contextAtomId) stNBase := by
        have hFindSame : ∀ (xs ys : List Pure.GroupDesc), xs.length = ys.length →
            (∀ (k : Nat) (hk1 : k < xs.length) (hk2 : k < ys.length),
              (xs[k]'hk1).groupId = (ys[k]'hk2).groupId ∧ (xs[k]'hk1).metaAddr = (ys[k]'hk2).metaAddr) →
            ∀ gid, (match xs.find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64) =
              (match ys.find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64) := by
          intro xs ys hlen hsame gid
          induction xs generalizing ys with
          | nil => cases ys with | nil => rfl | cons _ _ => simp at hlen
          | cons a restXs ih =>
            cases ys with
            | nil => simp at hlen
            | cons b bs =>
              have h0 := hsame 0 (by simp) (by simp)
              simp only [List.getElem_cons_zero] at h0
              simp only [List.find?_cons]
              rw [h0.1]
              cases (b.groupId == gid)
              · exact ih bs (by simpa using hlen) (fun k hk1 hk2 => hsame (k + 1) (by simpa using hk1) (by simpa using hk2))
              · exact h0.2
        have hHeadEq : ∀ k, activeRingHead stBase k = activeRingHead stNBase k := by
          intro k; unfold activeRingHead; rw [hBaseRingsEq]
          cases (stNBase.activeRings.getD k []).head? with
          | none => rfl
          | some gid =>
            exact hFindSame stBase.groups stNBase.groups hBaseLenEq
              (fun i hi1 hi2 => ⟨(hBaseMetaSame i hi1 hi2).2.1, (hBaseMetaSame i hi1 hi2).1⟩) gid
        unfold AllocCtx freeMetaHead Pure.NUM_SIZE_CLASSES
        have hM : (List.range 48).map (activeRingHead stBase) = (List.range 48).map (activeRingHead stNBase) :=
          List.map_congr_left fun k _ => hHeadEq k
        rw [hM]
        unfold stBase stNBase Pure.unlinkAndEraseMmapGroupState Pure.unlinkAndEraseNestedGroupState
        rw [List.getElem?_eq_getElem hvac.1, List.getElem?_eq_getElem hpPos]
        cases optRIdx <;> rfl
      have hpN : pPos' < stNBase.groups.length := hEraseN.1.1
      have hLenEqB : stBase.groups.length = stNBase.groups.length := hBaseLenEq
      rcases hStSp with rfl | ⟨hPos, hhPos, rest, hsc48, hring, hav0, rfl⟩
      · have hp1 : pPos' < stBase.groups.length := by omega
        have hGrpBaseEq : sepList (GroupAt x86VmResources vg) stBase.groups =
            (GroupAt x86VmResources vg pg ∗
             sepList (GroupAt x86VmResources vg) (stNBase.groups.take pPos' ++ stNBase.groups.drop (pPos' + 1))) := by
          rw [sepList_extract (GroupAt x86VmResources vg) stBase.groups pPos' hp1,
              (hBaseGetP hp1 hpN).1]
          congr 1
          refine sepList_congr (by simp [hLenEqB]) fun k hk1 hk2 => ?_
          by_cases hlt : k < pPos'
          · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
            simp only [List.getElem_take]
            rw [hBaseGetNe k (by omega) (by omega) (by omega)]
          · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
            have h1 : (stBase.groups.take pPos').length = pPos' := by simp; omega
            have h2 : (stNBase.groups.take pPos').length = pPos' := by simp; omega
            simp only [h1, h2, List.getElem_drop]
            rw [hBaseGetNe (pPos' + 1 + (k - pPos')) (by simp at hk1; omega) (by simp at hk2; omega) (by omega)]
        refine ⟨stNBase, hEraseN.1, hVaNBase, (hBaseGetP hp1 hpN).2,
          hEraseN.2.2.2.2.2.1, hEraseN.2.2.2.2.2.2.1, hEraseN.2.2.2.2.2.2.2.1,
          hCtxBaseEq, sepList_congr hBaseLenEq (fun k hk1 hk2 => (hBaseMetaSame k hk1 hk2).2.2),
          hGrpBaseEq, hNBaseFields.2.2.2.1, hNBaseFields.2.2.2.2.1, hNBaseFields.2.2.2.2.2.1,
          hNBaseFields.2.2.2.2.2.2.1, hNBaseFields.2.2.2.2.2.2.2,
          ⟨hPoolNBase, hEraseN.2.2.1, hEraseN.2.2.2.1, hNBaseFields.1, hNBaseFields.2.1,
           hNBaseFields.2.2.1, hCountsNBase, ⟨hNBaseNextLen.1, hNBaseNextLen.2.1⟩,
           hNBaseNextLen.2.2,
           GroupsSubPreserved_unlinkAndEraseNestedGroup hpPos hpidx hpg_sl phdr3 optRIdx usage',
           hEraseN.2.2.2.2.2.2.2.2.2, hGSc48,
           fun m hnf hng => ⟨by rw [hEraseN.2.2.2.2.1]; exact hnf, hMetaSubN m hng,
             fun hEq => hng (hEq ▸ List.mem_map.mpr ⟨g, List.getElem_mem hvac.1, rfl⟩)⟩⟩⟩
      · have hhPosB : hPos < stBase.groups.length := hhPos
        have hhPosN : hPos < stNBase.groups.length := by omega
        have hNePos : hPos ≠ pPos' := by
          intro hEq; subst hEq
          have hP := (hBaseGetP hhPos hhPosN).1
          have hRingN : stNBase.activeRings[g.sc]? = some (pg.groupId :: rest) := by
            rw [← hBaseRingsEq, hring, hP]
          have hMemN : pg.groupId ∈ stNBase.activeRings.getD g.sc [] := by
            rw [List.getD_eq_getElem?_getD, hRingN, Option.getD_some]
            exact List.mem_cons_self
          have hNotMem : pg.groupId ∉ stNBase.activeRings.getD g.sc [] := by
            unfold stNBase Pure.unlinkAndEraseNestedGroupState
            rw [List.getElem?_eq_getElem hvac.1, List.getElem?_eq_getElem hpPos]
            have hSc0 : g.sc < st0.activeRings.length := by have := vrf0.hrings_len; omega
            cases optRIdx with
            | none =>
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hSc0, Option.getD_some]
              exact hPgNotInRing hSc0
            | some rIdx =>
              dsimp only
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hSc0]),
                  Option.getD_some, List.getElem_set_self]
              intro hm
              have hm0 := (Pure.eraseAt_sublist _ _).subset hm
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hSc0, Option.getD_some] at hm0
              exact hPgNotInRing hSc0 hm0
          exact hNotMem hMemN
        have hHgEq : stNBase.groups[hPos]'hhPosN = stBase.groups[hPos]'hhPos :=
          (hBaseGetNe hPos hhPos hhPosN hNePos).symm
        let hg := stBase.groups[hPos]'hhPos
        let mask := Pure.fullSlotMask32 hg.activeIdx
        let hg' : Pure.GroupDesc := { hg with availMask := hg.freedMask &&& mask, freedMask := hg.freedMask &&& ~~~mask }
        let stNAct : Pure.MallocngState := { stNBase with groups := stNBase.groups.set hPos hg' }
        have hActN := Pure.activateNewHead_vacated hEraseN.1 hsc48 hhPosN hNePos
          (by rw [← hBaseRingsEq]; exact hring) (by rw [hHgEq]) (by rw [hHgEq]; exact hav0)
        have hActLt : hg.activeIdx < 32 := by
          rcases hEraseN.1 with ⟨hpLt, _, _, req0, off0, _, hinv_w⟩
          have hWGrps : (Pure.withDummyUserAlloc stNBase pPos' pidx req0 off0).groups =
              stNBase.groups.set pPos'
                { (stNBase.groups[pPos']'hpLt) with
                  slots := (stNBase.groups[pPos']'hpLt).slots.set pidx
                    (.userAlloc stNBase.nextAllocId req0 off0) } := by
            unfold Pure.withDummyUserAlloc; rw [List.getElem?_eq_getElem hpLt]
          have hgw := hinv_w.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hg (by
            rw [hWGrps, List.mem_iff_getElem]
            exact ⟨hPos, by simp [hhPosN], by rw [List.getElem_set_ne (Ne.symm hNePos)]; exact hHgEq⟩)
          have h1 := hgw.2.2.2.2.2.1
          have h2 := hgw.2.2.2.2.2.2.1
          omega
        have hActNEq : Pure.activateHeadGroupState stNBase hPos (stNBase.groups[hPos]'hhPosN).activeIdx = stNAct := by
          have hNeg : (0#32 - (2#32 <<< BitVec.ofNat 32 hg.activeIdx)) = ~~~mask := by
            have hAll : ∀ a : Fin 32, (0#32 - (2#32 <<< BitVec.ofNat 32 a.1)) = ~~~Pure.fullSlotMask32 a.1 := by
              decide
            exact hAll ⟨hg.activeIdx, hActLt⟩
          unfold Pure.activateHeadGroupState
          rw [List.getElem?_eq_getElem hhPosN]
          dsimp only [stNAct, hg', hg, mask]
          simp only [hHgEq]
          congr 1; congr 1; congr 1
          · exact BitVec.and_comm _ _
          · rw [hNeg]
        have hVacAct : Pure.VacatedSlotState stNAct pPos' pidx := hActNEq ▸ hActN.1
        have hVaAct : X86VaBounds stNAct := by
          have h := x86VaBounds_activateNewHead (hhPos := hhPosN) hVaNBase
          simpa only [stNAct, hg', hg, mask, hHgEq] using h
        have hActLenEq : (stBase.groups.set hPos hg').length = stNAct.groups.length := by
          simp [stNAct, hLenEqB]
        have hActMetaSame : ∀ (k : Nat) (hk1 : k < (stBase.groups.set hPos hg').length)
            (hk2 : k < stNAct.groups.length),
            ((stBase.groups.set hPos hg')[k]'hk1).metaAddr = (stNAct.groups[k]'hk2).metaAddr ∧
            ((stBase.groups.set hPos hg')[k]'hk1).groupId = (stNAct.groups[k]'hk2).groupId ∧
            MetaSlot ((stBase.groups.set hPos hg')[k]'hk1) = MetaSlot (stNAct.groups[k]'hk2) := by
          intro k hk1 hk2
          by_cases hkh : k = hPos
          · subst hkh; simp [stNAct]
          · simp only [stNAct, List.getElem_set_ne (Ne.symm hkh)]
            exact hBaseMetaSame k (by simpa using hk1) (by simpa [stNAct] using hk2)
        have hCtxActEq : AllocCtx (pl.atomAddr malloc_contextAtomId)
              { stBase with groups := stBase.groups.set hPos hg' } =
            AllocCtx (pl.atomAddr malloc_contextAtomId) stNAct := by
          have hHeadSet : ∀ (stX : Pure.MallocngState) (hp : hPos < stX.groups.length) (x' : Pure.GroupDesc),
              x'.groupId = (stX.groups[hPos]'hp).groupId → x'.metaAddr = (stX.groups[hPos]'hp).metaAddr →
              AllocCtx (pl.atomAddr malloc_contextAtomId) { stX with groups := stX.groups.set hPos x' } =
              AllocCtx (pl.atomAddr malloc_contextAtomId) stX := by
            intro stX hp x' hid hm
            unfold AllocCtx freeMetaHead Pure.NUM_SIZE_CLASSES
            have hM : (List.range 48).map (activeRingHead { stX with groups := stX.groups.set hPos x' }) =
                (List.range 48).map (activeRingHead stX) := by
              refine List.map_congr_left fun k _ => ?_
              unfold activeRingHead; dsimp only
              cases (stX.activeRings.getD k []).head? with
              | none => rfl
              | some gid => exact Pure.find_set_metaAddr_pub stX.groups hPos hp x' hid hm gid
            rw [hM]
          rw [hHeadSet stBase hhPos hg' rfl rfl,
              hHeadSet stNBase hhPosN hg' (by rw [hHgEq]) (by rw [hHgEq]), hCtxBaseEq]
        have hp1 : pPos' < (stBase.groups.set hPos hg').length := by simp; omega
        have hp1Base : pPos' < stBase.groups.length := by omega
        have hGrpActEq : sepList (GroupAt x86VmResources vg) (stBase.groups.set hPos hg') =
            (GroupAt x86VmResources vg pg ∗
             sepList (GroupAt x86VmResources vg) (stNAct.groups.take pPos' ++ stNAct.groups.drop (pPos' + 1))) := by
          rw [sepList_extract (GroupAt x86VmResources vg) (stBase.groups.set hPos hg') pPos' hp1,
              List.getElem_set_ne hNePos, (hBaseGetP hp1Base hpN).1]
          congr 1
          refine sepList_congr (by simp [hActLenEq]) fun k hk1 hk2 => ?_
          by_cases hlt : k < pPos'
          · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp [stNAct]; omega)]
            simp only [List.getElem_take]
            by_cases hkh : k = hPos
            · subst hkh; simp [stNAct]
            · simp only [stNAct, List.getElem_set_ne (Ne.symm hkh)]
              rw [hBaseGetNe k (by omega) (by omega) (by omega)]
          · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp [stNAct]; omega)]
            have h1 : ((stBase.groups.set hPos hg').take pPos').length = pPos' := by simp; omega
            have h2 : (stNAct.groups.take pPos').length = pPos' := by simp [stNAct]; omega
            simp only [h1, h2, List.getElem_drop]
            by_cases hkh : pPos' + 1 + (k - pPos') = hPos
            · simp [stNAct, hkh]
            · simp only [stNAct, List.getElem_set_ne (Ne.symm hkh)]
              rw [hBaseGetNe (pPos' + 1 + (k - pPos')) (by simp at hk1; omega) (by simp [stNAct] at hk2; omega) (by omega)]
        have hMapMetaN : stNAct.groups.map Pure.GroupDesc.metaAddr = stNBase.groups.map Pure.GroupDesc.metaAddr := by
          apply List.ext_getElem (by simp [stNAct])
          intro k hk1 hk2
          by_cases hkh : k = hPos
          · subst hkh; simp [stNAct, hg', hg, hHgEq]
          · simp [stNAct, List.getElem_set_ne (Ne.symm hkh)]
        have hMapPbN : stNAct.groups.map Pure.GroupDesc.physBytes = stNBase.groups.map Pure.GroupDesc.physBytes := by
          apply List.ext_getElem (by simp [stNAct])
          intro k hk1 hk2
          by_cases hkh : k = hPos
          · subst hkh; simp [stNAct, hg', hg, hHgEq, Pure.GroupDesc.physBytes]
          · simp [stNAct, List.getElem_set_ne (Ne.symm hkh)]
        refine ⟨stNAct, hVacAct, hVaAct,
          by simp only [stNAct, List.getElem_set_ne hNePos]; exact (hBaseGetP hp1Base hpN).2,
          hEraseN.2.2.2.2.2.1, by rw [hMapMetaN]; exact hEraseN.2.2.2.2.2.2.1,
          hEraseN.2.2.2.2.2.2.2.1, hCtxActEq,
          sepList_congr hActLenEq (fun k hk1 hk2 => (hActMetaSame k hk1 hk2).2.2),
          hGrpActEq, hNBaseFields.2.2.2.1, hNBaseFields.2.2.2.2.1, hNBaseFields.2.2.2.2.2.1,
          hNBaseFields.2.2.2.2.2.2.1, hNBaseFields.2.2.2.2.2.2.2,
          ⟨fun k hp0 => hActNEq ▸ PoolStructInvWithInFlight_activateHeadGroup_any (hPoolNBase k hp0)
             hhPosN (by rw [hHgEq]; exact hav0) (by rw [hHgEq]; exact hActLt),
           (hActNEq ▸ hActN.2.2.1).trans hEraseN.2.2.1, hEraseN.2.2.2.1, hNBaseFields.1, hNBaseFields.2.1,
           hNBaseFields.2.2.1,
           UserAllocCountsEq.trans (hActNEq ▸ UserAllocCountsEq_activateHeadGroup stNBase hPos
             (stNBase.groups[hPos]'hhPosN).activeIdx) hCountsNBase,
           ⟨hNBaseNextLen.1, hNBaseNextLen.2.1⟩,
           by simpa [stNAct] using hNBaseNextLen.2.2,
           GroupsSubPreserved.trans (hActNEq ▸ GroupsSubPreserved_activateHeadGroup stNBase hPos
             (stNBase.groups[hPos]'hhPosN).activeIdx)
             (GroupsSubPreserved_unlinkAndEraseNestedGroup hpPos hpidx hpg_sl phdr3 optRIdx usage'),
           by rw [hMapPbN]; exact hEraseN.2.2.2.2.2.2.2.2.2, hGSc48,
           fun m hnf hng => ⟨by rw [hEraseN.2.2.2.2.1]; exact hnf,
             by rw [hMapMetaN]; exact hMetaSubN m hng,
             fun hEq => hng (hEq ▸ List.mem_map.mpr ⟨g, List.getElem_mem hvac.1, rfl⟩)⟩⟩⟩
    obtain ⟨stN, hvacN, hVaN, hPgNEq, hGNotFmrN, hGNotGrpsN, hGMaN,
      hCtxNEq, hMetaNEq, hGrpNEq, hMaNEq, hSecNEq, hFmrNEq, hBrkSNEq, hBrkCNEq, hSt0RelN⟩ := hNestedMain
    have hGAlign16 : g.groupAddr.toNat % 16 = 0 := hGAlign16_0
    have hMap0Props := hGwf.2.2.2.2.2.2.2.2.2.2.2.2.1 hMap0
    have hGNestedFit : 12 + (g.lastIdx + 1) * g.stride ≤ g.nestedBytes := hMap0Props.2.1
    have hGNested64 : g.nestedBytes ≤ 2 ^ 64 := by
      have h1 : g.groupAddr.toNat + g.nestedBytes < Pure.PURE_USER_VA_LIMIT := hMap0Props.2.2
      unfold Pure.PURE_USER_VA_LIMIT at h1; omega
    have hPStride64 : pg.stride ≤ 2 ^ 64 := by
      have hScLt : pg.stride < 2 ^ 31 := by
        rcases hvacN with ⟨hpLt, _, _, req0, off0, _, hinv_w⟩
        have hWGrps : (Pure.withDummyUserAlloc stN pPos' pidx req0 off0).groups =
            stN.groups.set pPos'
              { pg' with slots := pg'.slots.set pidx (.userAlloc stN.nextAllocId req0 off0) } := by
          unfold Pure.withDummyUserAlloc; rw [List.getElem?_eq_getElem hpLt]; dsimp only; rw [hPgNEq]
        have hStr := Pure.MallocngStateInv.stride_lt_2pow31 hinv_w
          { pg' with slots := pg'.slots.set pidx (.userAlloc stN.nextAllocId req0 off0) } (by
            rw [hWGrps, List.mem_iff_getElem]
            exact ⟨pPos', by simp [hpLt], by simp⟩) (by simpa [pg'] using hpg_sc48)
        simpa [Pure.GroupDesc.stride, pg'] using hStr
      omega
    have hPg1Meta : (stN.groups[pPos']'hvacN.1).metaAddr = pg.metaAddr := by rw [hPgNEq]
    have hPg1Sc : (stN.groups[pPos']'hvacN.1).sc = pg.sc := by rw [hPgNEq]
    have hRecCall := hRecAll stN pPos' pidx hvacN (by rw [hPg1Sc]; exact hsc_lt) (by rw [hPg1Sc]; exact hpg_sc48)
    rw [hPg1Meta] at hRecCall
    rw [hCtxNEq, hMetaNEq, hGrpNEq, hMaNEq, hSecNEq, hFmrNEq, hBrkSNEq, hBrkCNEq]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (RODataAtomLoaded malloc_size_classesAtom pl ∗
           AllocCtx (pl.atomAddr malloc_contextAtomId) stN ∗
           MetaSlot gM ∗
           GroupAt x86VmResources vg g ∗
           sepList MetaSlot stN.groups ∗
           GroupAt x86VmResources vg pg ∗
           sepList (GroupAt x86VmResources vg) (stN.groups.take pPos' ++ stN.groups.drop (pPos' + 1)) ∗
           sepList (MetaAreaAt x86VmResources vg stN.secret) stN.metaAreas ∗
           FreeMetaRingSep stN.freeMetaRing ∗
           X86.brkOwn stN.brkStart stN.brkCur ∗
           SlabPool x86VmResources vg physAvail slotsAvail ∗ F)) ?_
    exact nf_b83_nested_wp hSym1 hSym2 hSym6 hvac.1 rfl hvacN hVaN hGmMeta hGmGrp (by rw [hGmMap, hMap0])
      hMap0 hGAlign16 hAllFree vrf0.hlast32 hGSlotsLen hGStride4 hGNestedFit hGNested64
      hGAddr hpidx hPgNEq hpg_sl hpg_sc48 hpoff255 hpoff_str hPStride64 hGNotFmrN hGNotGrpsN
      hGMaN hEraseN.2.2.2.2.2.2.2.2.1 hSt0RelN hRecCall

/-- Shared `B11 -> B12` bounce-keep-in-ring closure when `g` is a singleton retained root `mmap`
    group (`0 < g.mapPages`, `7 ≤ g.sc < 39`, `sizeClassStride g.sc ≤ g.stride`,
    `activeRings[g.sc]? = some [g.groupId]`). -/
private theorem nf_b11_mark_vacated_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {physAvail slotsAvail : Nat} {st : Pure.MallocngState} {gPos idx : Nat} {F : X86.SepProp}
    (hvac : Pure.VacatedSlotState st gPos idx) (hVa : X86VaBounds st)
    (hMpPos : 0 < (st.groups[gPos]'hvac.1).mapPages)
    (hsc7 : 7 ≤ (st.groups[gPos]'hvac.1).sc) (hsc39 : (st.groups[gPos]'hvac.1).sc < 39)
    (hstride : Pure.sizeClassStride (st.groups[gPos]'hvac.1).sc ≤ (st.groups[gPos]'hvac.1).stride)
    (hRingSing : st.activeRings[(st.groups[gPos]'hvac.1).sc]? = some [(st.groups[gPos]'hvac.1).groupId])
    (hInRing : ∀ (hsc : (st.groups[gPos]'hvac.1).sc < st.activeRings.length),
      (st.groups[gPos]'hvac.1).groupId ∈ st.activeRings[(st.groups[gPos]'hvac.1).sc]'hsc) :
    let g := st.groups[gPos]'hvac.1
    (AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
     sepList MetaSlot st.groups ∗
     sepList (GroupAt x86VmResources vg) st.groups ∗
     sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
     FreeMetaRingSep st.freeMetaRing ∗
     X86.brkOwn st.brkStart st.brkCur ∗
     SlabPool x86VmResources vg physAvail slotsAvail ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab
        (fun rets => |==> (nfPostStepStrong vg pl physAvail slotsAvail st gPos hvac.1 rets ∗ F))
        (fun rets => |==> (nfPostStepStrong vg pl physAvail slotsAvail st gPos hvac.1 rets ∗ F))
        onExit 11
        [.int .w64 g.metaAddr, .int .w64 (BitVec.zeroExtend 64 (1#32 <<< idx))] := by
  intro g
  have hsc48 : g.sc < 48 := by have : g.sc < 39 := hsc39; omega
  have hRes := Pure.markVacatedSlotFreed_inv hvac ⟨hsc48, hstride, hInRing⟩
  obtain ⟨hInv', hTbl', hMa', hFmr', hMetaMap', hPhys'⟩ := hRes
  let st' := Pure.markVacatedSlotFreedState st gPos idx
  let g' : Pure.GroupDesc := { g with freedMask := g.freedMask ||| (1#32 <<< idx) }
  have hSt'Eq : st' = { st with groups := st.groups.set gPos g' } := by
    unfold st' Pure.markVacatedSlotFreedState; rw [List.getElem?_eq_getElem hvac.1]
  have hCtxEq : AllocCtx (pl.atomAddr malloc_contextAtomId) st' =
      AllocCtx (pl.atomAddr malloc_contextAtomId) st := by
    have hHead : ∀ k, activeRingHead st' k = activeRingHead st k := by
      intro k; unfold activeRingHead; rw [hSt'Eq]; dsimp only
      cases (st.activeRings.getD k []).head? with
      | none => rfl
      | some gid => exact Pure.find_set_metaAddr_pub st.groups gPos hvac.1 g' rfl rfl gid
    unfold AllocCtx freeMetaHead Pure.NUM_SIZE_CLASSES
    have hM : (List.range 48).map (activeRingHead st') = (List.range 48).map (activeRingHead st) :=
      List.map_congr_left fun k _ => hHead k
    rw [hM, hSt'Eq]
  have hMetaSplit := sepList_extract MetaSlot st.groups gPos hvac.1
  obtain ⟨Fm, hMOpen, hMClose⟩ := metaSlot_focus_masks g
  have hMetaSet : sepList MetaSlot st'.groups =
      (MetaSlot g' ∗ sepList MetaSlot (st.groups.take gPos ++ st.groups.drop (gPos + 1))) := by
    rw [hSt'Eq]; dsimp only
    have := sepList_extract MetaSlot (st.groups.set gPos g') gPos (by simp [hvac.1])
    simpa [List.take_set_of_le (Nat.le_refl _), List.drop_set_of_lt (Nat.lt_succ_self _)] using this
  have hGrpEq : sepList (GroupAt x86VmResources vg) st'.groups =
      sepList (GroupAt x86VmResources vg) st.groups := by
    rw [hSt'Eq]; dsimp only
    refine sepList_congr (by simp) fun k hk1 hk2 => ?_
    by_cases hkg : k = gPos
    · subst k; rw [List.getElem_set_self]; unfold GroupAt; rfl
    · rw [List.getElem_set_ne (Ne.symm hkg)]
  have hMOpen2 : MetaSlot g = (X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
      (X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗ Fm)) := by
    rw [hMOpen]; sep_perm
  rw [hMetaSplit, hMOpen2]
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗ _)) ?_
  refine nf_b11_wp (oldFreed := g.freedMask) (selfMask := 1#32 <<< idx) ?_
  refine X86.Entails.trans ?_ (X86.bupd_intro _)
  dsimp only [nfPostStepStrong]
  refine X86.Entails.trans ?_ (X86.sepConj_mono_left _ (X86.sepExists_intro _ st'))
  refine X86.Entails.trans ?_ (X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left
    ⟨⟨0, rfl, by decide,
      nf_callPost_markVacated_singletonRetain hvac hVa hMpPos hstride hsc7 hsc39 hRingSing hInRing⟩,
     fun m hnf hng => ⟨by rwa [hFmr'], by rwa [hMetaMap']⟩⟩ X86.Entails.rfl))
  refine X86.Entails.trans ?_ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _
    (X86.pure_sepConj_intro_left ⟨hInv', x86VaBounds_markVacatedSlotFreed hVa⟩ X86.Entails.rfl)))
  have hMClose' := hMClose g.availMask (g.freedMask ||| (1#32 <<< idx))
  have hBrkEq : X86.brkOwn st'.brkStart st'.brkCur = X86.brkOwn st.brkStart st.brkCur := by rw [hSt'Eq]
  have hSecEq : st'.secret = st.secret := by rw [hSt'Eq]
  rw [hCtxEq, hMetaSet, ← hMClose', hGrpEq, hMa', hFmr', hBrkEq, hSecEq]
  simp only [beq_self_eq_true, ↓reduceIte, X86.sepConj_emp]
  sep_perm

/-! ### 5.2 Factored All-Free Unlink / Bounce-Keep Helpers (`B19`, `B29`, `B28`, `B80`, `B18`, `B24`, `B14`) -/

private abbrev NfRecAll (vg : VaGranularity) (pl : LinkPlacement) (envCtx : x86V4Arch.EnvCtx)
    (physAvail slotsAvail : Nat) (st0 : Pure.MallocngState) (gPos0 idx : Nat)
    (hvac : Pure.VacatedSlotState st0 gPos0 idx) : Prop :=
  ∀ (st1 : Pure.MallocngState) (pPos' pidx : Nat) (hvac1 : Pure.VacatedSlotState st1 pPos' pidx),
    let pg1 := st1.groups[pPos']'hvac1.1
    (st0.groups[gPos0]'hvac.1).sc < pg1.sc → pg1.sc < 48 →
    x86V4Arch.hasCall envCtx 5 ccSysv6Ret2
      { cc := ccSysv6Ret2
        pre := fun args => |==> (match args with
          | .int .w64 aMeta :: .int .w64 aIdx :: _ =>
            ⌜aMeta = pg1.metaAddr ∧ aIdx = BitVec.ofNat 64 pidx⌝ ∗
            VacatedHeapInv x86VmResources vg pl physAvail slotsAvail st1 pPos' pidx
          | _ => ⌜False⌝)
        post := fun _ rets => nfPostStepStrong vg pl physAvail slotsAvail st1 pPos' hvac1.1 rets }

private theorem nf_find_group_eq_of_nodup {gs : List Pure.GroupDesc}
    (hnd : (gs.map Pure.GroupDesc.groupId).Nodup) {k : Nat} (hk : k < gs.length) :
    (match gs.find? (fun x => x.groupId == (gs[k]'hk).groupId) with
     | some x => x.metaAddr | none => 0#64) = (gs[k]'hk).metaAddr := by
  induction gs generalizing k with
  | nil => nomatch hk
  | cons a rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
    cases k with
    | zero => simp
    | succ k' =>
      have hne : (a.groupId == (rest[k']'(Nat.lt_of_succ_lt_succ hk)).groupId) = false := by
        refine beq_false_of_ne fun hEq => hnot ?_
        rw [hEq]; exact List.mem_map.mpr ⟨rest[k']'(Nat.lt_of_succ_lt_succ hk), List.getElem_mem _, rfl⟩
      simp only [List.find?_cons, List.getElem_cons_succ, hne]
      exact ih hnd' (Nat.lt_of_succ_lt_succ hk)

private theorem nf_find_eraseAt_of_ne (gs : List Pure.GroupDesc) (i : Nat)
    (hi : i < gs.length) (gid : Nat) (hne : gid ≠ (gs[i]'hi).groupId) :
    (Pure.eraseAt gs i).find? (fun x => x.groupId == gid) =
      gs.find? (fun x => x.groupId == gid) := by
  induction gs generalizing i with
  | nil => nomatch hi
  | cons a rest ih =>
    cases i with
    | zero =>
      simp only [Pure.eraseAt, List.take_zero, List.drop_succ_cons, List.drop_zero,
        List.nil_append, List.find?_cons]
      have hbf : (a.groupId == gid) = false := beq_false_of_ne (Ne.symm hne)
      rw [hbf]
    | succ i' =>
      simp only [Pure.eraseAt, List.take_succ_cons, List.drop_succ_cons, List.cons_append, List.find?_cons]
      cases h : (a.groupId == gid)
      · exact ih i' (Nat.lt_of_succ_lt_succ hi) hne
      · rfl

private theorem nf_group_metaAddr_ne_zero {st0 : Pure.MallocngState} {gPos0 idx k : Nat}
    (hvac : Pure.VacatedSlotState st0 gPos0 idx) (hk : k < st0.groups.length) :
    (st0.groups[k]'hk).metaAddr ≠ 0#64 := by
  rcases hvac with ⟨hgPos, _, _, req0, off0, _, hinv_w⟩
  let g := st0.groups[gPos0]'hgPos
  have hWGrps : (Pure.withDummyUserAlloc st0 gPos0 idx req0 off0).groups =
      st0.groups.set gPos0
        { g with slots := g.slots.set idx (.userAlloc st0.nextAllocId req0 off0) } := by
    unfold Pure.withDummyUserAlloc; rw [List.getElem?_eq_getElem hgPos]
  by_cases hkg : k = gPos0
  · subst hkg
    have hgw := hinv_w.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      { g with slots := g.slots.set idx (.userAlloc st0.nextAllocId req0 off0) } (by
        rw [hWGrps, List.mem_iff_getElem]; exact ⟨k, by simp [hk], by simp⟩)
    exact hgw.2.1
  · have hgw := hinv_w.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (st0.groups[k]'hk) (by
        rw [hWGrps, List.mem_iff_getElem]
        exact ⟨k, by simp [hk], by simp [List.getElem_set_ne (Ne.symm hkg)]⟩)
    exact hgw.2.1

private theorem nf_find_in_ring {st0 : Pure.MallocngState} {gPos0 idx : Nat}
    (hvac : Pure.VacatedSlotState st0 gPos0 idx)
    (hsc48 : (st0.groups[gPos0]'hvac.1).sc < 48)
    (hNextNz : (st0.groups[gPos0]'hvac.1).nextMeta ≠ 0#64) :
    ∃ (hsc : (st0.groups[gPos0]'hvac.1).sc < st0.activeRings.length)
      (rIdx : Nat) (hrIdx : rIdx < (st0.activeRings[(st0.groups[gPos0]'hvac.1).sc]'hsc).length),
      (st0.activeRings[(st0.groups[gPos0]'hvac.1).sc]'hsc)[rIdx]'hrIdx =
        (st0.groups[gPos0]'hvac.1).groupId := by
  have vrf0 := extract_vacatedRingFacts hvac
  let g := st0.groups[gPos0]'hvac.1
  have hsc48' : g.sc < 48 := hsc48
  have hsc : g.sc < st0.activeRings.length := by have := vrf0.hrings_len; omega
  have hMem : g.groupId ∈ st0.activeRings[g.sc]'hsc := by
    by_cases hM : (g.availMask ||| g.freedMask) = 0#32
    · have hav0 : g.availMask = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i
        have := congrArg (fun x => x.getLsbD i) hM
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
        simp [this.1]
      have hfm0 : g.freedMask = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i
        have := congrArg (fun x => x.getLsbD i) hM
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
        simp [this.2]
      by_cases hHd : activeRingHead st0 g.sc = g.metaAddr
      · exact vrf0.hhead_in_ring hsc48' hHd hsc
      · exact absurd (vrf0.hzero_not_head_not_in_ring hsc48' hav0 hfm0 hHd).2.1 hNextNz
    · exact vrf0.hmask_ne0_in_ring hsc48' hM hsc
  rcases List.mem_iff_getElem.mp hMem with ⟨rIdx, hrIdx, hEq⟩
  exact ⟨hsc, rIdx, hrIdx, hEq⟩

private theorem nf_ringNext_getElem {xs : List (BitVec 64)} {i : Nat} (hne : xs ≠ []) :
    Pure.ringNext xs i = xs[(i + 1) % xs.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hne)) := by
  unfold Pure.ringNext
  have hE : xs.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
  rw [hE]
  simp only [Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (Nat.mod_lt _ (List.length_pos_iff.mpr hne)), Option.getD_some]

private theorem nf_singleton_ring_of_next_eq_self {st0 : Pure.MallocngState} {gPos0 idx : Nat}
    (hvac : Pure.VacatedSlotState st0 gPos0 idx)
    (hsc48 : (st0.groups[gPos0]'hvac.1).sc < 48)
    (hNextSelf : (st0.groups[gPos0]'hvac.1).nextMeta = (st0.groups[gPos0]'hvac.1).metaAddr) :
    ∃ (hsc : (st0.groups[gPos0]'hvac.1).sc < st0.activeRings.length),
      st0.activeRings[(st0.groups[gPos0]'hvac.1).sc]'hsc = [(st0.groups[gPos0]'hvac.1).groupId] ∧
      activeRingHead st0 (st0.groups[gPos0]'hvac.1).sc = (st0.groups[gPos0]'hvac.1).metaAddr := by
  have vrf0 := extract_vacatedRingFacts hvac
  let g := st0.groups[gPos0]'hvac.1
  obtain ⟨hsc, rIdx, hrIdx, hrEq⟩ := nf_find_in_ring hvac hsc48
    (hNextSelf ▸ nf_group_metaAddr_ne_zero hvac hvac.1)
  let ring := st0.activeRings[g.sc]'hsc
  have hrIdx' : rIdx < ring.length := hrIdx
  obtain ⟨rn1, rn2, _, rn4⟩ := vrf0.hring_inv g.sc hsc
  have hLen1 : ring.length = 1 := by
    by_cases h2 : 2 ≤ ring.length
    · exfalso
      have hLinks := rn4 rIdx hrIdx' gPos0 hvac.1 hrEq.symm
      let nextIdx := (rIdx + 1) % ring.length
      have hNextLt : nextIdx < ring.length := Nat.mod_lt _ (by omega)
      have hNeIdx : nextIdx ≠ rIdx := by
        dsimp only [nextIdx]
        by_cases hlast : rIdx + 1 = ring.length
        · rw [hlast, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      obtain ⟨k, hk, hkId, _⟩ := rn2 (ring[nextIdx]'hNextLt) (List.getElem_mem hNextLt)
      have hNextEq : g.nextMeta = (st0.groups[k]'hk).metaAddr := by
        have hRPos : 0 < ring.length := by omega
        rw [hLinks.2, nf_ringNext_getElem (by simp; exact List.ne_nil_of_length_pos hRPos)]
        simp only [List.length_map, List.getElem_map]
        change (match st0.groups.find? (fun x => x.groupId == ring[nextIdx]'hNextLt) with
          | some x => x.metaAddr | none => 0#64) = _
        rw [← hkId, nf_find_group_eq_of_nodup vrf0.hgid_nd hk]
      have hkEq : k = gPos0 := nodup_getElem_inj vrf0.hmeta_nd (by simp [hk]) (by simp [hvac.1]) (by
        simp only [List.getElem_map]; rw [← hNextEq, hNextSelf])
      subst hkEq
      exact hNeIdx (nodup_getElem_inj rn1 hNextLt hrIdx' (by rw [← hkId, hrEq]))
    · omega
  have hr0 : rIdx = 0 := by omega
  subst hr0
  have hSing : ring = [g.groupId] := by
    cases hR : ring with
    | nil => simp [hR] at hLen1
    | cons a l =>
      cases l with
      | nil =>
        have hrEq' : ring[0]'hrIdx' = g.groupId := hrEq
        have : a = g.groupId := by simpa [hR] using hrEq'
        rw [this]
      | cons _ _ => simp [hR] at hLen1
  refine ⟨hsc, hSing, ?_⟩
  unfold activeRingHead
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsc, Option.getD_some]
  change (match ring.head? with | none => 0#64 | some gid => _) = _
  rw [hSing]; simp only [List.head?_cons]
  exact nf_find_group_eq_of_nodup vrf0.hgid_nd hvac.1

private theorem nf_b19_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {physAvail slotsAvail : Nat} {st0 : Pure.MallocngState} {gPos0 idx : Nat}
    {vNext : BitVec 64} {F : X86.SepProp}
    (hSym1 : envCtx.symAddr 1 = pl.atomAddr malloc_contextAtomId)
    (hSym2 : envCtx.symAddr 2 = pl.atomAddr malloc_size_classesAtomId)
    (hSym3 : envCtx.symAddr 3 = pl.atomAddr malloc_contextAtomId + 848#64)
    (hSym4 : envCtx.symAddr 4 = pl.atomAddr malloc_contextAtomId + 912#64)
    (hSym6 : envCtx.symAddr 6 = pl.atomAddr malloc_contextAtomId + 16#64)
    (hvac : Pure.VacatedSlotState st0 gPos0 idx) (hVa0 : X86VaBounds st0)
    (hall : (1#32 <<< idx) + ((st0.groups[gPos0]'hvac.1).freedMask ||| (st0.groups[gPos0]'hvac.1).availMask) =
      Pure.fullSlotMask32 (st0.groups[gPos0]'hvac.1).lastIdx)
    (hsc48 : (st0.groups[gPos0]'hvac.1).sc < 48)
    (hNext0 : (st0.groups[gPos0]'hvac.1).nextMeta = 0#64)
    (hRecAll : NfRecAll vg pl envCtx physAvail slotsAvail st0 gPos0 idx hvac) :
    let g := st0.groups[gPos0]'hvac.1
    (RODataAtomLoaded malloc_size_classesAtom pl ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st0 ∗
     sepList MetaSlot st0.groups ∗
     sepList (GroupAt x86VmResources vg) st0.groups ∗
     sepList (MetaAreaAt x86VmResources vg st0.secret) st0.metaAreas ∗
     FreeMetaRingSep st0.freeMetaRing ∗
     X86.brkOwn st0.brkStart st0.brkCur ∗
     SlabPool x86VmResources vg physAvail slotsAvail ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab
        (fun rets => |==> (nfPostStepStrong vg pl physAvail slotsAvail st0 gPos0 hvac.1 rets ∗ F))
        (fun rets => |==> (nfPostStepStrong vg pl physAvail slotsAvail st0 gPos0 hvac.1 rets ∗ F))
        onExit 19
        [.int .w64 (BitVec.ofNat 64 g.sc),
         .int .w64 (BitVec.ofNat 64 g.sc),
         .int .w64 g.metaAddr,
         .int .w64 vNext,
         .int .w64 (BitVec.ofNat 64 g.lastIdx)] := by
  intro g
  have vrf0 := extract_vacatedRingFacts hvac
  have hNotIn : ∀ (hsc : g.sc < st0.activeRings.length), g.groupId ∉ st0.activeRings[g.sc]'hsc := by
    intro hsc hmem
    obtain ⟨_, rn2, _, rn4⟩ := vrf0.hring_inv g.sc hsc
    rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, hEq⟩
    have hLinks := rn4 i hi gPos0 hvac.1 hEq.symm
    have hlen : 0 < (st0.activeRings[g.sc]'hsc).length := by omega
    let j := (i + 1) % (st0.activeRings[g.sc]'hsc).length
    have hj : j < (st0.activeRings[g.sc]'hsc).length := Nat.mod_lt _ hlen
    obtain ⟨k, hk, hkId, _⟩ := rn2 ((st0.activeRings[g.sc]'hsc)[j]'hj) (List.getElem_mem hj)
    have hNextEq : g.nextMeta = (st0.groups[k]'hk).metaAddr := by
      rw [hLinks.2, nf_ringNext_getElem (by simp; exact List.ne_nil_of_length_pos hlen)]
      simp only [List.length_map, List.getElem_map]
      change (match st0.groups.find? (fun x => x.groupId == (st0.activeRings[g.sc]'hsc)[j]'hj) with
        | some x => x.metaAddr | none => 0#64) = _
      rw [← hkId, nf_find_group_eq_of_nodup vrf0.hgid_nd hk]
    exact nf_group_metaAddr_ne_zero hvac hk (hNextEq.symm.trans hNext0)
  wp_erased_enter; repeat wp_erased_pure
  wp_erased_term
  have hS1 : x86V4Arch.symAddr envCtx 1 = pl.atomAddr malloc_contextAtomId := hSym1
  rw [hS1]
  have hSc48g : g.sc < 48 := hsc48
  have hUsageLen : st0.usageByClass.length = 48 := vrf0.husage_len
  have hScU : g.sc < st0.usageByClass.length := by omega
  let usage' := st0.usageByClass.set g.sc
    ((st0.usageByClass[g.sc]'hScU) - BitVec.ofNat 64 (g.lastIdx + 1))
  let stBase := Pure.unlinkAndEraseMmapGroupState st0 gPos0 none usage'
  have hCtxEq : AllocCtx (pl.atomAddr malloc_contextAtomId) { st0 with usageByClass := usage' } =
      AllocCtx (pl.atomAddr malloc_contextAtomId) stBase := by
    have hHead : ∀ k, activeRingHead { st0 with usageByClass := usage' } k = activeRingHead stBase k := by
      intro k
      unfold activeRingHead stBase Pure.unlinkAndEraseMmapGroupState
      rw [List.getElem?_eq_getElem hvac.1]; dsimp only
      cases hHd : (st0.activeRings.getD k []).head? with
      | none => rfl
      | some gid =>
        have hNeG : gid ≠ g.groupId := by
          intro hEq; subst hEq
          have hk48 : k < st0.activeRings.length := by
            by_cases hlt : k < st0.activeRings.length
            · exact hlt
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hHd
              simp at hHd
          have hMem : g.groupId ∈ st0.activeRings[k]'hk48 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk48, Option.getD_some] at hHd
            exact List.mem_of_head? hHd
          obtain ⟨j, hj, hjId, hjSc⟩ := (vrf0.hring_inv k hk48).2.1 g.groupId hMem
          have hjEq : j = gPos0 := nodup_getElem_inj vrf0.hgid_nd (by simp [hj]) (by simp [hvac.1]) (by
            simp only [List.getElem_map]; exact hjId)
          subst hjEq
          have hkEq : k = g.sc := hjSc.symm
          subst hkEq
          exact hNotIn hk48 hMem
        dsimp only
        rw [nf_find_eraseAt_of_ne st0.groups gPos0 hvac.1 gid hNeG]
    unfold AllocCtx freeMetaHead Pure.NUM_SIZE_CLASSES
    have hM : (List.range 48).map (activeRingHead { st0 with usageByClass := usage' }) =
        (List.range 48).map (activeRingHead stBase) :=
      List.map_congr_left fun k _ => hHead k
    rw [hM]; unfold stBase Pure.unlinkAndEraseMmapGroupState; rw [List.getElem?_eq_getElem hvac.1]
  have hMetaEr := sepList_eraseAt MetaSlot st0.groups gPos0 hvac.1
  have hGrpEr := sepList_eraseAt (GroupAt x86VmResources vg) st0.groups gPos0 hvac.1
  have hStBaseGrps : stBase.groups = Pure.eraseAt st0.groups gPos0 := by
    unfold stBase Pure.unlinkAndEraseMmapGroupState; rw [List.getElem?_eq_getElem hvac.1]
  have hStBaseFields : stBase.metaAreas = st0.metaAreas ∧ stBase.secret = st0.secret ∧
      stBase.freeMetaRing = st0.freeMetaRing ∧ stBase.brkStart = st0.brkStart ∧
      stBase.brkCur = st0.brkCur := by
    unfold stBase Pure.unlinkAndEraseMmapGroupState; rw [List.getElem?_eq_getElem hvac.1]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hSextSc : BitVec.ofNat 64 g.sc = BitVec.signExtend 64 (BitVec.ofNat 32 g.sc) := by
    have hAll : ∀ s : Fin 48, BitVec.ofNat 64 s.1 = BitVec.signExtend 64 (BitVec.ofNat 32 s.1) := by decide
    exact hAll ⟨g.sc, hSc48g⟩
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (AllocCtx (pl.atomAddr malloc_contextAtomId) st0 ∗ _)) ?_
  rw [show [Val.int W.w64 (BitVec.ofNat 64 g.sc), Val.int W.w64 (BitVec.ofNat 64 g.sc),
      Val.int W.w64 g.metaAddr, Val.int W.w64 (pl.atomAddr malloc_contextAtomId), Val.int W.w64 vNext,
      Val.int W.w64 (BitVec.ofNat 64 g.lastIdx)] =
    [Val.int W.w64 (BitVec.ofNat 64 g.sc), Val.int W.w64 (BitVec.signExtend 64 (BitVec.ofNat 32 g.sc)),
      Val.int W.w64 g.metaAddr, Val.int W.w64 (pl.atomAddr malloc_contextAtomId), Val.int W.w64 vNext,
      Val.int W.w64 (BitVec.ofNat 64 g.lastIdx)] by rw [← hSextSc]]
  refine nf_b20_usage_wp hSc48g hUsageLen vrf0.hlast32 ?_
  refine X86.Entails.trans ?_
    (nf_b83_after_unlink_wp hSym1 hSym2 hSym3 hSym4 hSym6 hvac hVa0 hall
      (gM := g) rfl rfl rfl rfl rfl rfl (optRIdx := none) (Or.inr hNotIn)
      (usage' := usage')
      (Or.inl ⟨hsc48, hScU, by dsimp only [usage']; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hScU]; rfl⟩)
      (stSp := stBase) (Or.inl rfl) hRecAll)
  rw [hCtxEq, hMetaEr, hGrpEr, ← hStBaseGrps,
      hStBaseFields.1, hStBaseFields.2.1, hStBaseFields.2.2.1, hStBaseFields.2.2.2.1, hStBaseFields.2.2.2.2]
  sep_perm

private theorem nf_b29_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {physAvail slotsAvail : Nat} {st0 : Pure.MallocngState} {gPos0 idx : Nat}
    {v3 : Val} {F : X86.SepProp}
    (hSym1 : envCtx.symAddr 1 = pl.atomAddr malloc_contextAtomId)
    (hSym2 : envCtx.symAddr 2 = pl.atomAddr malloc_size_classesAtomId)
    (hSym3 : envCtx.symAddr 3 = pl.atomAddr malloc_contextAtomId + 848#64)
    (hSym4 : envCtx.symAddr 4 = pl.atomAddr malloc_contextAtomId + 912#64)
    (hSym6 : envCtx.symAddr 6 = pl.atomAddr malloc_contextAtomId + 16#64)
    (hvac : Pure.VacatedSlotState st0 gPos0 idx) (hVa0 : X86VaBounds st0)
    (hall : (1#32 <<< idx) + ((st0.groups[gPos0]'hvac.1).freedMask ||| (st0.groups[gPos0]'hvac.1).availMask) =
      Pure.fullSlotMask32 (st0.groups[gPos0]'hvac.1).lastIdx)
    (hsc48 : (st0.groups[gPos0]'hvac.1).sc < 48)
    (hNextSelf : (st0.groups[gPos0]'hvac.1).nextMeta = (st0.groups[gPos0]'hvac.1).metaAddr)
    (hRecAll : NfRecAll vg pl envCtx physAvail slotsAvail st0 gPos0 idx hvac) :
    let g := st0.groups[gPos0]'hvac.1
    (RODataAtomLoaded malloc_size_classesAtom pl ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st0 ∗
     sepList MetaSlot st0.groups ∗
     sepList (GroupAt x86VmResources vg) st0.groups ∗
     sepList (MetaAreaAt x86VmResources vg st0.secret) st0.metaAreas ∗
     FreeMetaRingSep st0.freeMetaRing ∗
     X86.brkOwn st0.brkStart st0.brkCur ∗
     SlabPool x86VmResources vg physAvail slotsAvail ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab
        (fun rets => |==> (nfPostStepStrong vg pl physAvail slotsAvail st0 gPos0 hvac.1 rets ∗ F))
        (fun rets => |==> (nfPostStepStrong vg pl physAvail slotsAvail st0 gPos0 hvac.1 rets ∗ F))
        onExit 29
        [.int .w64 (activeRingHead st0 g.sc),
         .int .w64 (BitVec.ofNat 64 g.sc),
         .int .w64 g.metaAddr,
         .int .w64 (pl.atomAddr malloc_contextAtomId),
         v3] := by
  intro g
  have vrf0 := extract_vacatedRingFacts hvac
  obtain ⟨hsc, hRingSing, _⟩ := nf_singleton_ring_of_next_eq_self hvac hsc48 hNextSelf
  have hrIdx : 0 < (st0.activeRings[g.sc]'hsc).length := by rw [hRingSing]; simp
  have hrEq : (st0.activeRings[g.sc]'hsc)[0]'hrIdx = g.groupId := by
    dsimp only [g]; simp only [hRingSing, List.getElem_cons_zero]
  let stBase0 := Pure.unlinkAndEraseMmapGroupState st0 gPos0 (some 0) st0.usageByClass
  have hStBase0Eq : stBase0 =
      { st0 with
        groups := Pure.eraseAt st0.groups gPos0
        activeRings := st0.activeRings.set g.sc [] } := by
    unfold stBase0 Pure.unlinkAndEraseMmapGroupState
    rw [List.getElem?_eq_getElem hvac.1]; dsimp only
    have hRestNil : Pure.eraseAt (st0.activeRings.getD g.sc []) 0 = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsc, Option.getD_some, hRingSing]; rfl
    rw [hRestNil]
    congr 1
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    rw [List.getElem_map]
    have hNeGid : ((Pure.eraseAt st0.groups gPos0)[j]'hj2).groupId ≠ g.groupId := by
      have hTakeLen : (st0.groups.take gPos0).length = gPos0 := by simp [Nat.le_of_lt hvac.1]
      have hjLt : (if j < gPos0 then j else j + 1) < st0.groups.length := by
        have := Pure.eraseAt_length hvac.1; split <;> omega
      have hGetEr : (Pure.eraseAt st0.groups gPos0)[j]'hj2 =
          st0.groups[if j < gPos0 then j else j + 1]'hjLt := by
        by_cases hlt : j < gPos0
        · simp only [Pure.eraseAt, hlt, ↓reduceIte]
          rw [List.getElem_append_left (by omega : j < (st0.groups.take gPos0).length), List.getElem_take]
        · simp only [Pure.eraseAt, hlt, ↓reduceIte]
          rw [List.getElem_append_right (by omega : (st0.groups.take gPos0).length ≤ j), List.getElem_drop]
          congr 1; omega
      intro hEq
      have hPosEq : (if j < gPos0 then j else j + 1) = gPos0 := by
        apply nodup_getElem_inj vrf0.hgid_nd (by simp [hjLt]) (by simp [hvac.1])
        simp only [List.getElem_map]
        rw [← hGetEr]; exact hEq
      split at hPosEq <;> omega
    exact dequeueGroupMap_of_not_mem g.groupId [] [] _ hNeGid (by simp)
  have hHead0 : activeRingHead stBase0 g.sc = 0#64 := by
    unfold activeRingHead; rw [hStBase0Eq]; dsimp only
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_set]; exact hsc),
        Option.getD_some, List.getElem_set_self]; rfl
  have hHeadOther : ∀ k, k < Pure.NUM_SIZE_CLASSES → k ≠ g.sc →
      activeRingHead stBase0 k = activeRingHead st0 k := by
    intro k _ hkNe
    unfold activeRingHead; rw [hStBase0Eq]; dsimp only
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hkNe)]
    cases hHd : (st0.activeRings[k]?.getD []).head? with
    | none => rfl
    | some gid =>
      have hNeG : gid ≠ g.groupId := by
        intro hEq; subst hEq
        have hkLen : k < st0.activeRings.length := by
          by_cases hlt : k < st0.activeRings.length
          · exact hlt
          · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hHd; simp at hHd
        have hMem : g.groupId ∈ st0.activeRings[k]'hkLen := by
          rw [List.getElem?_eq_getElem hkLen, Option.getD_some] at hHd
          exact List.mem_of_head? hHd
        obtain ⟨j, hj, hjId, hjSc⟩ := (vrf0.hring_inv k hkLen).2.1 g.groupId hMem
        have hjEq : j = gPos0 := nodup_getElem_inj vrf0.hgid_nd (by simp [hj]) (by simp [hvac.1]) (by
          simp only [List.getElem_map]; exact hjId)
        subst hjEq; exact hkNe hjSc.symm
      dsimp only
      rw [nf_find_eraseAt_of_ne st0.groups gPos0 hvac.1 gid hNeG]
  obtain ⟨Fctx, hCtxO, hCtxC⟩ := allocCtx_focus_active_update (pl.atomAddr malloc_contextAtomId)
    st0 stBase0 hsc48
    (by rw [hStBase0Eq]) (by rw [hStBase0Eq]) (by rw [hStBase0Eq]) (by rw [hStBase0Eq])
    (by rw [hStBase0Eq]) (by rw [hStBase0Eq]) (by rw [hStBase0Eq]) (by rw [hStBase0Eq])
    (by rw [hStBase0Eq]) (by rw [hStBase0Eq]) (by rw [hStBase0Eq]) (by rw [hStBase0Eq])
    (by rw [hStBase0Eq]) (by rw [hStBase0Eq]) (by rw [hStBase0Eq]) (by rw [hStBase0Eq])
    hHeadOther
  rw [hCtxO]
  wp_erased_enter; repeat wp_erased_pure
  have hAddrAct : pl.atomAddr malloc_contextAtomId + (BitVec.ofNat 64 g.sc <<< 3#64) + 80#64 =
      pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc) := by
    have hShl : BitVec.ofNat 64 g.sc <<< 3#64 = BitVec.ofNat 64 (8 * g.sc) := by
      apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; omega
    rw [hShl]; bv_omega
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc)) .full
           (AsmCore.leBytes64 (activeRingHead st0 g.sc)) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
    (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc))
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Val.as64]; exact hAddrAct)
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  change (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc)) .full
    (AsmCore.leBytes64 0#64) ∗ _) ⊢ _
  wp_erased_term
  have hMetaEr := sepList_eraseAt MetaSlot st0.groups gPos0 hvac.1
  have hGrpEr := sepList_eraseAt (GroupAt x86VmResources vg) st0.groups gPos0 hvac.1
  have hGrpsEq : stBase0.groups = Pure.eraseAt st0.groups gPos0 := by rw [hStBase0Eq]
  rw [← hHead0]
  refine X86.Entails.trans (by
    rw [hMetaEr, hGrpEr, ← hGrpsEq, ← hCtxC]; sep_perm :
    _ ⊢ (MetaSlot g ∗
         AllocCtx (pl.atomAddr malloc_contextAtomId) stBase0 ∗
         sepList MetaSlot stBase0.groups ∗
         sepList (GroupAt x86VmResources vg) stBase0.groups ∗
         (RODataAtomLoaded malloc_size_classesAtom pl ∗
          GroupAt x86VmResources vg g ∗
          sepList (MetaAreaAt x86VmResources vg st0.secret) st0.metaAreas ∗
          FreeMetaRingSep st0.freeMetaRing ∗
          X86.brkOwn st0.brkStart st0.brkCur ∗
          SlabPool x86VmResources vg physAvail slotsAvail ∗ F))) ?_
  refine nf_b81_clear_wp hsc48
    (fun _ _ hHd hNe => absurd (hHd.symm.trans hHead0) hNe)
    (fun _ v3' => by
      have hUlen0 : stBase0.usageByClass.length = 48 := by rw [hStBase0Eq]; exact vrf0.husage_len
      have hSc48g : g.sc < 48 := hsc48
      refine nf_b82_usage_wp (gM := { g with prevMeta := 0#64, nextMeta := 0#64 })
        hUlen0 (by dsimp only; omega) vrf0.hlast32 ?_
      dsimp only; simp only [hSc48g, ↓reduceDIte]
      have hScU : g.sc < st0.usageByClass.length := by have := vrf0.husage_len; have := hsc48; omega
      let usage' := st0.usageByClass.set g.sc
        ((st0.usageByClass[g.sc]'hScU) - BitVec.ofNat 64 (g.lastIdx + 1))
      let stBase := Pure.unlinkAndEraseMmapGroupState st0 gPos0 (some 0) usage'
      let u0' := stBase0.usageByClass.set g.sc
        ((stBase0.usageByClass[g.sc]'(by omega)) - BitVec.ofNat 64 (g.lastIdx + 1))
      have hStBaseEq : { stBase0 with usageByClass := u0' } = stBase := by
        simp [stBase, stBase0, Pure.unlinkAndEraseMmapGroupState, u0', usage',
          List.getElem?_eq_getElem hvac.1]
      have hBF : stBase.groups = stBase0.groups ∧ stBase.metaAreas = st0.metaAreas ∧
          stBase.secret = st0.secret ∧ stBase.freeMetaRing = st0.freeMetaRing ∧
          stBase.brkStart = st0.brkStart ∧ stBase.brkCur = st0.brkCur := by
        rw [← hStBaseEq]; dsimp only
        rw [hStBase0Eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      rw [hStBaseEq]
      refine X86.Entails.trans ?_
        (nf_b83_after_unlink_wp hSym1 hSym2 hSym3 hSym4 hSym6 hvac hVa0 hall
          (gM := { g with prevMeta := 0#64, nextMeta := 0#64 }) rfl rfl rfl rfl rfl rfl
          (optRIdx := some 0) ⟨hsc48, hsc, hrIdx, hrEq⟩
          (usage' := usage')
          (Or.inl ⟨hsc48, hScU, by dsimp only [usage']; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hScU]; rfl⟩)
          (stSp := stBase) (Or.inl rfl) hRecAll)
      rw [hBF.1, hBF.2.1, hBF.2.2.1, hBF.2.2.2.1, hBF.2.2.2.2.1, hBF.2.2.2.2.2]
      sep_perm)
    (fun _ hPos hhPos _ hHd hNe => absurd (hHd.symm.trans hHead0) hNe)

private theorem nf_b28_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {physAvail slotsAvail : Nat} {st0 : Pure.MallocngState} {gPos0 idx : Nat}
    {vNext : BitVec 64} {F : X86.SepProp}
    (hSym1 : envCtx.symAddr 1 = pl.atomAddr malloc_contextAtomId)
    (hSym2 : envCtx.symAddr 2 = pl.atomAddr malloc_size_classesAtomId)
    (hSym3 : envCtx.symAddr 3 = pl.atomAddr malloc_contextAtomId + 848#64)
    (hSym4 : envCtx.symAddr 4 = pl.atomAddr malloc_contextAtomId + 912#64)
    (hSym6 : envCtx.symAddr 6 = pl.atomAddr malloc_contextAtomId + 16#64)
    (hvac : Pure.VacatedSlotState st0 gPos0 idx) (hVa0 : X86VaBounds st0)
    (hall : (1#32 <<< idx) + ((st0.groups[gPos0]'hvac.1).freedMask ||| (st0.groups[gPos0]'hvac.1).availMask) =
      Pure.fullSlotMask32 (st0.groups[gPos0]'hvac.1).lastIdx)
    (hsc48 : (st0.groups[gPos0]'hvac.1).sc < 48)
    (hNextSelf : (st0.groups[gPos0]'hvac.1).nextMeta = (st0.groups[gPos0]'hvac.1).metaAddr)
    (hRecAll : NfRecAll vg pl envCtx physAvail slotsAvail st0 gPos0 idx hvac) :
    let g := st0.groups[gPos0]'hvac.1
    (RODataAtomLoaded malloc_size_classesAtom pl ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st0 ∗
     sepList MetaSlot st0.groups ∗
     sepList (GroupAt x86VmResources vg) st0.groups ∗
     sepList (MetaAreaAt x86VmResources vg st0.secret) st0.metaAreas ∗
     FreeMetaRingSep st0.freeMetaRing ∗
     X86.brkOwn st0.brkStart st0.brkCur ∗
     SlabPool x86VmResources vg physAvail slotsAvail ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab
        (fun rets => |==> (nfPostStepStrong vg pl physAvail slotsAvail st0 gPos0 hvac.1 rets ∗ F))
        (fun rets => |==> (nfPostStepStrong vg pl physAvail slotsAvail st0 gPos0 hvac.1 rets ∗ F))
        onExit 28
        [.int .w64 (BitVec.ofNat 64 g.sc),
         .int .w64 g.metaAddr,
         .int .w64 (pl.atomAddr malloc_contextAtomId),
         .int .w64 vNext] := by
  intro g
  obtain ⟨Fctx, hCtxO, hCtxC⟩ := allocCtx_focus_active_update (pl.atomAddr malloc_contextAtomId)
    st0 st0 hsc48 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ _ _ => rfl)
  rw [hCtxO]
  wp_erased_enter; repeat wp_erased_pure
  have hAddrAct : pl.atomAddr malloc_contextAtomId + (BitVec.ofNat 64 g.sc <<< 3#64) + 80#64 =
      pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc) := by
    have hShl : BitVec.ofNat 64 g.sc <<< 3#64 = BitVec.ofNat 64 (8 * g.sc) := by
      apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; omega
    rw [hShl]; bv_omega
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc)) .full
           (AsmCore.leBytes64 (activeRingHead st0 g.sc)) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc))
    (dq := .full) (bs := AsmCore.leBytes64 (activeRingHead st0 g.sc))
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]; exact hAddrAct)
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  wp_erased_term
  refine X86.Entails.trans (by rw [← hCtxC]; sep_perm)
    (nf_b29_wp hSym1 hSym2 hSym3 hSym4 hSym6 hvac hVa0 hall hsc48 hNextSelf hRecAll)

private theorem nf_b80_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {physAvail slotsAvail : Nat} {st0 : Pure.MallocngState} {gPos0 idx : Nat}
    {F : X86.SepProp}
    (hSym1 : envCtx.symAddr 1 = pl.atomAddr malloc_contextAtomId)
    (hSym2 : envCtx.symAddr 2 = pl.atomAddr malloc_size_classesAtomId)
    (hSym3 : envCtx.symAddr 3 = pl.atomAddr malloc_contextAtomId + 848#64)
    (hSym4 : envCtx.symAddr 4 = pl.atomAddr malloc_contextAtomId + 912#64)
    (hSym6 : envCtx.symAddr 6 = pl.atomAddr malloc_contextAtomId + 16#64)
    (hvac : Pure.VacatedSlotState st0 gPos0 idx) (hVa0 : X86VaBounds st0)
    (hall : (1#32 <<< idx) + ((st0.groups[gPos0]'hvac.1).freedMask ||| (st0.groups[gPos0]'hvac.1).availMask) =
      Pure.fullSlotMask32 (st0.groups[gPos0]'hvac.1).lastIdx)
    (hsc48 : (st0.groups[gPos0]'hvac.1).sc < 48)
    (hNextNz : (st0.groups[gPos0]'hvac.1).nextMeta ≠ 0#64)
    (hNextNeSelf : (st0.groups[gPos0]'hvac.1).nextMeta ≠ (st0.groups[gPos0]'hvac.1).metaAddr)
    (hRecAll : NfRecAll vg pl envCtx physAvail slotsAvail st0 gPos0 idx hvac) :
    let g := st0.groups[gPos0]'hvac.1
    (RODataAtomLoaded malloc_size_classesAtom pl ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st0 ∗
     sepList MetaSlot st0.groups ∗
     sepList (GroupAt x86VmResources vg) st0.groups ∗
     sepList (MetaAreaAt x86VmResources vg st0.secret) st0.metaAreas ∗
     FreeMetaRingSep st0.freeMetaRing ∗
     X86.brkOwn st0.brkStart st0.brkCur ∗
     SlabPool x86VmResources vg physAvail slotsAvail ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab
        (fun rets => |==> (nfPostStepStrong vg pl physAvail slotsAvail st0 gPos0 hvac.1 rets ∗ F))
        (fun rets => |==> (nfPostStepStrong vg pl physAvail slotsAvail st0 gPos0 hvac.1 rets ∗ F))
        onExit 80
        [.int .w64 (activeRingHead st0 g.sc),
         .int .w64 (BitVec.ofNat 64 g.sc),
         .int .w64 g.metaAddr,
         .int .w64 (pl.atomAddr malloc_contextAtomId),
         .int .w64 g.nextMeta] := by
  intro g
  have vrf0 := extract_vacatedRingFacts hvac
  have hSc48g : g.sc < 48 := hsc48
  obtain ⟨hsc, rIdx, hrIdx, hrEq⟩ := nf_find_in_ring hvac hsc48 hNextNz
  let ring := st0.activeRings[g.sc]'hsc
  have hrIdx' : rIdx < ring.length := hrIdx
  obtain ⟨rn1, rn2, rn3, rn4⟩ := vrf0.hring_inv g.sc hsc
  have hLen2 : 2 ≤ ring.length := by
    by_cases h2 : 2 ≤ ring.length
    · exact h2
    · exfalso
      have hlen1 : ring.length = 1 := by omega
      have hr0 : rIdx = 0 := by omega
      subst hr0
      have hLinks := rn4 0 hrIdx' gPos0 hvac.1 hrEq.symm
      have hNextEq : g.nextMeta = g.metaAddr := by
        have hMod0 : (0 + 1) % ring.length = 0 := by rw [hlen1]
        rw [hLinks.2, nf_ringNext_getElem (by simp; exact List.ne_nil_of_length_pos (by omega))]
        simp only [List.length_map, List.getElem_map]
        have hGet0 : ring[(0 + 1) % ring.length]'(Nat.mod_lt _ (by omega)) = ring[0]'hrIdx' := by
          congr 1
        rw [hGet0]
        have hrEq' : ring[0]'hrIdx' = g.groupId := hrEq
        rw [hrEq']; dsimp only [g]
        exact nf_find_group_eq_of_nodup vrf0.hgid_nd hvac.1
      exact hNextNeSelf hNextEq
  let rest := Pure.eraseAt ring rIdx
  let restAddrs := rest.map fun gid =>
    match st0.groups.find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64
  let stBase0 := Pure.unlinkAndEraseMmapGroupState st0 gPos0 (some rIdx) st0.usageByClass
  have hStBase0Grps : stBase0.groups =
      (Pure.eraseAt st0.groups gPos0).map (Pure.dequeueGroupMap g.groupId restAddrs rest) := by
    unfold stBase0 Pure.unlinkAndEraseMmapGroupState
    rw [List.getElem?_eq_getElem hvac.1]; dsimp only
    have hGetD : st0.activeRings.getD g.sc [] = ring := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsc, Option.getD_some]
    change (Pure.eraseAt st0.groups gPos0).map
      (Pure.dequeueGroupMap g.groupId
        ((Pure.eraseAt (st0.activeRings.getD g.sc []) rIdx).map fun gid =>
          match st0.groups.find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64)
        (Pure.eraseAt (st0.activeRings.getD g.sc []) rIdx)) = _
    rw [hGetD]
  have hStBase0Rings : stBase0.activeRings = st0.activeRings.set g.sc rest := by
    unfold stBase0 Pure.unlinkAndEraseMmapGroupState
    rw [List.getElem?_eq_getElem hvac.1]; dsimp only
    have hGetD : st0.activeRings.getD g.sc [] = ring := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsc, Option.getD_some]
    change st0.activeRings.set g.sc (Pure.eraseAt (st0.activeRings.getD g.sc []) rIdx) = _
    rw [hGetD]
  have hStBase0Fields : stBase0.secret = st0.secret ∧ stBase0.initDone = st0.initDone ∧
      stBase0.mmapCounter = st0.mmapCounter ∧ stBase0.freeMetaRing = st0.freeMetaRing ∧
      stBase0.availMeta = st0.availMeta ∧ stBase0.availMetaCount = st0.availMetaCount ∧
      stBase0.availMetaAreas = st0.availMetaAreas ∧ stBase0.metaAllocShift = st0.metaAllocShift ∧
      stBase0.metaAreaHead = st0.metaAreaHead ∧ stBase0.metaAreaTail = st0.metaAreaTail ∧
      stBase0.availMetaAreaBrk = st0.availMetaAreaBrk ∧ stBase0.usageByClass = st0.usageByClass ∧
      stBase0.unmapSeq = st0.unmapSeq ∧ stBase0.bounces = st0.bounces ∧ stBase0.seq = st0.seq ∧
      stBase0.ctxBrk = st0.ctxBrk ∧ stBase0.metaAreas = st0.metaAreas ∧
      stBase0.brkStart = st0.brkStart ∧ stBase0.brkCur = st0.brkCur := by
    unfold stBase0 Pure.unlinkAndEraseMmapGroupState; rw [List.getElem?_eq_getElem hvac.1]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hFindDeq : ∀ gid, gid ≠ g.groupId →
      (match stBase0.groups.find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64) =
      (match st0.groups.find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64) := by
    intro gid hNe
    rw [hStBase0Grps]
    have h1 := Pure.find_map_upd_metaAddr (Pure.eraseAt st0.groups gPos0)
      (Pure.dequeueGroupMap g.groupId restAddrs rest) (fun x => by
        unfold Pure.dequeueGroupMap; split; exact ⟨rfl, rfl⟩; split <;> exact ⟨rfl, rfl⟩) gid
    rw [← nf_find_eraseAt_of_ne st0.groups gPos0 hvac.1 gid hNe]
    exact h1
  have hHeadOther : ∀ k, k < Pure.NUM_SIZE_CLASSES → k ≠ g.sc →
      activeRingHead stBase0 k = activeRingHead st0 k := by
    intro k _ hkNe
    unfold activeRingHead; rw [hStBase0Rings]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hkNe)]
    cases hHd : (st0.activeRings[k]?.getD []).head? with
    | none => rfl
    | some gid =>
      have hNeG : gid ≠ g.groupId := by
        intro hEq; subst hEq
        have hkLen : k < st0.activeRings.length := by
          by_cases hlt : k < st0.activeRings.length
          · exact hlt
          · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hHd; simp at hHd
        have hMem : g.groupId ∈ st0.activeRings[k]'hkLen := by
          rw [List.getElem?_eq_getElem hkLen, Option.getD_some] at hHd
          exact List.mem_of_head? hHd
        obtain ⟨j, hj, hjId, hjSc⟩ := (vrf0.hring_inv k hkLen).2.1 g.groupId hMem
        have hjEq : j = gPos0 := nodup_getElem_inj vrf0.hgid_nd (by simp [hj]) (by simp [hvac.1]) (by
          simp only [List.getElem_map]; exact hjId)
        subst hjEq; exact hkNe hjSc.symm
      dsimp only
      exact hFindDeq gid hNeG
  have hMetaEr := sepList_eraseAt MetaSlot st0.groups gPos0 hvac.1
  have hGrpEr := sepList_eraseAt (GroupAt x86VmResources vg) st0.groups gPos0 hvac.1
  have hGrpDeq : sepList (GroupAt x86VmResources vg) stBase0.groups =
      sepList (GroupAt x86VmResources vg) (Pure.eraseAt st0.groups gPos0) := by
    rw [hStBase0Grps]; exact sepList_groupAt_dequeue_eq vg _ _ _ _
  obtain ⟨Funl, hUnlO, hUnlC⟩ := sepList_metaSlot_unlink_multi hvac hsc48 hsc hrIdx hrEq hLen2
  obtain ⟨Fg, hFgO, hFgC⟩ := metaSlot_focus_links g
  obtain ⟨Fctx, hCtxO, hCtxC⟩ := allocCtx_focus_active_update (pl.atomAddr malloc_contextAtomId)
    st0 stBase0 hsc48
    hStBase0Fields.1 hStBase0Fields.2.1 hStBase0Fields.2.2.1 hStBase0Fields.2.2.2.1
    hStBase0Fields.2.2.2.2.1 hStBase0Fields.2.2.2.2.2.1 hStBase0Fields.2.2.2.2.2.2.1
    hStBase0Fields.2.2.2.2.2.2.2.1 hStBase0Fields.2.2.2.2.2.2.2.2.1
    hStBase0Fields.2.2.2.2.2.2.2.2.2.1 hStBase0Fields.2.2.2.2.2.2.2.2.2.2.1
    hStBase0Fields.2.2.2.2.2.2.2.2.2.2.2.1 hStBase0Fields.2.2.2.2.2.2.2.2.2.2.2.2.1
    hStBase0Fields.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hStBase0Fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hStBase0Fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hHeadOther
  have hEraseGet : ∀ {α : Type} (xs : List α) (i j : Nat) (hi : i < xs.length)
      (hj : j < (Pure.eraseAt xs i).length),
      (Pure.eraseAt xs i)[j]'hj = xs[if j < i then j else j + 1]'(by
        have := Pure.eraseAt_length hi; split <;> omega) := by
    intro α xs i j hi hj
    have hTakeLen : (xs.take i).length = i := by simp [Nat.le_of_lt hi]
    by_cases hlt : j < i
    · simp only [Pure.eraseAt, hlt, ↓reduceIte]
      rw [List.getElem_append_left (by omega : j < (xs.take i).length), List.getElem_take]
    · simp only [Pure.eraseAt, hlt, ↓reduceIte]
      rw [List.getElem_append_right (by omega : (xs.take i).length ≤ j), List.getElem_drop]
      congr 1; omega
  have hToB81 :
      (MetaSlot g ∗
       AllocCtx (pl.atomAddr malloc_contextAtomId) stBase0 ∗
       sepList MetaSlot stBase0.groups ∗
       sepList (GroupAt x86VmResources vg) stBase0.groups ∗
       RODataAtomLoaded malloc_size_classesAtom pl ∗
       GroupAt x86VmResources vg g ∗
       sepList (MetaAreaAt x86VmResources vg st0.secret) st0.metaAreas ∗
       FreeMetaRingSep st0.freeMetaRing ∗
       X86.brkOwn st0.brkStart st0.brkCur ∗
       SlabPool x86VmResources vg physAvail slotsAvail ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab
        (fun rets => |==> (nfPostStepStrong vg pl physAvail slotsAvail st0 gPos0 hvac.1 rets ∗ F))
        (fun rets => |==> (nfPostStepStrong vg pl physAvail slotsAvail st0 gPos0 hvac.1 rets ∗ F))
        onExit 81
        [.int .w64 (activeRingHead st0 g.sc),
         .int .w64 (BitVec.ofNat 64 g.sc),
         .int .w64 g.metaAddr,
         .int .w64 (pl.atomAddr malloc_contextAtomId),
         .int .w64 g.nextMeta] := by
    have hHeadInfo : activeRingHead st0 g.sc = g.metaAddr →
        ∀ (hAddr : BitVec 64), activeRingHead stBase0 g.sc = hAddr → hAddr ≠ 0#64 →
        ∃ (hPos : Nat) (hhPos : hPos < stBase0.groups.length),
          let hg := stBase0.groups[hPos]'hhPos
          hg.metaAddr = hAddr ∧ hg.availMask = 0#32 ∧ hg.activeIdx < 32 ∧
          ((hg.freedMask &&& (0#32 - (2#32 <<< BitVec.zeroExtend 32 (BitVec.ofNat 8 hg.activeIdx)))) =
            (hg.freedMask &&& ~~~Pure.fullSlotMask32 hg.activeIdx)) ∧
          ((hg.freedMask &&& ((2#32 <<< BitVec.zeroExtend 32 (BitVec.ofNat 8 hg.activeIdx)) - 1#32)) =
            (hg.freedMask &&& Pure.fullSlotMask32 hg.activeIdx)) := by
      intro hOldHd hAddr hNewHd _
      have hLen2' : 2 ≤ ring.length := hLen2
      have hRestPos : 0 < rest.length := by
        have hL : rest.length = ring.length - 1 := Pure.eraseAt_length hrIdx'; omega
      have hrIdx0 : rIdx = 0 := by
        have h0Lt : 0 < ring.length := by omega
        obtain ⟨hdPos, hhdPos, hhdId, _⟩ := rn2 (ring[0]'h0Lt) (List.getElem_mem h0Lt)
        have hHd0 : activeRingHead st0 g.sc = (st0.groups[hdPos]'hhdPos).metaAddr := by
          unfold activeRingHead
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsc, Option.getD_some]
          change (match ring.head? with | none => 0#64 | some gid => _) = _
          cases hR : ring with
          | nil => simp [hR] at hLen2'
          | cons a l =>
            have ha : (st0.groups[hdPos]'hhdPos).groupId = a := by simpa [hR] using hhdId
            simp only [List.head?_cons, ← ha]
            exact nf_find_group_eq_of_nodup vrf0.hgid_nd hhdPos
        have hhdEq : hdPos = gPos0 := nodup_getElem_inj vrf0.hmeta_nd (by simp [hhdPos]) (by simp [hvac.1]) (by
          simp only [List.getElem_map]; rw [← hHd0, hOldHd])
        subst hhdEq
        have : ring[0]'h0Lt = ring[rIdx]'hrIdx' := by rw [← hhdId]; exact hrEq.symm
        exact (nodup_getElem_inj rn1 h0Lt hrIdx' this).symm
      have hRest0Eq : rest[0]'hRestPos = ring[1]'(by omega) := by
        have hGet := hEraseGet ring rIdx 0 hrIdx' hRestPos
        change rest[0]'hRestPos = _ at hGet
        rw [hGet]; congr 1; simp [hrIdx0]
      have hRest0MemDrop : rest[0]'hRestPos ∈ ring.drop 1 := by
        rw [hRest0Eq, List.mem_iff_getElem]
        exact ⟨0, by simp; omega, by simp⟩
      obtain ⟨k, hk, hkId, _⟩ := rn2 (rest[0]'hRestPos) (List.mem_of_mem_drop hRest0MemDrop)
      have hkNeG : k ≠ gPos0 := by
        intro hEq; subst hEq
        have h0Lt : 0 < ring.length := by omega
        have h1Lt : 1 < ring.length := by omega
        have hrEq0 : ring[0]'h0Lt = g.groupId := by
          have : ring[rIdx]'hrIdx' = g.groupId := hrEq
          simpa [hrIdx0] using this
        have hEqR : ring[1]'h1Lt = ring[0]'h0Lt := by rw [← hRest0Eq, ← hkId, hrEq0]
        have := nodup_getElem_inj rn1 h1Lt h0Lt hEqR
        omega
      let k' := if k < gPos0 then k else k - 1
      have hErLen : (Pure.eraseAt st0.groups gPos0).length = st0.groups.length - 1 :=
        Pure.eraseAt_length hvac.1
      have hk' : k < st0.groups.length := hk
      have hg' : gPos0 < st0.groups.length := hvac.1
      have hk'LtEr : k' < (Pure.eraseAt st0.groups gPos0).length := by
        rw [hErLen]; dsimp only [k']; split <;> omega
      have hk'Lt : k' < stBase0.groups.length := by rw [hStBase0Grps, List.length_map]; exact hk'LtEr
      have hOrigK : (Pure.eraseAt st0.groups gPos0)[k']'hk'LtEr = st0.groups[k]'hk := by
        rw [hEraseGet st0.groups gPos0 k' hvac.1 hk'LtEr]
        by_cases hlt : k < gPos0
        · simp only [k', hlt, ↓reduceIte]
        · have hNotLt : ¬(k - 1 < gPos0) := by omega
          simp only [k', hlt, ↓reduceIte, hNotLt]
          congr 1; omega
      have hDeqSame : ∀ (x : Pure.GroupDesc),
          let y := Pure.dequeueGroupMap g.groupId restAddrs rest x
          y.metaAddr = x.metaAddr ∧ y.availMask = x.availMask ∧ y.activeIdx = x.activeIdx ∧
          y.freedMask = x.freedMask ∧ y.groupId = x.groupId := by
        intro x; unfold Pure.dequeueGroupMap; split
        · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      have hHgGet : stBase0.groups[k']'hk'Lt =
          Pure.dequeueGroupMap g.groupId restAddrs rest (st0.groups[k]'hk) := by
        simp only [hStBase0Grps, List.getElem_map]; congr 1
      have hHdAddrK : activeRingHead stBase0 g.sc = (st0.groups[k]'hk).metaAddr := by
        unfold activeRingHead; rw [hStBase0Rings]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_set]; exact hsc),
            Option.getD_some, List.getElem_set_self]
        cases hRe : rest with
        | nil => simp [hRe] at hRestPos
        | cons a l =>
          have ha : a = (st0.groups[k]'hk).groupId := by simpa [hRe] using hkId.symm
          simp only [List.head?_cons, ha]
          have hkNeGid : (st0.groups[k]'hk).groupId ≠ g.groupId := fun h => hkNeG (
            nodup_getElem_inj vrf0.hgid_nd (by simp [hk]) (by simp [hvac.1]) (by
              simp only [List.getElem_map]; exact h))
          exact (hFindDeq _ hkNeGid).trans (nf_find_group_eq_of_nodup vrf0.hgid_nd hk)
      have hAv0 : (st0.groups[k]'hk).availMask = 0#32 := (rn3 _ hRest0MemDrop k hk hkId).1
      have hActLt : (st0.groups[k]'hk).activeIdx < 32 := by
        rcases hvac with ⟨hgPos, _, _, req0, off0, _, hinv_w⟩
        have hWGrps : (Pure.withDummyUserAlloc st0 gPos0 idx req0 off0).groups =
            st0.groups.set gPos0
              { g with slots := g.slots.set idx (.userAlloc st0.nextAllocId req0 off0) } := by
          unfold Pure.withDummyUserAlloc; rw [List.getElem?_eq_getElem hgPos]
        have hgw := hinv_w.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          (st0.groups[k]'hk) (by
            rw [hWGrps, List.mem_iff_getElem]
            exact ⟨k, by simp [hk], by simp [List.getElem_set_ne (Ne.symm hkNeG)]⟩)
        have h1 := hgw.2.2.2.2.2.1; have h2 := hgw.2.2.2.2.2.2.1; omega
      have hBit1 : ∀ a : Fin 32,
          (0#32 - (2#32 <<< BitVec.zeroExtend 32 (BitVec.ofNat 8 a.1))) = ~~~Pure.fullSlotMask32 a.1 := by
        decide
      have hBit2 : ∀ a : Fin 32,
          ((2#32 <<< BitVec.zeroExtend 32 (BitVec.ofNat 8 a.1)) - 1#32) = Pure.fullSlotMask32 a.1 := by
        decide
      refine ⟨k', hk'Lt, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hHgGet, (hDeqSame _).1, ← hHdAddrK, hNewHd]
      · rw [hHgGet, (hDeqSame _).2.1, hAv0]
      · rw [hHgGet, (hDeqSame _).2.2.1]; exact hActLt
      · rw [hHgGet, (hDeqSame _).2.2.1, (hDeqSame _).2.2.2.1, hBit1 ⟨_, hActLt⟩]
      · rw [hHgGet, (hDeqSame _).2.2.1, (hDeqSame _).2.2.2.1, hBit2 ⟨_, hActLt⟩]
    have hScU : g.sc < st0.usageByClass.length := by have := vrf0.husage_len; omega
    let usage' := st0.usageByClass.set g.sc
      ((st0.usageByClass[g.sc]'hScU) - BitVec.ofNat 64 (g.lastIdx + 1))
    let stBase := Pure.unlinkAndEraseMmapGroupState st0 gPos0 (some rIdx) usage'
    have hUlen0 : stBase0.usageByClass.length = 48 := by
      rw [hStBase0Fields.2.2.2.2.2.2.2.2.2.2.2.1]; exact vrf0.husage_len
    let u0' := stBase0.usageByClass.set g.sc
      ((stBase0.usageByClass[g.sc]'(by omega)) - BitVec.ofNat 64 (g.lastIdx + 1))
    have hStBaseEq : { stBase0 with usageByClass := u0' } = stBase := by
      simp [stBase, stBase0, Pure.unlinkAndEraseMmapGroupState, u0', usage',
        List.getElem?_eq_getElem hvac.1]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (MetaSlot g ∗ AllocCtx (pl.atomAddr malloc_contextAtomId) stBase0 ∗
           sepList MetaSlot stBase0.groups ∗ sepList (GroupAt x86VmResources vg) stBase0.groups ∗
           (RODataAtomLoaded malloc_size_classesAtom pl ∗ GroupAt x86VmResources vg g ∗
            sepList (MetaAreaAt x86VmResources vg st0.secret) st0.metaAreas ∗
            FreeMetaRingSep st0.freeMetaRing ∗ X86.brkOwn st0.brkStart st0.brkCur ∗
            SlabPool x86VmResources vg physAvail slotsAvail ∗ F))) ?_
    refine nf_b81_clear_wp hsc48 hHeadInfo
      (fun _ v3' => by
        refine nf_b82_usage_wp (gM := { g with prevMeta := 0#64, nextMeta := 0#64 })
          hUlen0 (by dsimp only; omega) vrf0.hlast32 ?_
        dsimp only; simp only [hSc48g, ↓reduceDIte]
        change (MetaSlot { g with prevMeta := 0#64, nextMeta := 0#64 } ∗
          AllocCtx (pl.atomAddr malloc_contextAtomId) { stBase0 with usageByClass := u0' } ∗ _) ⊢ _
        rw [hStBaseEq]
        have hBF : stBase.groups = stBase0.groups ∧ stBase.metaAreas = st0.metaAreas ∧
            stBase.secret = st0.secret ∧ stBase.freeMetaRing = st0.freeMetaRing ∧
            stBase.brkStart = st0.brkStart ∧ stBase.brkCur = st0.brkCur := by
          rw [← hStBaseEq]; dsimp only
          exact ⟨rfl, hStBase0Fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hStBase0Fields.1,
            hStBase0Fields.2.2.2.1, hStBase0Fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hStBase0Fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
        refine X86.Entails.trans ?_
          (nf_b83_after_unlink_wp hSym1 hSym2 hSym3 hSym4 hSym6 hvac hVa0 hall
            (gM := { g with prevMeta := 0#64, nextMeta := 0#64 }) rfl rfl rfl rfl rfl rfl
            (optRIdx := some rIdx) ⟨hsc48, hsc, hrIdx, hrEq⟩
            (usage' := usage')
            (Or.inl ⟨hsc48, hScU, by dsimp only [usage']; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hScU]; rfl⟩)
            (stSp := stBase) (Or.inl rfl) hRecAll)
        rw [hBF.1, hBF.2.1, hBF.2.2.1, hBF.2.2.2.1, hBF.2.2.2.2.1, hBF.2.2.2.2.2]
        sep_perm)
      (fun hOldHd hPos hhPos v3' hHd hNe => by
        let hg := stBase0.groups[hPos]'hhPos
        let mask := Pure.fullSlotMask32 hg.activeIdx
        let hg' : Pure.GroupDesc := { hg with availMask := hg.freedMask &&& mask, freedMask := hg.freedMask &&& ~~~mask }
        let stAct0 : Pure.MallocngState := { stBase0 with groups := stBase0.groups.set hPos hg' }
        refine nf_b82_usage_wp (gM := { g with prevMeta := 0#64, nextMeta := 0#64 })
          (by simpa [stAct0] using hUlen0) (by dsimp only; omega) vrf0.hlast32 ?_
        dsimp only; simp only [hSc48g, ↓reduceDIte]
        have hGroupsBase : stBase.groups = stBase0.groups := by rw [← hStBaseEq]
        have hhPosB : hPos < stBase.groups.length := by rw [hGroupsBase]; exact hhPos
        have hHgBEq : stBase.groups[hPos]'hhPosB = hg := by simp [hg, hGroupsBase]
        let stAct : Pure.MallocngState :=
          { stBase with groups := stBase.groups.set hPos hg' }
        have hStActEq : { stAct0 with usageByClass := u0' } = stAct := by
          unfold stAct stAct0; rw [← hStBaseEq]
        have hStBaseRing : stBase.activeRings[g.sc]? = some rest := by
          rw [← hStBaseEq]; dsimp only
          rw [hStBase0Rings, List.getElem?_eq_getElem (by rw [List.length_set]; exact hsc), List.getElem_set_self]
        have hMetaNdB : (stBase0.groups.map Pure.GroupDesc.metaAddr).Nodup := by
          have hMapEq : stBase0.groups.map Pure.GroupDesc.metaAddr =
              (Pure.eraseAt st0.groups gPos0).map Pure.GroupDesc.metaAddr := by
            rw [hStBase0Grps, List.map_map]
            refine List.map_congr_left fun x _ => ?_
            dsimp only [Function.comp]; unfold Pure.dequeueGroupMap; split
            · rfl
            · split <;> rfl
          rw [hMapEq]
          exact vrf0.hmeta_nd.sublist ((Pure.eraseAt_sublist _ _).map _)
        have hRestCons : ∃ rest', rest = hg.groupId :: rest' := by
          cases hRe : rest with
          | nil =>
            exfalso; apply hNe; rw [← hHd]
            unfold activeRingHead; rw [hStBase0Rings, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by rw [List.length_set]; exact hsc), Option.getD_some,
              List.getElem_set_self, hRe]; rfl
          | cons a l =>
            refine ⟨l, ?_⟩
            have hHeadA : activeRingHead stBase0 g.sc =
                (match stBase0.groups.find? (fun x => x.groupId == a) with | some x => x.metaAddr | none => 0#64) := by
              unfold activeRingHead; rw [hStBase0Rings, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by rw [List.length_set]; exact hsc), Option.getD_some,
                List.getElem_set_self, hRe]; rfl
            have haMemRest : a ∈ rest := by rw [hRe]; exact List.mem_cons_self
            have haMemRing : a ∈ ring := (Pure.eraseAt_sublist _ _).subset haMemRest
            obtain ⟨k, hk, hkId, _⟩ := rn2 a haMemRing
            have hkNeG : k ≠ gPos0 := by
              intro hEq; subst hEq
              have haEqG : a = g.groupId := hkId.symm
              rw [haEqG] at haMemRest
              have hRestNd : rest.Nodup := rn1.sublist (Pure.eraseAt_sublist _ _)
              have hGNotInRest : g.groupId ∉ rest := by
                intro hIn
                rcases List.mem_iff_getElem.mp hIn with ⟨j, hj, hGj⟩
                have hGet := hEraseGet ring rIdx j hrIdx' hj
                change rest[j]'hj = _ at hGet
                rw [hGet] at hGj
                have hErR : rest.length = ring.length - 1 := Pure.eraseAt_length hrIdx'
                have hjR : j < rest.length := hj
                have hrR : rIdx < ring.length := hrIdx'
                have hIdxLt : (if j < rIdx then j else j + 1) < ring.length := by split <;> omega
                have hPosEq := nodup_getElem_inj rn1 hIdxLt hrIdx' (hGj.trans hrEq.symm)
                split at hPosEq <;> omega
              exact hGNotInRest haMemRest
            let k' := if k < gPos0 then k else k - 1
            have hErLen : (Pure.eraseAt st0.groups gPos0).length = st0.groups.length - 1 :=
              Pure.eraseAt_length hvac.1
            have hk' : k < st0.groups.length := hk
            have hg' : gPos0 < st0.groups.length := hvac.1
            have hk'LtEr : k' < (Pure.eraseAt st0.groups gPos0).length := by
              rw [hErLen]; dsimp only [k']; split <;> omega
            have hk'Lt : k' < stBase0.groups.length := by rw [hStBase0Grps, List.length_map]; exact hk'LtEr
            have hOrigK : (Pure.eraseAt st0.groups gPos0)[k']'hk'LtEr = st0.groups[k]'hk := by
              rw [hEraseGet st0.groups gPos0 k' hvac.1 hk'LtEr]
              by_cases hlt : k < gPos0
              · simp only [k', hlt, ↓reduceIte]
              · have hNotLt : ¬(k - 1 < gPos0) := by omega
                simp only [k', hlt, ↓reduceIte, hNotLt]
                congr 1; omega
            have hDeqIdMeta : ∀ x, (Pure.dequeueGroupMap g.groupId restAddrs rest x).groupId = x.groupId ∧
                (Pure.dequeueGroupMap g.groupId restAddrs rest x).metaAddr = x.metaAddr := by
              intro x; unfold Pure.dequeueGroupMap; split; exact ⟨rfl, rfl⟩; split <;> exact ⟨rfl, rfl⟩
            have hk'Meta : (stBase0.groups[k']'hk'Lt).metaAddr = (st0.groups[k]'hk).metaAddr := by
              simp only [hStBase0Grps, List.getElem_map, (hDeqIdMeta _).2, hOrigK]
            have hk'Id : (stBase0.groups[k']'hk'Lt).groupId = a := by
              simp only [hStBase0Grps, List.getElem_map, (hDeqIdMeta _).1, hOrigK, hkId]
            have haNeG : a ≠ g.groupId := fun h => hkNeG (nodup_getElem_inj vrf0.hgid_nd (by simp [hk])
              (by simp [hvac.1]) (by simp only [List.getElem_map]; exact hkId.trans h))
            have hFindA : (match stBase0.groups.find? (fun x => x.groupId == a) with
                | some x => x.metaAddr | none => 0#64) = (stBase0.groups[k']'hk'Lt).metaAddr := by
              rw [hFindDeq a haNeG, ← hkId, nf_find_group_eq_of_nodup vrf0.hgid_nd hk, ← hk'Meta]
            have hk'Eq : k' = hPos := nodup_getElem_inj hMetaNdB (by simp [hk'Lt]) (by simp [hhPos]) (by
              simp only [List.getElem_map]; rw [← hFindA, ← hHeadA, hHd])
            subst hk'Eq; congr 1; exact hk'Id.symm
        rcases hRestCons with ⟨rest', hRestEq⟩
        have hAv0 : hg.availMask = 0#32 := by
          obtain ⟨hP', hhP', hM', hA', _⟩ := hHeadInfo hOldHd hg.metaAddr hHd hNe
          have hEqP : hP' = hPos := nodup_getElem_inj hMetaNdB (by simp [hhP']) (by simp [hhPos]) (by
            simp only [List.getElem_map]; exact hM')
          subst hEqP; exact hA'
        change (MetaSlot { g with prevMeta := 0#64, nextMeta := 0#64 } ∗
          AllocCtx (pl.atomAddr malloc_contextAtomId) { stAct0 with usageByClass := u0' } ∗ _) ⊢ _
        rw [hStActEq]
        have hAF : stAct.groups = stAct0.groups ∧ stAct.metaAreas = st0.metaAreas ∧
            stAct.secret = st0.secret ∧ stAct.freeMetaRing = st0.freeMetaRing ∧
            stAct.brkStart = st0.brkStart ∧ stAct.brkCur = st0.brkCur := by
          rw [← hStActEq]; dsimp only [stAct0]
          exact ⟨rfl, hStBase0Fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hStBase0Fields.1,
            hStBase0Fields.2.2.2.1, hStBase0Fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hStBase0Fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
        refine X86.Entails.trans ?_
          (nf_b83_after_unlink_wp hSym1 hSym2 hSym3 hSym4 hSym6 hvac hVa0 hall
            (gM := { g with prevMeta := 0#64, nextMeta := 0#64 }) rfl rfl rfl rfl rfl rfl
            (optRIdx := some rIdx) ⟨hsc48, hsc, hrIdx, hrEq⟩
            (usage' := usage')
            (Or.inl ⟨hsc48, hScU, by dsimp only [usage']; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hScU]; rfl⟩)
            (stSp := stAct)
            (Or.inr ⟨hPos, hhPosB, rest', hsc48, by rw [hStBaseRing, hRestEq, hHgBEq],
              by rw [hHgBEq]; exact hAv0, by
                dsimp only [stAct, hg', mask]; rw [hHgBEq]⟩) hRecAll)
        rw [hAF.1, hAF.2.1, hAF.2.2.1, hAF.2.2.2.1, hAF.2.2.2.2.1, hAF.2.2.2.2.2]
        sep_perm)
  -- Step `B80` (multi-memop L2 block -> `wp_erased_enter_l2`)
  rw [hCtxO, hMetaEr, hFgO, hUnlO, hGrpEr, ← hGrpDeq]
  wp_erased_enter_l2
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo g.metaAddr .full (AsmCore.leBytes64 g.prevMeta) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := g.metaAddr) (dq := .full) (bs := AsmCore.leBytes64 g.prevMeta)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.prevMeta + 8#64) .full (AsmCore.leBytes64 g.metaAddr) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
    (a := g.prevMeta + 8#64)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  change (X86.ptsTo (g.prevMeta + 8#64) .full (AsmCore.leBytes64 g.nextMeta) ∗ _) ⊢ _
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo g.metaAddr .full (AsmCore.leBytes64 g.prevMeta) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := g.metaAddr) (dq := .full) (bs := AsmCore.leBytes64 g.prevMeta)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo g.nextMeta .full (AsmCore.leBytes64 g.metaAddr) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
    (a := g.nextMeta)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  change (X86.ptsTo g.nextMeta .full (AsmCore.leBytes64 g.prevMeta) ∗ _) ⊢ _
  repeat wp_erased_pure
  have hAddrAct : pl.atomAddr malloc_contextAtomId + (BitVec.ofNat 64 g.sc <<< 3#64) + 80#64 =
      pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc) := by
    have hShl : BitVec.ofNat 64 g.sc <<< 3#64 = BitVec.ofNat 64 (8 * g.sc) := by
      apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; omega
    rw [hShl]; bv_omega
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc)) .full
           (AsmCore.leBytes64 (activeRingHead st0 g.sc)) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc))
    (dq := .full) (bs := AsmCore.leBytes64 (activeRingHead st0 g.sc))
    (by simp only [envGet, List.getD, List.getElem?_cons_zero,
          Option.getD_some, Val.as64]; exact hAddrAct)
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  repeat wp_erased_pure
  simp only [wpOps]
  have hB80Term : (nontrivial_freeCert.l2Fn.blocks[80]'(by decide)).term =
      Term.condBr 0 36 [23, 7, 22, 21, 20, 19] 81 [23, 22, 21, 20, 19] := by decide
  change _ ⊢ wpTerm x86V4Arch .erased envCtx 80 _ _ _ (nontrivial_freeCert.l2Fn.blocks[80]'(by decide)).term _
  rw [hB80Term, wpTerm_condBr_erased_eq]
  simp only [envGetList, envGet, List.getD, List.getElem?_cons_zero, 
    Option.getD_some, Val.asBool]
  have hUnlRepack :
      (X86.ptsTo (g.prevMeta + 8#64) .full (AsmCore.leBytes64 g.nextMeta) ∗
       X86.ptsTo g.nextMeta .full (AsmCore.leBytes64 g.prevMeta) ∗ Funl) =
      sepList MetaSlot stBase0.groups := by
    rw [hStBase0Grps]; exact hUnlC
  have hGeq : (X86.ptsTo g.metaAddr .full (AsmCore.leBytes64 g.prevMeta) ∗
      X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 g.nextMeta) ∗ Fg) = MetaSlot g :=
    hFgC g.prevMeta g.nextMeta
  by_cases hHdEq : g.metaAddr = activeRingHead st0 g.sc
  · have hBeq : (g.metaAddr == activeRingHead st0 g.sc) = true := beq_iff_eq.mpr hHdEq
    simp only [hBeq, ↓reduceIte]
    wp_erased_enter; repeat wp_erased_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 g.nextMeta) ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
      (a := g.metaAddr + 8#64) (dq := .full) (bs := AsmCore.leBytes64 g.nextMeta)
      (by simp [envGet, List.getD, Option.getD_some, Val.as64])
      (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
    repeat wp_erased_pure
    have hAddrAct36 : pl.atomAddr malloc_contextAtomId + ((BitVec.ofNat 64 g.sc + 10#64) <<< 3#64) =
        pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc) := by
      have hShl : (BitVec.ofNat 64 g.sc + 10#64) <<< 3#64 = 80#64 + BitVec.ofNat 64 (8 * g.sc) := by
        apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; omega
      rw [hShl]; bv_omega
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc)) .full
             (AsmCore.leBytes64 (activeRingHead st0 g.sc)) ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
      (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc))
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, 
            Option.getD_some, Val.as64]; exact hAddrAct36)
      (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
    change (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc)) .full
      (AsmCore.leBytes64 g.nextMeta) ∗ _) ⊢ _
    wp_erased_term
    have hNewHdEq : activeRingHead stBase0 g.sc = g.nextMeta := by
      have hLen2' : 2 ≤ ring.length := hLen2
      have h0Lt : 0 < ring.length := by omega
      have hrIdx0 : rIdx = 0 := by
        obtain ⟨hdPos, hhdPos, hhdId, _⟩ := rn2 (ring[0]'h0Lt) (List.getElem_mem h0Lt)
        have hHd0 : activeRingHead st0 g.sc = (st0.groups[hdPos]'hhdPos).metaAddr := by
          unfold activeRingHead
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsc, Option.getD_some]
          change (match ring.head? with | none => 0#64 | some gid => _) = _
          cases hR : ring with
          | nil => simp [hR] at hLen2'
          | cons a l =>
            have ha : (st0.groups[hdPos]'hhdPos).groupId = a := by simpa [hR] using hhdId
            simp only [List.head?_cons, ← ha]
            exact nf_find_group_eq_of_nodup vrf0.hgid_nd hhdPos
        have hhdEq : hdPos = gPos0 := nodup_getElem_inj vrf0.hmeta_nd (by simp [hhdPos]) (by simp [hvac.1]) (by
          simp only [List.getElem_map]; rw [← hHd0, ← hHdEq])
        subst hhdEq
        have : ring[0]'h0Lt = ring[rIdx]'hrIdx' := by rw [← hhdId]; exact hrEq.symm
        exact (nodup_getElem_inj rn1 h0Lt hrIdx' this).symm
      have hLinks := rn4 0 h0Lt gPos0 hvac.1 (by subst hrIdx0; exact hrEq.symm)
      unfold activeRingHead; rw [hStBase0Rings, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_set]; exact hsc), Option.getD_some, List.getElem_set_self]
      change (match rest.head? with | none => 0#64 | some gid => _) = _
      cases hR : ring with
      | nil => simp [hR] at hLen2'
      | cons a l =>
        cases l with
        | nil => simp [hR] at hLen2'
        | cons b l2 =>
          have hRestEq : rest = b :: l2 := by simp [rest, hrIdx0, hR, Pure.eraseAt]
          rw [hRestEq]; simp only [List.head?_cons]
          have hbNeG : b ≠ g.groupId := by
            have hA : a = g.groupId := by have hrEq' : ring[rIdx]'hrIdx' = g.groupId := hrEq; simpa [hR, hrIdx0] using hrEq'
            have hnd : (a :: b :: l2).Nodup := hR ▸ rn1
            rcases List.nodup_cons.mp hnd with ⟨hnot, _⟩
            intro hEq; rw [hA, ← hEq] at hnot; exact hnot List.mem_cons_self
          have hFindEq : (match List.find? (fun g => g.groupId == b) stBase0.groups with
              | some g => g.metaAddr | none => 0#64) =
              (match List.find? (fun x => x.groupId == b) st0.groups with
              | some x => x.metaAddr | none => 0#64) := hFindDeq b hbNeG
          refine hFindEq.trans ?_
          have hRingEq : st0.activeRings[g.sc]'hsc = a :: b :: l2 := hR
          rw [hLinks.2, nf_ringNext_getElem (by simp [hRingEq])]
          simp only [List.length_map, hRingEq, List.length_cons, List.getElem_map]
          have hMod1 : (0 + 1) % (l2.length + 1 + 1) = 1 := Nat.mod_eq_of_lt (by omega)
          have hIdx1 : (a :: b :: l2)[(0 + 1) % (l2.length + 1 + 1)]'(by simp [hMod1]) = b := by
            simp [hMod1]
          rw [hIdx1]; rfl
    refine X86.Entails.trans ?_ hToB81
    rw [← hCtxC, ← hGeq, ← hUnlRepack, hNewHdEq]; sep_perm
  · have hBeq : (g.metaAddr == activeRingHead st0 g.sc) = false := beq_false_of_ne hHdEq
    simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
    have hSameHd : activeRingHead stBase0 g.sc = activeRingHead st0 g.sc := by
      have hrIdxNe0 : rIdx ≠ 0 := by
        intro h0; subst h0; apply hHdEq
        unfold activeRingHead
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsc, Option.getD_some]
        change _ = match ring.head? with | none => 0#64 | some gid => _
        cases hR : ring with
        | nil => simp [hR] at hLen2
        | cons a l =>
          have ha : a = g.groupId := by have hrEq' : ring[0]'hrIdx' = g.groupId := hrEq; simpa [hR] using hrEq'
          simp only [List.head?_cons, ha]
          exact (nf_find_group_eq_of_nodup vrf0.hgid_nd hvac.1).symm
      unfold activeRingHead; rw [hStBase0Rings, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_set]; exact hsc), Option.getD_some, List.getElem_set_self,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsc, Option.getD_some]
      change (match rest.head? with | none => 0#64 | some gid => _) =
        (match ring.head? with | none => 0#64 | some gid => _)
      cases hR : ring with
      | nil => simp [hR] at hLen2
      | cons a l =>
        have hRestHd : rest.head? = some a := by
          have hLen2' : 2 ≤ ring.length := hLen2
          have hErR : rest.length = ring.length - 1 := Pure.eraseAt_length hrIdx'
          have hPos : 0 < rest.length := by omega
          have hGet := hEraseGet ring rIdx 0 hrIdx' hPos
          simp only [show 0 < rIdx by omega, ↓reduceIte] at hGet
          change rest[0]'hPos = _ at hGet
          cases hRe : rest with
          | nil => simp [hRe] at hPos
          | cons b lb =>
            simp only [List.head?_cons, Option.some.injEq]
            have : b = (a :: l)[0]'(by simp) := by simpa [hRe, hR] using hGet
            exact this
        have haNeG : a ≠ g.groupId := by
          intro hEq
          have hLen2' : 2 ≤ ring.length := hLen2
          have h0Lt : 0 < ring.length := by omega
          have : ring[0]'h0Lt = ring[rIdx]'hrIdx' := by
            have hrEq' : ring[rIdx]'hrIdx' = g.groupId := hrEq
            rw [hrEq', ← hEq]; simp [hR]
          exact hrIdxNe0 (nodup_getElem_inj rn1 h0Lt hrIdx' this).symm
        rw [hRestHd]; simp only [List.head?_cons]
        exact hFindDeq a haNeG
    refine X86.Entails.trans ?_ hToB81
    rw [← hCtxC, ← hGeq, ← hUnlRepack, hSameHd]; sep_perm

private theorem nf_b18_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {physAvail slotsAvail : Nat} {st0 : Pure.MallocngState} {gPos0 idx : Nat}
    {F : X86.SepProp}
    (hSym1 : envCtx.symAddr 1 = pl.atomAddr malloc_contextAtomId)
    (hSym2 : envCtx.symAddr 2 = pl.atomAddr malloc_size_classesAtomId)
    (hSym3 : envCtx.symAddr 3 = pl.atomAddr malloc_contextAtomId + 848#64)
    (hSym4 : envCtx.symAddr 4 = pl.atomAddr malloc_contextAtomId + 912#64)
    (hSym6 : envCtx.symAddr 6 = pl.atomAddr malloc_contextAtomId + 16#64)
    (hvac : Pure.VacatedSlotState st0 gPos0 idx) (hVa0 : X86VaBounds st0)
    (hall : (1#32 <<< idx) + ((st0.groups[gPos0]'hvac.1).freedMask ||| (st0.groups[gPos0]'hvac.1).availMask) =
      Pure.fullSlotMask32 (st0.groups[gPos0]'hvac.1).lastIdx)
    (hsc48 : (st0.groups[gPos0]'hvac.1).sc < 48)
    (hRecAll : NfRecAll vg pl envCtx physAvail slotsAvail st0 gPos0 idx hvac) :
    let g := st0.groups[gPos0]'hvac.1
    (RODataAtomLoaded malloc_size_classesAtom pl ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st0 ∗
     sepList MetaSlot st0.groups ∗
     sepList (GroupAt x86VmResources vg) st0.groups ∗
     sepList (MetaAreaAt x86VmResources vg st0.secret) st0.metaAreas ∗
     FreeMetaRingSep st0.freeMetaRing ∗
     X86.brkOwn st0.brkStart st0.brkCur ∗
     SlabPool x86VmResources vg physAvail slotsAvail ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab
        (fun rets => |==> (nfPostStepStrong vg pl physAvail slotsAvail st0 gPos0 hvac.1 rets ∗ F))
        (fun rets => |==> (nfPostStepStrong vg pl physAvail slotsAvail st0 gPos0 hvac.1 rets ∗ F))
        onExit 18
        [.int .w64 (BitVec.ofNat 64 g.sc),
         .int .w64 (BitVec.ofNat 64 g.sc),
         .int .w64 g.metaAddr,
         .int .w64 g.nextMeta,
         .int .w64 (BitVec.ofNat 64 g.lastIdx)] := by
  intro g
  have hSc48g : g.sc < 48 := hsc48
  wp_erased_enter; repeat wp_erased_pure
  wp_erased_term
  simp only [BitVec.and_self]
  by_cases hNext0 : g.nextMeta = 0#64
  · simp only [hNext0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact nf_b19_wp hSym1 hSym2 hSym3 hSym4 hSym6 hvac hVa0 hall hsc48 hNext0 hRecAll
  · have hBne : (g.nextMeta != 0#64) = true := bne_iff_ne.mpr hNext0
    simp only [hBne, ↓reduceIte]
    obtain ⟨Fctx, hCtxO, hCtxC⟩ := allocCtx_focus_active_update (pl.atomAddr malloc_contextAtomId)
      st0 st0 hsc48 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ _ _ => rfl)
    rw [hCtxO]
    wp_erased_enter; repeat wp_erased_pure
    have hS1 : x86V4Arch.symAddr envCtx 1 = pl.atomAddr malloc_contextAtomId := hSym1
    have hAddrAct : pl.atomAddr malloc_contextAtomId + (BitVec.ofNat 64 g.sc <<< 3#64) + 80#64 =
        pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc) := by
      have hShl : BitVec.ofNat 64 g.sc <<< 3#64 = BitVec.ofNat 64 (8 * g.sc) := by
        apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; omega
      rw [hShl]; bv_omega
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc)) .full
             (AsmCore.leBytes64 (activeRingHead st0 g.sc)) ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
      (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc))
      (dq := .full) (bs := AsmCore.leBytes64 (activeRingHead st0 g.sc))
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, hS1]; exact hAddrAct)
      (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
    repeat wp_erased_pure
    wp_erased_term
    rw [hS1]
    by_cases hSelf : g.metaAddr = g.nextMeta
    · have hBeq : (g.metaAddr == g.nextMeta) = true := beq_iff_eq.mpr hSelf
      simp only [hBeq, ↓reduceIte]
      refine X86.Entails.trans (by rw [← hCtxC]; sep_perm)
        (nf_b29_wp hSym1 hSym2 hSym3 hSym4 hSym6 hvac hVa0 hall hsc48 hSelf.symm hRecAll)
    · have hBeq : (g.metaAddr == g.nextMeta) = false := beq_false_of_ne hSelf
      simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
      refine X86.Entails.trans (by rw [← hCtxC]; sep_perm)
        (nf_b80_wp hSym1 hSym2 hSym3 hSym4 hSym6 hvac hVa0 hall hsc48 hNext0 (Ne.symm hSelf) hRecAll)

private theorem nf_b24_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {physAvail slotsAvail : Nat} {st0 : Pure.MallocngState} {gPos0 idx : Nat}
    {F : X86.SepProp}
    (hSym1 : envCtx.symAddr 1 = pl.atomAddr malloc_contextAtomId)
    (hSym2 : envCtx.symAddr 2 = pl.atomAddr malloc_size_classesAtomId)
    (hSym3 : envCtx.symAddr 3 = pl.atomAddr malloc_contextAtomId + 848#64)
    (hSym4 : envCtx.symAddr 4 = pl.atomAddr malloc_contextAtomId + 912#64)
    (hSym6 : envCtx.symAddr 6 = pl.atomAddr malloc_contextAtomId + 16#64)
    (hvac : Pure.VacatedSlotState st0 gPos0 idx) (hVa0 : X86VaBounds st0)
    (hall : (1#32 <<< idx) + ((st0.groups[gPos0]'hvac.1).freedMask ||| (st0.groups[gPos0]'hvac.1).availMask) =
      Pure.fullSlotMask32 (st0.groups[gPos0]'hvac.1).lastIdx)
    (hsc48 : (st0.groups[gPos0]'hvac.1).sc < 48)
    (hMpPos : 0 < (st0.groups[gPos0]'hvac.1).mapPages)
    (hStrideGe : Pure.sizeClassStride (st0.groups[gPos0]'hvac.1).sc ≤ (st0.groups[gPos0]'hvac.1).stride)
    (hRecAll : NfRecAll vg pl envCtx physAvail slotsAvail st0 gPos0 idx hvac) :
    let g := st0.groups[gPos0]'hvac.1
    (RODataAtomLoaded malloc_size_classesAtom pl ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st0 ∗
     sepList MetaSlot st0.groups ∗
     sepList (GroupAt x86VmResources vg) st0.groups ∗
     sepList (MetaAreaAt x86VmResources vg st0.secret) st0.metaAreas ∗
     FreeMetaRingSep st0.freeMetaRing ∗
     X86.brkOwn st0.brkStart st0.brkCur ∗
     SlabPool x86VmResources vg physAvail slotsAvail ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab
        (fun rets => |==> (nfPostStepStrong vg pl physAvail slotsAvail st0 gPos0 hvac.1 rets ∗ F))
        (fun rets => |==> (nfPostStepStrong vg pl physAvail slotsAvail st0 gPos0 hvac.1 rets ∗ F))
        onExit 24
        [.int .w64 (BitVec.ofNat 64 g.sc),
         .int .w64 (BitVec.ofNat 64 g.sc),
         .int .w64 g.metaAddr,
         .int .w64 (BitVec.zeroExtend 64 (g.freedMask ||| g.availMask)),
         .int .w64 (BitVec.zeroExtend 64 (1#32 <<< idx)),
         .int .w64 g.nextMeta,
         .int .w64 (BitVec.ofNat 64 g.lastIdx)] := by
  intro g
  have vrf0 := extract_vacatedRingFacts hvac
  have hSc48g : g.sc < 48 := hsc48
  have hS1 : x86V4Arch.symAddr envCtx 1 = pl.atomAddr malloc_contextAtomId := hSym1
  wp_erased_enter; repeat wp_erased_pure
  wp_erased_term
  by_cases hSelf : g.metaAddr = g.nextMeta
  · have hBeq : (g.metaAddr == g.nextMeta) = true := beq_iff_eq.mpr hSelf
    simp only [hBeq, ↓reduceIte]
    obtain ⟨hsc, hRingSing, hHdIsG⟩ := nf_singleton_ring_of_next_eq_self hvac hsc48 hSelf.symm
    have hInRing : ∀ (hsc' : g.sc < st0.activeRings.length), g.groupId ∈ st0.activeRings[g.sc]'hsc' := by
      intro _; dsimp only [g]; rw [hRingSing]; exact List.mem_cons_self
    have hB33 : 7 ≤ g.sc ∧ g.sc ≤ 38 →
        (RODataAtomLoaded malloc_size_classesAtom pl ∗
         AllocCtx (pl.atomAddr malloc_contextAtomId) st0 ∗
         sepList MetaSlot st0.groups ∗
         sepList (GroupAt x86VmResources vg) st0.groups ∗
         sepList (MetaAreaAt x86VmResources vg st0.secret) st0.metaAreas ∗
         FreeMetaRingSep st0.freeMetaRing ∗
         X86.brkOwn st0.brkStart st0.brkCur ∗
         SlabPool x86VmResources vg physAvail slotsAvail ∗ F) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab
          (fun rets => |==> (nfPostStepStrong vg pl physAvail slotsAvail st0 gPos0 hvac.1 rets ∗ F))
          (fun rets => |==> (nfPostStepStrong vg pl physAvail slotsAvail st0 gPos0 hvac.1 rets ∗ F))
          onExit 33
          [.int .w64 (BitVec.ofNat 64 g.sc),
           .int .w64 g.metaAddr,
           .int .w64 (BitVec.zeroExtend 64 (g.freedMask ||| g.availMask)),
           .int .w64 (BitVec.zeroExtend 64 (1#32 <<< idx)),
           .int .w64 (pl.atomAddr malloc_contextAtomId),
           .int .w64 g.nextMeta] := by
      intro hInB
      have hRingSingOpt : st0.activeRings[g.sc]? = some [g.groupId] := by
        rw [List.getElem?_eq_getElem hsc, hRingSing]
      wp_erased_enter; repeat wp_erased_pure
      wp_erased_term
      have hDropRo : (RODataAtomLoaded malloc_size_classesAtom pl ∗
          AllocCtx (pl.atomAddr malloc_contextAtomId) st0 ∗
          sepList MetaSlot st0.groups ∗
          sepList (GroupAt x86VmResources vg) st0.groups ∗
          sepList (MetaAreaAt x86VmResources vg st0.secret) st0.metaAreas ∗
          FreeMetaRingSep st0.freeMetaRing ∗
          X86.brkOwn st0.brkStart st0.brkCur ∗
          SlabPool x86VmResources vg physAvail slotsAvail ∗ F) ⊢
          (AllocCtx (pl.atomAddr malloc_contextAtomId) st0 ∗
           sepList MetaSlot st0.groups ∗
           sepList (GroupAt x86VmResources vg) st0.groups ∗
           sepList (MetaAreaAt x86VmResources vg st0.secret) st0.metaAreas ∗
           FreeMetaRingSep st0.freeMetaRing ∗
           X86.brkOwn st0.brkStart st0.brkCur ∗
           SlabPool x86VmResources vg physAvail slotsAvail ∗ F) :=
        X86.sepConj_elim_right _ _
      split
      · exact X86.Entails.trans hDropRo
          (nf_b11_mark_vacated_wp hvac hVa0 hMpPos hInB.1 (by have := hInB.2; dsimp only [g] at this; omega) hStrideGe hRingSingOpt hInRing)
      · obtain ⟨Fctx, hCtxO, hCtxC⟩ := allocCtx_focus_active_update (pl.atomAddr malloc_contextAtomId)
          st0 st0 hsc48 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ _ _ => rfl)
        rw [hCtxO]
        wp_erased_enter; repeat wp_erased_pure
        have hAddrAct : pl.atomAddr malloc_contextAtomId + (BitVec.ofNat 64 g.sc <<< 3#64) + 80#64 =
            pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc) := by
          have hShl : BitVec.ofNat 64 g.sc <<< 3#64 = BitVec.ofNat 64 (8 * g.sc) := by
            apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; omega
          rw [hShl]; bv_omega
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc)) .full
                 (AsmCore.leBytes64 (activeRingHead st0 g.sc)) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
          (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc))
          (dq := .full) (bs := AsmCore.leBytes64 (activeRingHead st0 g.sc))
          (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]; exact hAddrAct)
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
        repeat wp_erased_pure
        wp_erased_term
        have hHdEqG : activeRingHead st0 g.sc = g.metaAddr := hHdIsG
        simp only [hHdEqG, hSelf, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        wp_erased_enter; wp_erased_term
        have hCtxCg : (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc)) .full
            (AsmCore.leBytes64 g.nextMeta) ∗ Fctx) = AllocCtx (pl.atomAddr malloc_contextAtomId) st0 := by
          rw [← hSelf, ← hHdEqG]; exact hCtxC
        have hPreB11 : (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc)) .full
            (AsmCore.leBytes64 g.nextMeta) ∗ RODataAtomLoaded malloc_size_classesAtom pl ∗ Fctx ∗
            sepList MetaSlot st0.groups ∗ sepList (GroupAt x86VmResources vg) st0.groups ∗
            sepList (MetaAreaAt x86VmResources vg st0.secret) st0.metaAreas ∗
            FreeMetaRingSep st0.freeMetaRing ∗ X86.brkOwn st0.brkStart st0.brkCur ∗
            SlabPool x86VmResources vg physAvail slotsAvail ∗ F) ⊢
            (AllocCtx (pl.atomAddr malloc_contextAtomId) st0 ∗
             sepList MetaSlot st0.groups ∗ sepList (GroupAt x86VmResources vg) st0.groups ∗
             sepList (MetaAreaAt x86VmResources vg st0.secret) st0.metaAreas ∗
             FreeMetaRingSep st0.freeMetaRing ∗ X86.brkOwn st0.brkStart st0.brkCur ∗
             SlabPool x86VmResources vg physAvail slotsAvail ∗ F) := by
          refine X86.Entails.trans (by rw [← hCtxCg]; sep_perm) hDropRo
        rw [← hSelf] at hPreB11 ⊢
        exact X86.Entails.trans hPreB11
          (nf_b11_mark_vacated_wp hvac hVa0 hMpPos hInB.1 (by have := hInB.2; dsimp only [g] at this; omega) hStrideGe hRingSingOpt hInRing)
    wp_erased_enter; repeat wp_erased_pure
    wp_erased_term
    simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte,
      show BitVec.truncate 32 31#64 = 31#32 from rfl]
    rw [hS1]
    by_cases hInBounce : 7 ≤ g.sc ∧ g.sc ≤ 38
    · have hUleT : BitVec.ule (BitVec.truncate W.w32.bits (BitVec.ofNat 64 g.sc) - 7#32) 31#32 = true := by
        have hAll : ∀ s : Fin 48, 7 ≤ s.1 → s.1 ≤ 38 →
            BitVec.ule (BitVec.truncate W.w32.bits (BitVec.ofNat 64 s.1) - 7#32) 31#32 = true := by decide
        exact hAll ⟨g.sc, hSc48g⟩ hInBounce.1 hInBounce.2
      simp only [hUleT, ↓reduceIte]
      have hBk : g.sc - 7 < st0.bounces.length := by have := vrf0.hbounces_len; omega
      obtain ⟨Fctx, hCtxO⟩ := allocCtx_focus_bounce (pl.atomAddr malloc_contextAtomId) st0 hBk (by
        have := vrf0.hbounces_len; omega)
      have hAddrB : pl.atomAddr malloc_contextAtomId +
          BitVec.signExtend W.w64.bits (BitVec.truncate W.w32.bits
            (BitVec.zeroExtend W.w64.bits (BitVec.truncate W.w32.bits (BitVec.ofNat 64 g.sc) - 7#32))) +
          880#64 = pl.atomAddr malloc_contextAtomId + 880#64 + BitVec.ofNat 64 (g.sc - 7) := by
        have hSub : BitVec.signExtend W.w64.bits (BitVec.truncate W.w32.bits
            (BitVec.zeroExtend W.w64.bits (BitVec.truncate W.w32.bits (BitVec.ofNat 64 g.sc) - 7#32))) =
            BitVec.ofNat 64 (g.sc - 7) := by
          have hAll : ∀ s : Fin 48, 7 ≤ s.1 → s.1 ≤ 38 →
              BitVec.signExtend W.w64.bits (BitVec.truncate W.w32.bits
                (BitVec.zeroExtend W.w64.bits (BitVec.truncate W.w32.bits (BitVec.ofNat 64 s.1) - 7#32))) =
              BitVec.ofNat 64 (s.1 - 7) := by decide
          exact hAll ⟨g.sc, hSc48g⟩ hInBounce.1 hInBounce.2
        rw [hSub]; bv_omega
      rw [hCtxO]
      wp_erased_enter; repeat wp_erased_pure
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 880#64 + BitVec.ofNat 64 (g.sc - 7)) .full
               [st0.bounces[g.sc - 7]'hBk] ∗ _)) ?_
      refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
        (a := pl.atomAddr malloc_contextAtomId + 880#64 + BitVec.ofNat 64 (g.sc - 7))
        (dq := .full) (bs := [st0.bounces[g.sc - 7]'hBk])
        (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]; exact hAddrB)
        (by simp [MemW.bytes]) ?_
      simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
      repeat wp_erased_pure
      wp_erased_term
      have hRepackCtxO : (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 880#64 + BitVec.ofNat 64 (g.sc - 7)) .full
          [st0.bounces[g.sc - 7]'hBk] ∗ RODataAtomLoaded malloc_size_classesAtom pl ∗ Fctx ∗
          sepList MetaSlot st0.groups ∗ sepList (GroupAt x86VmResources vg) st0.groups ∗
          sepList (MetaAreaAt x86VmResources vg st0.secret) st0.metaAreas ∗
          FreeMetaRingSep st0.freeMetaRing ∗ X86.brkOwn st0.brkStart st0.brkCur ∗
          SlabPool x86VmResources vg physAvail slotsAvail ∗ F) ⊢
          (RODataAtomLoaded malloc_size_classesAtom pl ∗ AllocCtx (pl.atomAddr malloc_contextAtomId) st0 ∗
           sepList MetaSlot st0.groups ∗ sepList (GroupAt x86VmResources vg) st0.groups ∗
           sepList (MetaAreaAt x86VmResources vg st0.secret) st0.metaAreas ∗
           FreeMetaRingSep st0.freeMetaRing ∗ X86.brkOwn st0.brkStart st0.brkCur ∗
           SlabPool x86VmResources vg physAvail slotsAvail ∗ F) := by
        rw [hCtxO]; sep_perm
      split
      · exact X86.Entails.trans hRepackCtxO
          (nf_b28_wp hSym1 hSym2 hSym3 hSym4 hSym6 hvac hVa0 hall hsc48 hSelf.symm hRecAll)
      · refine X86.Entails.trans hRepackCtxO ?_
        have hScU : g.sc < st0.usageByClass.length := by have := vrf0.husage_len; omega
        obtain ⟨FctxU, hCtxUO, _⟩ := allocCtx_focus_usage (pl.atomAddr malloc_contextAtomId) st0 hScU
        have hAddrU : pl.atomAddr malloc_contextAtomId + (BitVec.ofNat 64 g.sc <<< 3#64) + 464#64 =
            pl.atomAddr malloc_contextAtomId + 464#64 + BitVec.ofNat 64 (8 * g.sc) := by
          have hShl : BitVec.ofNat 64 g.sc <<< 3#64 = BitVec.ofNat 64 (8 * g.sc) := by
            apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; omega
          rw [hShl]; bv_omega
        rw [hCtxUO]
        wp_erased_enter; repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 464#64 + BitVec.ofNat 64 (8 * g.sc)) .full
                 (AsmCore.leBytes64 (st0.usageByClass[g.sc]'hScU)) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
          (a := pl.atomAddr malloc_contextAtomId + 464#64 + BitVec.ofNat 64 (8 * g.sc))
          (dq := .full) (bs := AsmCore.leBytes64 (st0.usageByClass[g.sc]'hScU))
          (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]; exact hAddrU)
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
        repeat wp_erased_pure
        wp_erased_term
        simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil, List.getD,
          List.getElem?_cons_zero, Option.getD_some, ↓reduceDIte]
        have hRepackCtxUO : (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 464#64 + BitVec.ofNat 64 (8 * g.sc)) .full
            (AsmCore.leBytes64 (st0.usageByClass[g.sc]'hScU)) ∗ RODataAtomLoaded malloc_size_classesAtom pl ∗ FctxU ∗
            sepList MetaSlot st0.groups ∗ sepList (GroupAt x86VmResources vg) st0.groups ∗
            sepList (MetaAreaAt x86VmResources vg st0.secret) st0.metaAreas ∗
            FreeMetaRingSep st0.freeMetaRing ∗ X86.brkOwn st0.brkStart st0.brkCur ∗
            SlabPool x86VmResources vg physAvail slotsAvail ∗ F) ⊢
            (RODataAtomLoaded malloc_size_classesAtom pl ∗ AllocCtx (pl.atomAddr malloc_contextAtomId) st0 ∗
             sepList MetaSlot st0.groups ∗ sepList (GroupAt x86VmResources vg) st0.groups ∗
             sepList (MetaAreaAt x86VmResources vg st0.secret) st0.metaAreas ∗
             FreeMetaRingSep st0.freeMetaRing ∗ X86.brkOwn st0.brkStart st0.brkCur ∗
             SlabPool x86VmResources vg physAvail slotsAvail ∗ F) := by
          rw [hCtxUO]; sep_perm
        split
        · exact X86.Entails.trans hRepackCtxUO (hB33 hInBounce)
        · wp_erased_enter; repeat wp_erased_pure
          wp_erased_term
          simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil, List.getD,
            List.getElem?_cons_zero, Option.getD_some, ↓reduceDIte]
          split
          · exact X86.Entails.trans hRepackCtxUO
              (nf_b28_wp hSym1 hSym2 hSym3 hSym4 hSym6 hvac hVa0 hall hsc48 hSelf.symm hRecAll)
          · exact X86.Entails.trans hRepackCtxUO (hB33 hInBounce)
    · have hUleF : BitVec.ule (BitVec.truncate W.w32.bits (BitVec.ofNat 64 g.sc) - 7#32) 31#32 = false := by
        have hAll : ∀ s : Fin 48, ¬(7 ≤ s.1 ∧ s.1 ≤ 38) →
            BitVec.ule (BitVec.truncate W.w32.bits (BitVec.ofNat 64 s.1) - 7#32) 31#32 = false := by decide
        exact hAll ⟨g.sc, hSc48g⟩ hInBounce
      simp only [hUleF, Bool.false_eq_true, ↓reduceIte]
      exact nf_b28_wp hSym1 hSym2 hSym3 hSym4 hSym6 hvac hVa0 hall hsc48 hSelf.symm hRecAll
  · have hBeq : (g.metaAddr == g.nextMeta) = false := beq_false_of_ne hSelf
    simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
    wp_erased_enter; repeat wp_erased_pure
    wp_erased_term
    simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte, BitVec.and_self]
    by_cases hNext0 : g.nextMeta = 0#64
    · simp only [hNext0, beq_self_eq_true, ↓reduceIte]
      exact nf_b19_wp hSym1 hSym2 hSym3 hSym4 hSym6 hvac hVa0 hall hsc48 hNext0 hRecAll
    · have hBeq0 : (g.nextMeta == 0#64) = false := beq_false_of_ne hNext0
      simp only [hBeq0, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨Fctx, hCtxO, hCtxC⟩ := allocCtx_focus_active_update (pl.atomAddr malloc_contextAtomId)
        st0 st0 hsc48 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ _ _ => rfl)
      rw [hCtxO]
      wp_erased_enter; repeat wp_erased_pure
      have hAddrAct : pl.atomAddr malloc_contextAtomId + (BitVec.ofNat 64 g.sc <<< 3#64) + 80#64 =
          pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc) := by
        have hShl : BitVec.ofNat 64 g.sc <<< 3#64 = BitVec.ofNat 64 (8 * g.sc) := by
          apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; omega
        rw [hShl]; bv_omega
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc)) .full
               (AsmCore.leBytes64 (activeRingHead st0 g.sc)) ∗ _)) ?_
      refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
        (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc))
        (dq := .full) (bs := AsmCore.leBytes64 (activeRingHead st0 g.sc))
        (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, hS1]; exact hAddrAct)
        (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
      simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
      wp_erased_term
      rw [hS1]
      refine X86.Entails.trans (by rw [← hCtxC]; sep_perm)
        (nf_b80_wp hSym1 hSym2 hSym3 hSym4 hSym6 hvac hVa0 hall hsc48 hNext0 (Ne.symm hSelf) hRecAll)

private theorem nf_b22_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {physAvail slotsAvail : Nat} {st0 : Pure.MallocngState} {gPos0 idx : Nat}
    {F : X86.SepProp}
    (hSym1 : envCtx.symAddr 1 = pl.atomAddr malloc_contextAtomId)
    (hSym2 : envCtx.symAddr 2 = pl.atomAddr malloc_size_classesAtomId)
    (hSym3 : envCtx.symAddr 3 = pl.atomAddr malloc_contextAtomId + 848#64)
    (hSym4 : envCtx.symAddr 4 = pl.atomAddr malloc_contextAtomId + 912#64)
    (hSym6 : envCtx.symAddr 6 = pl.atomAddr malloc_contextAtomId + 16#64)
    (hvac : Pure.VacatedSlotState st0 gPos0 idx) (hVa0 : X86VaBounds st0)
    (hall : (1#32 <<< idx) + ((st0.groups[gPos0]'hvac.1).freedMask ||| (st0.groups[gPos0]'hvac.1).availMask) =
      Pure.fullSlotMask32 (st0.groups[gPos0]'hvac.1).lastIdx)
    (hsc48 : (st0.groups[gPos0]'hvac.1).sc < 48)
    (hMpPos : 0 < (st0.groups[gPos0]'hvac.1).mapPages)
    (hStrideGe : Pure.sizeClassStride (st0.groups[gPos0]'hvac.1).sc ≤ (st0.groups[gPos0]'hvac.1).stride)
    (hRecAll : NfRecAll vg pl envCtx physAvail slotsAvail st0 gPos0 idx hvac) :
    let g := st0.groups[gPos0]'hvac.1
    (RODataAtomLoaded malloc_size_classesAtom pl ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st0 ∗
     sepList MetaSlot st0.groups ∗
     sepList (GroupAt x86VmResources vg) st0.groups ∗
     sepList (MetaAreaAt x86VmResources vg st0.secret) st0.metaAreas ∗
     FreeMetaRingSep st0.freeMetaRing ∗
     X86.brkOwn st0.brkStart st0.brkCur ∗
     SlabPool x86VmResources vg physAvail slotsAvail ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab
        (fun rets => |==> (nfPostStepStrong vg pl physAvail slotsAvail st0 gPos0 hvac.1 rets ∗ F))
        (fun rets => |==> (nfPostStepStrong vg pl physAvail slotsAvail st0 gPos0 hvac.1 rets ∗ F))
        onExit 22
        [.int .w64 (BitVec.ofNat 64 g.sc),
         .int .w64 (BitVec.ofNat 64 g.sc),
         .int .w64 g.metaAddr,
         .int .w64 (BitVec.zeroExtend 64 (g.freedMask ||| g.availMask)),
         .int .w64 (BitVec.zeroExtend 64 (1#32 <<< idx)),
         .int .w64 g.nextMeta,
         .int .w64 (BitVec.ofNat 64 g.lastIdx)] := by
  intro g
  wp_erased_enter; wp_erased_term
  exact nf_b24_wp hSym1 hSym2 hSym3 hSym4 hSym6 hvac hVa0 hall hsc48 hMpPos hStrideGe hRecAll

private theorem nf_b21_sext_sc {sc : Nat} (hsc : sc < 48) :
    BitVec.signExtend W.w64.bits (BitVec.truncate W.w32.bits (BitVec.ofNat 64 sc)) =
      BitVec.ofNat 64 sc := by
  have hToNat : (BitVec.truncate W.w32.bits (BitVec.ofNat 64 sc)).toNat = sc := by
    simp only [BitVec.truncate, W.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hMsb : (BitVec.truncate W.w32.bits (BitVec.ofNat 64 sc)).msb = false := by
    rw [BitVec.msb_eq_decide, hToNat]
    change decide (2 ^ (32 - 1) ≤ sc) = false
    exact decide_eq_false (by omega)
  change BitVec.signExtend 64 (BitVec.truncate W.w32.bits (BitVec.ofNat 64 sc)) = BitVec.ofNat 64 sc
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hMsb]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hToNat]

private theorem nf_b21_cond_eq {lastIdx sc mapPages : Nat} {freeable : Bool}
    (hsc : sc < 48) (hMpPos : 0 < mapPages) (hMpBound : mapPages * 4096 < 2 ^ 64) :
    (((Pure.packMetaFlags lastIdx freeable sc mapPages &&& 0xfffffffffffff000#64) +
        0xfffffffffffffff0#64).ult
      (BitVec.signExtend 64
        (BitVec.zeroExtend 32 (BitVec.ofNat 16 (Pure.sizeClassUnits sc)) <<< 4))) =
      decide (mapPages * 4096 - 16 < Pure.sizeClassStride sc) := by
  have hMapBytes : Pure.packMetaFlags lastIdx freeable sc mapPages &&& 0xfffffffffffff000#64 =
      BitVec.ofNat 64 (mapPages * 4096) := packMetaFlags_mapBytes
  have hUnitsLe : Pure.sizeClassUnits sc ≤ 8191 := Pure.sizeClassUnits_le hsc
  have hRhsToNat :
      (BitVec.zeroExtend 32 (BitVec.ofNat 16 (Pure.sizeClassUnits sc)) <<< 4).toNat =
        Pure.sizeClassUnits sc * 16 := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hMsbF :
      (BitVec.zeroExtend 32 (BitVec.ofNat 16 (Pure.sizeClassUnits sc)) <<< 4).msb = false := by
    rw [BitVec.msb_eq_decide, hRhsToNat]
    exact decide_eq_false (by omega)
  have hRhsEq : BitVec.signExtend 64
      (BitVec.zeroExtend 32 (BitVec.ofNat 16 (Pure.sizeClassUnits sc)) <<< 4) =
      BitVec.ofNat 64 (Pure.sizeClassStride sc) := by
    unfold Pure.sizeClassStride Pure.UNIT
    rw [BitVec.signExtend_eq_setWidth_of_msb_false hMsbF]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hRhsToNat]
  have hLhsEq : BitVec.ofNat 64 (mapPages * 4096) + 0xfffffffffffffff0#64 =
      BitVec.ofNat 64 (mapPages * 4096 - 16) := by
    have hNeg : (0xfffffffffffffff0#64 : BitVec 64) = -16#64 := rfl
    have hSplit : BitVec.ofNat 64 (mapPages * 4096) =
        BitVec.ofNat 64 (mapPages * 4096 - 16) + 16#64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hNeg, hSplit, BitVec.add_assoc, show (16#64 : BitVec 64) + -16#64 = 0#64 from rfl, BitVec.add_zero]
  rw [hMapBytes, hLhsEq, hRhsEq, BitVec.ult]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by unfold Pure.sizeClassStride Pure.UNIT; omega)]

set_option maxRecDepth 4096 in
private theorem nf_b21_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {physAvail slotsAvail : Nat} {st0 : Pure.MallocngState} {gPos0 idx : Nat}
    {F : X86.SepProp}
    (hSym1 : envCtx.symAddr 1 = pl.atomAddr malloc_contextAtomId)
    (hSym2 : envCtx.symAddr 2 = pl.atomAddr malloc_size_classesAtomId)
    (hSym3 : envCtx.symAddr 3 = pl.atomAddr malloc_contextAtomId + 848#64)
    (hSym4 : envCtx.symAddr 4 = pl.atomAddr malloc_contextAtomId + 912#64)
    (hSym6 : envCtx.symAddr 6 = pl.atomAddr malloc_contextAtomId + 16#64)
    (hvac : Pure.VacatedSlotState st0 gPos0 idx) (hVa0 : X86VaBounds st0)
    (hall : (1#32 <<< idx) + ((st0.groups[gPos0]'hvac.1).freedMask ||| (st0.groups[gPos0]'hvac.1).availMask) =
      Pure.fullSlotMask32 (st0.groups[gPos0]'hvac.1).lastIdx)
    (hsc48 : (st0.groups[gPos0]'hvac.1).sc < 48)
    (hLast0 : (st0.groups[gPos0]'hvac.1).lastIdx = 0)
    (hMpPos : 0 < (st0.groups[gPos0]'hvac.1).mapPages)
    (hRecAll : NfRecAll vg pl envCtx physAvail slotsAvail st0 gPos0 idx hvac) :
    let g := st0.groups[gPos0]'hvac.1
    (RODataAtomLoaded malloc_size_classesAtom pl ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st0 ∗
     sepList MetaSlot st0.groups ∗
     sepList (GroupAt x86VmResources vg) st0.groups ∗
     sepList (MetaAreaAt x86VmResources vg st0.secret) st0.metaAreas ∗
     FreeMetaRingSep st0.freeMetaRing ∗
     X86.brkOwn st0.brkStart st0.brkCur ∗
     SlabPool x86VmResources vg physAvail slotsAvail ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab
        (fun rets => |==> (nfPostStepStrong vg pl physAvail slotsAvail st0 gPos0 hvac.1 rets ∗ F))
        (fun rets => |==> (nfPostStepStrong vg pl physAvail slotsAvail st0 gPos0 hvac.1 rets ∗ F))
        onExit 21
        [.int .w64 (BitVec.ofNat 64 g.sc),
         .int .w64 (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages),
         .int .w64 g.metaAddr,
         .int .w64 (BitVec.zeroExtend 64 (g.freedMask ||| g.availMask)),
         .int .w64 (BitVec.zeroExtend 64 (1#32 <<< idx)),
         .int .w64 g.nextMeta,
         .int .w64 (BitVec.ofNat 64 g.lastIdx)] := by
  intro g
  have hS2 : x86V4Arch.symAddr envCtx 2 = pl.atomAddr malloc_size_classesAtomId := hSym2
  have hSc48g : g.sc < 48 := hsc48
  have hMpBound : g.mapPages * 4096 < 2 ^ 64 := by
    have hVaG := hVa0.2.1 g (List.getElem_mem hvac.1)
    have h1 := hVaG.2
    simp only [show 0 < g.mapPages from hMpPos, ↓reduceIte, Pure.GroupDesc.physBytes] at h1
    unfold X86_USER_VA_LIMIT at h1; omega
  have hSextSc := nf_b21_sext_sc hSc48g
  have hRoSc := rodata_size_classes_u16 pl hSc48g
  refine X86.Entails.trans (by
    refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup _))) ?_
    rw [X86.sepConj_assoc]
    exact X86.sepConj_mono_left _ hRoSc :
    _ ⊢ (X86.ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * g.sc)) .discarded
           (BitVec.ofNat 16 (Pure.sizeClassUnits g.sc)) ∗ _)) ?_
  unfold X86.ptsToU16
  wp_erased_enter; repeat wp_erased_pure
  have hShlSc : BitVec.ofNat 64 g.sc <<< 1 = BitVec.ofNat 64 (2 * g.sc) := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; omega
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w16)
    (a := pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * g.sc))
    (dq := .discarded) (bs := AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits g.sc)))
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, hS2,
          hSextSc, hShlSc])
    (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w16]
  repeat wp_erased_pure
  wp_erased_term
  have hMpPosG : 0 < g.mapPages := hMpPos
  rw [hSextSc, nf_b21_cond_eq hSc48g hMpPosG hMpBound]
  refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
  by_cases hLt : g.mapPages * 4096 - 16 < Pure.sizeClassStride g.sc
  · simp only [decide_eq_true hLt, ↓reduceIte]
    exact nf_b18_wp hSym1 hSym2 hSym3 hSym4 hSym6 hvac hVa0 hall hsc48 hRecAll
  · simp only [decide_eq_false hLt, Bool.false_eq_true, ↓reduceIte]
    have hStrideGe : Pure.sizeClassStride g.sc ≤ g.stride := by
      have hL0 : g.lastIdx = 0 := hLast0
      have hStrideEq : g.stride = g.mapPages * 4096 - 16 := by
        unfold Pure.GroupDesc.stride Pure.groupStride
        simp only [hL0, beq_self_eq_true, Bool.true_and, decide_eq_true hMpPosG, ↓reduceIte, ite_self]
      omega
    exact nf_b22_wp hSym1 hSym2 hSym3 hSym4 hSym6 hvac hVa0 hall hsc48 hMpPosG hStrideGe hRecAll

private theorem nf_b14_allfree_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {physAvail slotsAvail : Nat} {st0 : Pure.MallocngState} {gPos0 idx : Nat}
    {F : X86.SepProp}
    (hSym1 : envCtx.symAddr 1 = pl.atomAddr malloc_contextAtomId)
    (hSym2 : envCtx.symAddr 2 = pl.atomAddr malloc_size_classesAtomId)
    (hSym3 : envCtx.symAddr 3 = pl.atomAddr malloc_contextAtomId + 848#64)
    (hSym4 : envCtx.symAddr 4 = pl.atomAddr malloc_contextAtomId + 912#64)
    (hSym6 : envCtx.symAddr 6 = pl.atomAddr malloc_contextAtomId + 16#64)
    (hvac : Pure.VacatedSlotState st0 gPos0 idx) (hVa0 : X86VaBounds st0)
    (hall : (1#32 <<< idx) + ((st0.groups[gPos0]'hvac.1).freedMask ||| (st0.groups[gPos0]'hvac.1).availMask) =
      Pure.fullSlotMask32 (st0.groups[gPos0]'hvac.1).lastIdx)
    (hRecAll : NfRecAll vg pl envCtx physAvail slotsAvail st0 gPos0 idx hvac) :
    let g := st0.groups[gPos0]'hvac.1
    (RODataAtomLoaded malloc_size_classesAtom pl ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st0 ∗
     sepList MetaSlot st0.groups ∗
     sepList (GroupAt x86VmResources vg) st0.groups ∗
     sepList (MetaAreaAt x86VmResources vg st0.secret) st0.metaAreas ∗
     FreeMetaRingSep st0.freeMetaRing ∗
     X86.brkOwn st0.brkStart st0.brkCur ∗
     SlabPool x86VmResources vg physAvail slotsAvail ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab
        (fun rets => |==> (nfPostStepStrong vg pl physAvail slotsAvail st0 gPos0 hvac.1 rets ∗ F))
        (fun rets => |==> (nfPostStepStrong vg pl physAvail slotsAvail st0 gPos0 hvac.1 rets ∗ F))
        onExit 14
        [.int .w64 (BitVec.ofNat 64 g.sc),
         .int .w64 (BitVec.ofNat 64 g.lastIdx),
         .int .w64 g.metaAddr,
         .int .w64 (BitVec.zeroExtend 64 (g.freedMask ||| g.availMask)),
         .int .w64 (BitVec.zeroExtend 64 (1#32 <<< idx)),
         .int .w64 (BitVec.ofNat 64 g.lastIdx)] := by
  intro g
  have vrf0 := extract_vacatedRingFacts hvac
  have hS2 : x86V4Arch.symAddr envCtx 2 = pl.atomAddr malloc_size_classesAtomId := hSym2
  have hMetaSplit := sepList_extract MetaSlot st0.groups gPos0 hvac.1
  obtain ⟨FgL, hFgLO, hFgLC⟩ := metaSlot_focus_links g
  rw [hMetaSplit, hFgLO]
  wp_erased_enter; repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 g.nextMeta) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := g.metaAddr + 8#64) (dq := .full) (bs := AsmCore.leBytes64 g.nextMeta)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  repeat wp_erased_pure
  wp_erased_term
  have hRepackMeta0 :
      (X86.ptsTo g.metaAddr .full (AsmCore.leBytes64 g.prevMeta) ∗
       X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 g.nextMeta) ∗ FgL ∗
       sepList MetaSlot (st0.groups.take gPos0 ++ st0.groups.drop (gPos0 + 1))) =
      sepList MetaSlot st0.groups := by
    rw [hMetaSplit, ← hFgLC g.prevMeta g.nextMeta]; sep_perm
  rcases vrf0.hsc_cases with hsc48 | hsc63
  · have hSc48g : g.sc < 48 := hsc48
    have hSgtF : (BitVec.truncate 32 47#64).slt (BitVec.truncate 32 (BitVec.ofNat 64 g.sc)) = false := by
      have hAll : ∀ s : Fin 48,
          (BitVec.truncate 32 47#64).slt (BitVec.truncate 32 (BitVec.ofNat 64 s.1)) = false := by decide
      exact hAll ⟨g.sc, hSc48g⟩
    simp only [hSgtF, Bool.false_eq_true, ↓reduceIte]
    have hSextSc : BitVec.signExtend W.w64.bits (BitVec.truncate W.w32.bits (BitVec.ofNat 64 g.sc)) =
        BitVec.ofNat 64 g.sc := by
      have hAll : ∀ s : Fin 48,
          BitVec.signExtend W.w64.bits (BitVec.truncate W.w32.bits (BitVec.ofNat 64 s.1)) = BitVec.ofNat 64 s.1 := by
        decide
      exact hAll ⟨g.sc, hSc48g⟩
    refine X86.Entails.trans (by rw [← hRepackMeta0]; sep_perm :
      _ ⊢ (RODataAtomLoaded malloc_size_classesAtom pl ∗
           AllocCtx (pl.atomAddr malloc_contextAtomId) st0 ∗
           sepList MetaSlot st0.groups ∗ sepList (GroupAt x86VmResources vg) st0.groups ∗
           sepList (MetaAreaAt x86VmResources vg st0.secret) st0.metaAreas ∗
           FreeMetaRingSep st0.freeMetaRing ∗ X86.brkOwn st0.brkStart st0.brkCur ∗
           SlabPool x86VmResources vg physAvail slotsAvail ∗ F)) ?_
    have hMetaOpen32 : MetaSlot g =
        (X86.ptsTo (g.metaAddr + 32#64) .full
           (AsmCore.leBytes64 (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages)) ∗
         (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
          X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗
          X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full g.groupAddr ∗
          X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full g.availMask ∗
          X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full g.freedMask)) := by
      unfold MetaSlot X86.ptsToU64
      have h32 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS = g.metaAddr + 32#64 := rfl
      rw [h32]; sep_perm
    rw [hMetaSplit, hMetaOpen32]
    wp_erased_enter; repeat wp_erased_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (g.metaAddr + 32#64) .full
             (AsmCore.leBytes64 (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages)) ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
      (a := g.metaAddr + 32#64) (dq := .full)
      (bs := AsmCore.leBytes64 (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages))
      (by simp [envGet, List.getD, Option.getD_some, Val.as64])
      (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
    repeat wp_erased_pure
    wp_erased_term
    have hRepackMeta32 :
        (X86.ptsTo (g.metaAddr + 32#64) .full
           (AsmCore.leBytes64 (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages)) ∗
         (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
          X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗
          X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full g.groupAddr ∗
          X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full g.availMask ∗
          X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full g.freedMask) ∗
         sepList MetaSlot (st0.groups.take gPos0 ++ st0.groups.drop (gPos0 + 1))) =
        sepList MetaSlot st0.groups := by
      rw [hMetaSplit, hMetaOpen32]; sep_perm
    refine X86.Entails.trans (by rw [← hRepackMeta32]; sep_perm :
      _ ⊢ (RODataAtomLoaded malloc_size_classesAtom pl ∗
           AllocCtx (pl.atomAddr malloc_contextAtomId) st0 ∗
           sepList MetaSlot st0.groups ∗ sepList (GroupAt x86VmResources vg) st0.groups ∗
           sepList (MetaAreaAt x86VmResources vg st0.secret) st0.metaAreas ∗
           FreeMetaRingSep st0.freeMetaRing ∗ X86.brkOwn st0.brkStart st0.brkCur ∗
           SlabPool x86VmResources vg physAvail slotsAvail ∗ F)) ?_
    simp only [BitVec.and_self]
    by_cases hLast0 : g.lastIdx = 0
    · have hLastF : (BitVec.truncate W.w8.bits (BitVec.ofNat 64 g.lastIdx) != 0#8) = false := by
        rw [hLast0]; decide
      simp only [hLastF, Bool.false_eq_true, ↓reduceIte]
      wp_erased_enter; repeat wp_erased_pure
      wp_erased_term
      have hMpBound : g.mapPages * 4096 < 2 ^ 64 := by
        have hVaG := hVa0.2.1 g (List.getElem_mem hvac.1)
        by_cases hmp : 0 < g.mapPages
        · have h1 := hVaG.2
          simp only [hmp, ↓reduceIte, Pure.GroupDesc.physBytes] at h1
          unfold X86_USER_VA_LIMIT at h1; omega
        · omega
      have hMapBytes : Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages &&& 0xfffffffffffff000#64 =
          BitVec.ofNat 64 (g.mapPages * 4096) :=
        packMetaFlags_mapBytes
      simp only [BitVec.and_self, hMapBytes]
      by_cases hMp0 : g.mapPages = 0
      · simp only [hMp0, Nat.zero_mul, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        wp_erased_enter; repeat wp_erased_pure
        wp_erased_term
        simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte]
        rw [hSextSc]
        exact nf_b18_wp hSym1 hSym2 hSym3 hSym4 hSym6 hvac hVa0 hall hsc48 hRecAll
      · have hMpPos : 0 < g.mapPages := by omega
        have hMpNz : BitVec.ofNat 64 (g.mapPages * 4096) ≠ 0#64 := by
          intro hEq
          have := congrArg BitVec.toNat hEq
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMpBound] at this
          omega
        have hBneMp : (BitVec.ofNat 64 (g.mapPages * 4096) != 0#64) = true := bne_iff_ne.mpr hMpNz
        simp only [hBneMp, ↓reduceIte]
        exact nf_b21_wp hSym1 hSym2 hSym3 hSym4 hSym6 hvac hVa0 hall hsc48 hLast0 hMpPos hRecAll
    · have hLastT : (BitVec.truncate W.w8.bits (BitVec.ofNat 64 g.lastIdx) != 0#8) = true := by
        have hAll : ∀ l : Fin 32, l.1 ≠ 0 →
            (BitVec.truncate W.w8.bits (BitVec.ofNat 64 l.1) != 0#8) = true := by decide
        exact hAll ⟨g.lastIdx, vrf0.hlast32⟩ hLast0
      simp only [hLastT, ↓reduceIte]
      wp_erased_enter; repeat wp_erased_pure
      wp_erased_term
      simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte, BitVec.and_self]
      rw [hSextSc]
      have hMpBound2 : g.mapPages * 4096 < 2 ^ 64 := by
        have hVaG := hVa0.2.1 g (List.getElem_mem hvac.1)
        by_cases hmp : 0 < g.mapPages
        · have h1 := hVaG.2
          simp only [hmp, ↓reduceIte, Pure.GroupDesc.physBytes] at h1
          unfold X86_USER_VA_LIMIT at h1; omega
        · omega
      simp only [packMetaFlags_mapBytes]
      by_cases hMp0 : g.mapPages = 0
      · simp only [hMp0, Nat.zero_mul, beq_self_eq_true, ↓reduceIte]
        exact nf_b18_wp hSym1 hSym2 hSym3 hSym4 hSym6 hvac hVa0 hall hsc48 hRecAll
      · have hMpNz : BitVec.ofNat 64 (g.mapPages * 4096) ≠ 0#64 := by
          intro hEq
          have := congrArg BitVec.toNat hEq
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMpBound2] at this
          omega
        have hBeq0 : (BitVec.ofNat 64 (g.mapPages * 4096) == 0#64) = false := beq_false_of_ne hMpNz
        simp only [hBeq0, Bool.false_eq_true, ↓reduceIte]
        exact nf_b24_wp hSym1 hSym2 hSym3 hSym4 hSym6 hvac hVa0 hall hsc48
          (by dsimp only [g] at hMp0; omega) (vrf0.hstride_ge hsc48 (Or.inl hLast0)) hRecAll
  · have hSgtT : (BitVec.truncate 32 47#64).slt (BitVec.truncate 32 (BitVec.ofNat 64 g.sc)) = true := by
      have h63 : g.sc = 63 := hsc63
      rw [h63]; decide
    simp only [hSgtT, ↓reduceIte]
    obtain ⟨_, _, _, _, _, _, hNext0, _, _⟩ := vrf0.hmmap_shape hsc63
    wp_erased_enter; repeat wp_erased_pure
    wp_erased_term
    have hNext0g : g.nextMeta = 0#64 := hNext0
    simp only [hNext0g, BitVec.and_self]
    let stBase := Pure.unlinkAndEraseMmapGroupState st0 gPos0 none st0.usageByClass
    have hMetaEr := sepList_eraseAt MetaSlot st0.groups gPos0 hvac.1
    have hGrpEr := sepList_eraseAt (GroupAt x86VmResources vg) st0.groups gPos0 hvac.1
    have hStBaseEq : stBase = { st0 with groups := Pure.eraseAt st0.groups gPos0 } := by
      unfold stBase Pure.unlinkAndEraseMmapGroupState; rw [List.getElem?_eq_getElem hvac.1]
    have hCtxEq : AllocCtx (pl.atomAddr malloc_contextAtomId) st0 =
        AllocCtx (pl.atomAddr malloc_contextAtomId) stBase := by
      have hHead : ∀ k, activeRingHead st0 k = activeRingHead stBase k := by
        intro k
        unfold activeRingHead; rw [hStBaseEq]; dsimp only
        cases hHd : (st0.activeRings.getD k []).head? with
        | none => rfl
        | some gid =>
          have hNeG : gid ≠ g.groupId := by
            intro hEq; subst hEq
            have hkLen : k < st0.activeRings.length := by
              by_cases hlt : k < st0.activeRings.length
              · exact hlt
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hHd
                simp at hHd
            have hMem : g.groupId ∈ st0.activeRings[k]'hkLen := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkLen, Option.getD_some] at hHd
              exact List.mem_of_head? hHd
            obtain ⟨j, hj, hjId, hjSc⟩ := (vrf0.hring_inv k hkLen).2.1 g.groupId hMem
            have hjEq : j = gPos0 := nodup_getElem_inj vrf0.hgid_nd (by simp [hj]) (by simp [hvac.1]) (by
              simp only [List.getElem_map]; exact hjId)
            subst hjEq
            have hScK : g.sc = k := hjSc
            have := vrf0.hrings_len; have h63 : g.sc = 63 := hsc63; omega
          dsimp only
          rw [nf_find_eraseAt_of_ne st0.groups gPos0 hvac.1 gid hNeG]
      unfold AllocCtx freeMetaHead Pure.NUM_SIZE_CLASSES
      have hM : (List.range 48).map (activeRingHead st0) = (List.range 48).map (activeRingHead stBase) :=
        List.map_congr_left fun k _ => hHead k
      rw [hM, hStBaseEq]
    refine X86.Entails.trans (by rw [← hRepackMeta0, hNext0g]; sep_perm :
      _ ⊢ (RODataAtomLoaded malloc_size_classesAtom pl ∗
           AllocCtx (pl.atomAddr malloc_contextAtomId) st0 ∗
           sepList MetaSlot st0.groups ∗ sepList (GroupAt x86VmResources vg) st0.groups ∗
           sepList (MetaAreaAt x86VmResources vg st0.secret) st0.metaAreas ∗
           FreeMetaRingSep st0.freeMetaRing ∗ X86.brkOwn st0.brkStart st0.brkCur ∗
           SlabPool x86VmResources vg physAvail slotsAvail ∗ F)) ?_
    refine X86.Entails.trans ?_
      (nf_b83_after_unlink_wp hSym1 hSym2 hSym3 hSym4 hSym6 hvac hVa0 hall
        (gM := g) rfl rfl rfl rfl rfl rfl (optRIdx := none) (Or.inl hsc63)
        (usage' := st0.usageByClass) (Or.inr ⟨hsc63, rfl⟩) (stSp := stBase) (Or.inl rfl) hRecAll)
    rw [hCtxEq, hMetaEr, hGrpEr, hStBaseEq]; dsimp only
    sep_perm

/-! ## 6. Entry Dispatch (`B0 -> {B13 -> B14 | B1}`), Strong Induction & Exported `FnSpecAt` -/

private theorem nf_packMetaFlags_freeable_bit (lastIdx sc mapPages : Nat) :
    (BitVec.truncate W.w32.bits
      (BitVec.zeroExtend 64
        (BitVec.truncate 8 (Pure.packMetaFlags lastIdx true sc mapPages))) &&& 32#32 == 0#32) = false := by
  have h5 : (BitVec.truncate W.w32.bits
      (BitVec.zeroExtend 64
        (BitVec.truncate 8 (Pure.packMetaFlags lastIdx true sc mapPages))) &&& 32#32).getLsbD 5 = true := by
    unfold Pure.packMetaFlags
    simp [BitVec.getLsbD_and, BitVec.getLsbD_or]
    exact Or.inr (by decide)
  exact beq_false_of_ne (fun h => by rw [h] at h5; simp at h5)

private theorem nf_b0_extract_sc (lastIdx sc mapPages : Nat) (freeable : Bool)
    (hlast : lastIdx < 32) (hsc : sc < 64) :
    let h16 := BitVec.setWidth 16 (Pure.packMetaFlags lastIdx freeable sc mapPages)
    BitVec.zeroExtend 64
      (BitVec.setWidth 32
        (bvInsertBits 0 16 (BitVec.zeroExtend 64 h16) (BitVec.zeroExtend 64 (h16 >>> 6))) &&& 63#32) =
      BitVec.ofNat 64 sc := by
  intro h16
  have hSc16 : (h16 >>> 6#16) &&& 0x3f#16 = BitVec.ofNat 16 sc :=
    packMetaFlags_sc hlast hsc
  have hGen : ∀ (x : BitVec 16),
      BitVec.zeroExtend 64
        (BitVec.setWidth 32
          (bvInsertBits 0 16 (BitVec.zeroExtend 64 x) (BitVec.zeroExtend 64 (x >>> 6))) &&& 63#32) =
        BitVec.zeroExtend 64 ((x >>> 6#16) &&& 0x3f#16) := by
    intro x
    rw [show (x >>> 6#16) = (x >>> 6) from rfl]
    unfold bvInsertBits
    apply BitVec.eq_of_getLsbD_eq; intro i
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, Nat.sub_zero]
    by_cases hi6 : i < 6
    · have h16 : i < 16 := by omega
      have h32 : i < 32 := by omega
      have h64 : i < 64 := by omega
      have hm64 : (65535#64)[i] = true := by
        have hAll : ∀ k : Fin 6, (65535#64)[k.1]'(Nat.lt_trans k.2 (by decide)) = true := by decide
        exact hAll ⟨i, hi6⟩
      have hm32 : (63#32)[i] = true := by
        have hAll : ∀ k : Fin 6, (63#32)[k.1]'(Nat.lt_trans k.2 (by decide)) = true := by decide
        exact hAll ⟨i, hi6⟩
      have hm16 : (63#16)[i] = true := by
        have hAll : ∀ k : Fin 6, (63#16)[k.1]'(Nat.lt_trans k.2 (by decide)) = true := by decide
        exact hAll ⟨i, hi6⟩
      simp [h16, h32, h64, hm64, hm32, hm16]
    · have hm32 : (63#32).getLsbD i = false := by
        by_cases hi32 : i < 32
        · have hAll : ∀ k : Fin 32, 6 ≤ k.1 → (63#32).getLsbD k.1 = false := by decide
          exact hAll ⟨i, hi32⟩ (by dsimp only; omega)
        · exact BitVec.getLsbD_of_ge 63#32 i (by omega)
      have hm16 : (0x3f#16).getLsbD i = false := by
        by_cases hi16 : i < 16
        · have hAll : ∀ k : Fin 16, 6 ≤ k.1 → (0x3f#16).getLsbD k.1 = false := by decide
          exact hAll ⟨i, hi16⟩ (by dsimp only; omega)
        · exact BitVec.getLsbD_of_ge 0x3f#16 i (by omega)
      simp [hm32, hm16]
  rw [hGen h16, hSc16]
  apply BitVec.eq_of_toNat_eq; simp; omega

private theorem nf_b0_extract_lastIdx (lastIdx sc mapPages : Nat) (freeable : Bool)
    (hlast : lastIdx < 32) :
    BitVec.zeroExtend 64
      (BitVec.zeroExtend 32 (BitVec.truncate 8 (Pure.packMetaFlags lastIdx freeable sc mapPages)) &&& 31#32) =
      BitVec.ofNat 64 lastIdx := by
  have hL8 := packMetaFlags_lastIdx (sc := sc) (mapPages := mapPages) (freeable := freeable) hlast
  have hGen : ∀ (b : BitVec 8),
      BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b &&& 31#32) = BitVec.zeroExtend 64 (b &&& 0x1f#8) := by
    intro b; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_and]
  rw [hGen, hL8]
  apply BitVec.eq_of_toNat_eq; simp; omega

private theorem nf_b0_fullSlotMask (lastIdx : Nat) (hlast : lastIdx < 32) :
    (2#32 <<< BitVec.ofNat 32 lastIdx) - 1#32 = Pure.fullSlotMask32 lastIdx := by
  have hAll : ∀ l : Fin 32, (2#32 <<< BitVec.ofNat 32 l.1) - 1#32 = Pure.fullSlotMask32 l.1 := by decide
  exact hAll ⟨lastIdx, hlast⟩

private theorem nf_vacated_group_freeable_and_bounds {st0 : Pure.MallocngState} {gPos0 idx : Nat}
    (hvac : Pure.VacatedSlotState st0 gPos0 idx) :
    let g := st0.groups[gPos0]'hvac.1
    g.freeable = true ∧ g.availMask.toNat < 2 ^ (g.lastIdx + 1) ∧ g.freedMask.toNat < 2 ^ (g.lastIdx + 1) := by
  obtain ⟨hgPos, _, _, req, off, _, hinv⟩ := hvac
  let stw := Pure.withDummyUserAlloc st0 gPos0 idx req off
  have hLen : stw.groups.length = st0.groups.length := by simp [stw, Pure.withDummyUserAlloc, hgPos]
  have hgPos_w : gPos0 < stw.groups.length := hLen ▸ hgPos
  have hgw : Pure.GroupWf stw (stw.groups[gPos0]'hgPos_w) :=
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (List.getElem_mem hgPos_w)
  have hSelf : stw.groups[gPos0]'hgPos_w =
      { (st0.groups[gPos0]'hgPos) with
        slots := (st0.groups[gPos0]'hgPos).slots.set idx (.userAlloc st0.nextAllocId req off) } := by
    simp [stw, Pure.withDummyUserAlloc, hgPos]
  rw [hSelf] at hgw
  exact ⟨hgw.2.2.2.2.2.2.2.1,
    hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

private theorem nf_not_allfree_lastIdx_ne_zero {st0 : Pure.MallocngState} {gPos0 idx : Nat}
    (hvac : Pure.VacatedSlotState st0 gPos0 idx)
    (hNotFull : 1#32 <<< idx + ((st0.groups[gPos0]'hvac.1).freedMask ||| (st0.groups[gPos0]'hvac.1).availMask) ≠
      Pure.fullSlotMask32 (st0.groups[gPos0]'hvac.1).lastIdx) :
    (st0.groups[gPos0]'hvac.1).lastIdx ≠ 0 := by
  intro hL0
  let g := st0.groups[gPos0]'hvac.1
  have vrf := extract_vacatedRingFacts hvac
  obtain ⟨_, hAvLt, hFrLt⟩ := nf_vacated_group_freeable_and_bounds hvac
  have hIdx0 : idx = 0 := by have := vrf.hidx_le; omega
  have hZeroOf : ∀ (x : BitVec 32), x.toNat < 2 → x.getLsbD 0 = false → x = 0#32 := by
    intro x hLt2 hB0
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at hB0
    simp only [BitVec.toNat_ofNat]; omega
  have hAv0 : g.availMask = 0#32 :=
    hZeroOf g.availMask (by simpa [g, hL0] using hAvLt) (by simpa [g, hIdx0] using vrf.hav_false)
  have hFr0 : g.freedMask = 0#32 :=
    hZeroOf g.freedMask (by simpa [g, hL0] using hFrLt) (by simpa [g, hIdx0] using vrf.hfm_false)
  apply hNotFull
  change 1#32 <<< idx + (g.freedMask ||| g.availMask) = Pure.fullSlotMask32 g.lastIdx
  rw [hIdx0, hL0, hAv0, hFr0]; decide

set_option maxRecDepth 4096 in
/-- Entry block `B0 -> {B13 -> B14 | B1}` WP theorem for `nontrivial_free`. -/
private theorem nf_b0_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {physAvail slotsAvail : Nat} {st0 : Pure.MallocngState} {gPos0 idx : Nat}
    {a2 a3 a4 a5 : Val} {F : X86.SepProp}
    (hSym1 : envCtx.symAddr 1 = pl.atomAddr malloc_contextAtomId)
    (hSym2 : envCtx.symAddr 2 = pl.atomAddr malloc_size_classesAtomId)
    (hSym3 : envCtx.symAddr 3 = pl.atomAddr malloc_contextAtomId + 848#64)
    (hSym4 : envCtx.symAddr 4 = pl.atomAddr malloc_contextAtomId + 912#64)
    (hSym6 : envCtx.symAddr 6 = pl.atomAddr malloc_contextAtomId + 16#64)
    (hvac : Pure.VacatedSlotState st0 gPos0 idx) (hVa0 : X86VaBounds st0)
    (hRecAll : NfRecAll vg pl envCtx physAvail slotsAvail st0 gPos0 idx hvac) :
    let g := st0.groups[gPos0]'hvac.1
    (RODataAtomLoaded malloc_size_classesAtom pl ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st0 ∗
     sepList MetaSlot st0.groups ∗
     sepList (GroupAt x86VmResources vg) st0.groups ∗
     sepList (MetaAreaAt x86VmResources vg st0.secret) st0.metaAreas ∗
     FreeMetaRingSep st0.freeMetaRing ∗
     X86.brkOwn st0.brkStart st0.brkCur ∗
     SlabPool x86VmResources vg physAvail slotsAvail ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab
        (fun rets => |==> (nfPostStepStrong vg pl physAvail slotsAvail st0 gPos0 hvac.1 rets ∗ F))
        (fun rets => |==> (nfPostStepStrong vg pl physAvail slotsAvail st0 gPos0 hvac.1 rets ∗ F))
        onExit 0
        [.int .w64 g.metaAddr, .int .w64 (BitVec.ofNat 64 idx), a2, a3, a4, a5] := by
  intro g
  have vrf0 := extract_vacatedRingFacts hvac
  have hScLt64 : g.sc < 64 := by
    have hCases : g.sc < 48 ∨ g.sc = Pure.MMAP_SC := vrf0.hsc_cases
    rcases hCases with h48 | h63
    · omega
    · unfold Pure.MMAP_SC at h63; omega
  have hMetaSplit := sepList_extract MetaSlot st0.groups gPos0 hvac.1
  let fl := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
  have hMetaOpen : MetaSlot g =
      (X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 fl) ∗
       X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
       X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗
       X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
       X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗
       X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full g.groupAddr) := by
    unfold MetaSlot X86.ptsToU64 X86.ptsToU32
    have h24 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK = g.metaAddr + 24#64 := rfl
    have h28 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK = g.metaAddr + 28#64 := rfl
    have h32 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS = g.metaAddr + 32#64 := rfl
    rw [h24, h28, h32]; sep_perm
  rw [hMetaSplit, hMetaOpen]
  wp_erased_enter_l2
  repeat wp_erased_pure1
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 fl) ∗ _)) ?_
  refine nf_load_u64_lo8
    (by simp [envGet, List.getD, Option.getD_some, Val.as64]) ?_
  repeat wp_erased_pure1
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w32)
    (a := g.metaAddr + 28#64) (dq := .full) (bs := AsmCore.leBytes32 g.freedMask)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w32]
  repeat wp_erased_pure1
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w32)
    (a := g.metaAddr + 24#64) (dq := .full) (bs := AsmCore.leBytes32 g.availMask)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w32]
  repeat wp_erased_pure1
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 fl) ∗ _)) ?_
  refine nf_load_u64_lo16
    (by simp [envGet, List.getD, Option.getD_some, Val.as64]) ?_
  -- Repack `MetaSlot g` into `sepList MetaSlot st0.groups` before the 26 pure ops and terminator
  refine X86.Entails.trans (by
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (RODataAtomLoaded malloc_size_classesAtom pl ∗
           AllocCtx (pl.atomAddr malloc_contextAtomId) st0 ∗
           (((X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 fl) ∗
              X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
              X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗
              X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
              X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗
              X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full g.groupAddr) ∗
            sepList MetaSlot (st0.groups.take gPos0 ++ st0.groups.drop (gPos0 + 1))) ∗
           sepList (GroupAt x86VmResources vg) st0.groups ∗
           sepList (MetaAreaAt x86VmResources vg st0.secret) st0.metaAreas ∗
           FreeMetaRingSep st0.freeMetaRing ∗ X86.brkOwn st0.brkStart st0.brkCur ∗
           SlabPool x86VmResources vg physAvail slotsAvail ∗ F))) ?_
    rw [← hMetaOpen, ← hMetaSplit]
    exact X86.Entails.rfl :
    _ ⊢ (RODataAtomLoaded malloc_size_classesAtom pl ∗
         AllocCtx (pl.atomAddr malloc_contextAtomId) st0 ∗
         sepList MetaSlot st0.groups ∗
         sepList (GroupAt x86VmResources vg) st0.groups ∗
         sepList (MetaAreaAt x86VmResources vg st0.secret) st0.metaAreas ∗
         FreeMetaRingSep st0.freeMetaRing ∗ X86.brkOwn st0.brkStart st0.brkCur ∗
         SlabPool x86VmResources vg physAvail slotsAvail ∗ F)) ?_
  repeat wp_erased_pure1
  simp only [wpOps]
  have hB0Term : (nontrivial_freeCert.l2Fn.blocks[0]'(by decide)).term =
      Term.condBr 0 13 [7, 19, 48, 23, 32, 38, 3] 1 [7, 48, 23, 32] := by decide
  change _ ⊢ wpTerm x86V4Arch .erased envCtx 0 _ _ _ (nontrivial_freeCert.l2Fn.blocks[0]'(by decide)).term _
  rw [hB0Term, wpTerm_condBr_erased_eq]
  simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
    L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte, Val.asBool,
    BitVec.truncate, W.bits,
    show BitVec.setWidth 32 1#64 = 1#32 from rfl,
    show BitVec.setWidth 32 2#64 = 2#32 from rfl,
    show (6#16).toNat % 16 = 6 from rfl]
  have hSelfEq : 1#32 <<< ((BitVec.setWidth 32 (BitVec.ofNat 64 idx)).toNat % 32) = 1#32 <<< idx := by
    have hIdxLt : idx < 32 := by have := vrf0.hidx_le; have := vrf0.hlast32; omega
    have hAll : ∀ k : Fin 32,
        1#32 <<< ((BitVec.setWidth 32 (BitVec.ofNat 64 k.1)).toNat % 32) = 1#32 <<< k.1 := by decide
    exact hAll ⟨idx, hIdxLt⟩
  have hScEq : BitVec.zeroExtend 64
      (BitVec.setWidth 32
        (bvInsertBits 0 16 (BitVec.zeroExtend 64 (BitVec.setWidth 16 fl))
          (BitVec.zeroExtend 64 (BitVec.setWidth 16 fl >>> 6))) &&& 63#32) =
      BitVec.ofNat 64 g.sc :=
    nf_b0_extract_sc g.lastIdx g.sc g.mapPages g.freeable vrf0.hlast32 hScLt64
  have hLastEq : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (BitVec.setWidth 8 fl) &&& 31#32) =
      BitVec.ofNat 64 g.lastIdx :=
    nf_b0_extract_lastIdx g.lastIdx g.sc g.mapPages g.freeable vrf0.hlast32
  have hLastEq32 : BitVec.zeroExtend 32 (BitVec.setWidth 8 fl) &&& 31#32 = BitVec.ofNat 32 g.lastIdx := by
    have := congrArg (BitVec.setWidth 32) hLastEq
    simpa [fl] using this
  have hFullEq : (2#32 <<< ((BitVec.zeroExtend 32 (BitVec.setWidth 8 fl) &&& 31#32).toNat % 32)) - 1#32 =
      Pure.fullSlotMask32 g.lastIdx := by
    rw [hLastEq32]
    have hAll : ∀ l : Fin 32,
        (2#32 <<< ((BitVec.ofNat 32 l.1).toNat % 32)) - 1#32 = Pure.fullSlotMask32 l.1 := by decide
    exact hAll ⟨g.lastIdx, vrf0.hlast32⟩
  have hSumEq : BitVec.setWidth 32
      (BitVec.zeroExtend 64 (1#32 <<< idx) + BitVec.zeroExtend 64 (g.freedMask ||| g.availMask)) =
      1#32 <<< idx + (g.freedMask ||| g.availMask) := by bv_omega
  simp only [hSelfEq, hScEq, hLastEq, hFullEq, hSumEq]
  by_cases hall : 1#32 <<< idx + (g.freedMask ||| g.availMask) = Pure.fullSlotMask32 g.lastIdx
  · simp only [hall, beq_self_eq_true, ↓reduceIte]
    wp_erased_enter_l2; repeat wp_erased_pure1
    wp_erased_term
    simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte]
    have hFb : g.freeable = true := (nf_vacated_group_freeable_and_bounds hvac).1
    have hB13F : (BitVec.setWidth W.w32.bits (BitVec.zeroExtend 64 (BitVec.setWidth 8 fl)) &&& 32#32 == 0#32) =
        false := by
      dsimp only [fl]; rw [hFb]; exact nf_packMetaFlags_freeable_bit g.lastIdx g.sc g.mapPages
    simp only [BitVec.truncate, hB13F, Bool.false_eq_true, ↓reduceIte]
    exact nf_b14_allfree_wp hSym1 hSym2 hSym3 hSym4 hSym6 hvac hVa0 hall hRecAll
  · have hBeqF : (1#32 <<< idx + (g.freedMask ||| g.availMask) == Pure.fullSlotMask32 g.lastIdx) = false :=
      beq_false_of_ne hall
    simp only [hBeqF, Bool.false_eq_true, ↓reduceIte]
    have hLastNe0 : g.lastIdx ≠ 0 := nf_not_allfree_lastIdx_ne_zero hvac hall
    have hsc48 : g.sc < 48 := by
      rcases vrf0.hsc_cases with h48 | h63
      · exact h48
      · exfalso; exact hLastNe0 (vrf0.hmmap_shape h63).1
    have hStrideGe : Pure.sizeClassStride g.sc ≤ g.stride :=
      vrf0.hstride_ge hsc48 (Or.inl hLastNe0)
    have hDropRo :
        (RODataAtomLoaded malloc_size_classesAtom pl ∗
         AllocCtx (pl.atomAddr malloc_contextAtomId) st0 ∗
         sepList MetaSlot st0.groups ∗ sepList (GroupAt x86VmResources vg) st0.groups ∗
         sepList (MetaAreaAt x86VmResources vg st0.secret) st0.metaAreas ∗
         FreeMetaRingSep st0.freeMetaRing ∗ X86.brkOwn st0.brkStart st0.brkCur ∗
         SlabPool x86VmResources vg physAvail slotsAvail ∗ F) ⊢
        (AllocCtx (pl.atomAddr malloc_contextAtomId) st0 ∗
         sepList MetaSlot st0.groups ∗ sepList (GroupAt x86VmResources vg) st0.groups ∗
         sepList (MetaAreaAt x86VmResources vg st0.secret) st0.metaAreas ∗
         FreeMetaRingSep st0.freeMetaRing ∗ X86.brkOwn st0.brkStart st0.brkCur ∗
         SlabPool x86VmResources vg physAvail slotsAvail ∗ F) := X86.sepConj_elim_right _ _
    refine X86.Entails.trans hDropRo ?_
    refine X86.Entails.trans (nf_b1_enqueue_wp (cfg := cfg) (ab := ab) (onExit := onExit)
      hSym1 hvac hVa0 hsc48 hStrideGe hall) ?_
    exact ProofLib.V4.wpBlockTerm_mono x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab
      (fun _ => X86.bupd_intro _) (fun _ => X86.bupd_intro _) (fun _ _ h => h) _ _

private theorem nfCert_ccId : x86CertCallConvTable.lookup nontrivial_freeCert.ccId = some sysv6Ret2Cc := rfl

private theorem nfCert_stackNeed_eq : nontrivial_freeCert.stackNeed = 16 := by decide
private theorem nfCert_frameSize_eq : nontrivial_freeCert.frameSize = 8 := by decide
private theorem nfCert_no_allocas : nontrivial_freeCert.l2Fn.allocas = [] := by decide
private theorem nfCert_mach_len : nontrivial_freeCert.machCfg.blocks.length = 21 + 24 + 23 + 23 := by decide
private theorem nfCert_l1_len : nontrivial_freeCert.l1Fn.blocks.length = 21 + 24 + 23 + 23 := by decide
private theorem nfCert_no_callInd : nontrivial_freeCert.hasCallInd = false := by decide
private theorem nfCert_no_switches : nontrivial_freeCert.switchSites = [] := by decide
private theorem nfCert_atom_id : nontrivial_freeCert.atom.id = nontrivial_freeAtomId := by decide

private theorem nfCert_callees_mem :
    ∀ c ∈ nontrivial_freeCert.callees,
      c.symId = 5 ∧ c.ccId = ccSysv6Ret2 ∧ c.isGot = false ∧ c.isTail = false ∧
      c.target = .atom nontrivial_freeAtomId 0 ∧
      c.addend + ((c.nextOff : Int) - (c.relocOff : Int)) = 0 := by
  decide

private theorem nfCert_dataRefs_mem :
    ∀ d ∈ nontrivial_freeCert.dataRefs,
      d.isGot = false ∧
      ((d.symId = 1 ∧ d.target = .sym "__malloc_context" false ∧ d.effAddend = 0) ∨
       (d.symId = 2 ∧ d.target = .sym "__malloc_size_classes" false ∧ d.effAddend = 0) ∨
       (d.symId = 3 ∧ d.target = .sym "__malloc_context" false ∧ d.effAddend = 848) ∨
       (d.symId = 4 ∧ d.target = .sym "__malloc_context" false ∧ d.effAddend = 912) ∨
       (d.symId = 6 ∧ d.target = .sym "__malloc_context" false ∧ d.effAddend = 16)) := by
  decide

/-- Strong-induction worker proving `nontrivial_free` with strong postcondition `nfPostStrong`
    for any recursion depth `fuel ≥ 49 - min g.sc 48` and stack budget `sn ≥ nontrivialFreeStackNeed g.sc`. -/
private theorem nontrivial_free_strong_ind {runCfg : X86.RunCfg}
    {vg : VaGranularity} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {tls : Option (BitVec 64)}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hPl : MallocngX86Placement pl)
    (hCode : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hRodata : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hCtxDef : pl.isUndefWeakTarget (.sym "__malloc_context" false) = false)
    (hScDef : pl.isUndefWeakTarget (.sym "__malloc_size_classes" false) = false)
    (hNtfDef : pl.isUndefWeakTarget (.atom nontrivial_freeAtomId 0) = false) :
    ∀ (fuel : Nat) (physAvail slotsAvail sn : Nat)
      (st0 : Pure.MallocngState) (gPos0 idx : Nat) (hvac : Pure.VacatedSlotState st0 gPos0 idx),
      let g := st0.groups[gPos0]'hvac.1
      49 - min g.sc 48 ≤ fuel →
      nontrivialFreeStackNeed g.sc ≤ sn →
      FnSpecAt runCfg (pl.atomAddr nontrivial_freeAtomId) ctx
        { cc := sysv6Ret2Cc
          stackNeed := sn
          tls := tls
          spec :=
            { cc := ccSysv6Ret2
              pre := fun args =>
                match args with
                | [a0, a1, _, _, _, _] =>
                  match a0, a1 with
                  | .int .w64 aMeta, .int .w64 aIdx =>
                    ⌜aMeta = g.metaAddr ∧ aIdx = BitVec.ofNat 64 idx⌝ ∗
                    VacatedHeapInv x86VmResources vg pl physAvail slotsAvail st0 gPos0 idx
                  | _, _ => ⌜False⌝
                | _ => ⌜False⌝
              post := fun _ rets => nfPostStepStrong vg pl physAvail slotsAvail st0 gPos0 hvac.1 rets } } := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ st0 gPos0 idx hvac g hFuel
    omega
  | succ fuel' ih =>
    intro physAvail slotsAvail sn st0 gPos0 idx hvac g hFuel hSn
    have hSnGe16 : 16 ≤ sn := Nat.le_trans (nontrivialFreeStackNeed_ge16 g.sc) hSn
    let certS : X86AtomCert := { nontrivial_freeCert with stackNeed := sn }
    have hHdrS : checkX86AtomCertHeader certS .erased = true :=
      checkX86AtomCertHeader_mono_stackNeed nontrivial_freeCert_header_ok
        (by rw [nfCert_stackNeed_eq]; exact hSnGe16)
    have hS0 := checkX86AtomCertShard_mono_stackNeed (s := sn) nontrivial_freeCert_shard_0
    have hS1 := checkX86AtomCertShard_mono_stackNeed (s := sn) nontrivial_freeCert_shard_1
    have hS2 := checkX86AtomCertShard_mono_stackNeed (s := sn) nontrivial_freeCert_shard_2
    have hS3 := checkX86AtomCertShard_mono_stackNeed (s := sn) nontrivial_freeCert_shard_3
    have hBlocksS : ProofLib.V4.L1.L0L1BlocksOk (x86AtomCheckData certS .erased) certS.machCfg certS.l1Fn :=
      l0L1BlocksOk_of_4shards (cert := certS) (n0 := 21) (n1 := 24) (n2 := 23) (n3 := 23)
        nfCert_mach_len nfCert_l1_len hS0 hS1 hS2 hS3
    let envCtx : ProofLib.X86.V4.X86EnvCtx :=
      { symAddr := fun s =>
          if s = 1 then pl.atomAddr malloc_contextAtomId
          else if s = 2 then pl.atomAddr malloc_size_classesAtomId
          else if s = 3 then pl.atomAddr malloc_contextAtomId + 848#64
          else if s = 4 then pl.atomAddr malloc_contextAtomId + 912#64
          else if s = 5 then pl.atomAddr nontrivial_freeAtomId
          else if s = 6 then pl.atomAddr malloc_contextAtomId + 16#64
          else 0#64
        calls := fun s ccId sp =>
          s = 5 ∧ ccId = ccSysv6Ret2 ∧
          ∃ (st1 : Pure.MallocngState) (pPos' pidx : Nat) (hvac1 : Pure.VacatedSlotState st1 pPos' pidx),
            let pg1 := st1.groups[pPos']'hvac1.1
            g.sc < pg1.sc ∧ pg1.sc < 48 ∧
            sp = { cc := ccSysv6Ret2
                   pre := fun args =>
                     |==> (match args with
                       | .int .w64 aMeta :: .int .w64 aIdx :: _ =>
                         ⌜aMeta = pg1.metaAddr ∧ aIdx = BitVec.ofNat 64 pidx⌝ ∗
                         VacatedHeapInv x86VmResources vg pl physAvail slotsAvail st1 pPos' pidx
                       | _ => ⌜False⌝)
                   post := fun _ rets =>
                     nfPostStepStrong vg pl physAvail slotsAvail st1 pPos' hvac1.1 rets }
        callsInd := fun _ _ _ => False }
    let calleeStack : SymId → Nat := fun _ => sn - 16
    have hEnvOk : X86AtomEnvExtOk runCfg .erased tls ctx pl envCtx calleeStack certS :=
      { codeLoaded := hCode
        noExtern := hNoExt
        calleeAddrs := fun c hc => by
          obtain ⟨h1, _, _, _, h5, h6⟩ := nfCert_callees_mem c hc
          rw [h1, h5, h6]
          refine ⟨hNtfDef, ?_⟩
          simp [envCtx, X86.ObjLink.LinkPlacement.targetBase]
        calleeSound := fun c hc cc' sp hLk hCall => by
          obtain ⟨h1, h2, _, _, _, _⟩ := nfCert_callees_mem c hc
          rcases hCall with ⟨_, _, st1, pPos', pidx, hvac1, hScLt, hPsc48, rfl⟩
          rw [h2] at hLk
          have hCcEq : cc' = sysv6Ret2Cc := by
            have hL : x86CertCallConvTable.lookup ccSysv6Ret2 = some sysv6Ret2Cc := rfl
            rw [hL] at hLk; exact Option.some.inj hLk.symm
          subst hCcEq
          have hFuel1 : 49 - min (st1.groups[pPos']'hvac1.1).sc 48 ≤ fuel' := by omega
          have hSn1 : nontrivialFreeStackNeed (st1.groups[pPos']'hvac1.1).sc ≤ calleeStack c.symId := by
            dsimp only [calleeStack]
            have hStep := nontrivialFreeStackNeed_step hScLt hPsc48
            omega
          have hRec := ih physAvail slotsAvail (calleeStack c.symId) st1 pPos' pidx hvac1 hFuel1 hSn1
          rw [h1]; dsimp only [envCtx]
          have hW : FnSpecAt runCfg (pl.atomAddr nontrivial_freeAtomId) ctx
              { cc := sysv6Ret2Cc, stackNeed := calleeStack c.symId, tls := tls
                spec :=
                  { cc := ccSysv6Ret2
                    pre := fun args =>
                      match args with
                      | .int .w64 aMeta :: .int .w64 aIdx :: _ =>
                        ⌜aMeta = (st1.groups[pPos']'hvac1.1).metaAddr ∧ aIdx = BitVec.ofNat 64 pidx⌝ ∗
                        VacatedHeapInv x86VmResources vg pl physAvail slotsAvail st1 pPos' pidx
                      | _ => ⌜False⌝
                    post := fun _ rets =>
                      nfPostStepStrong vg pl physAvail slotsAvail st1 pPos' hvac1.1 rets } } := by
            intro rb retAddr cap hsp hdf hcap
            refine X86.Reaches.conseq ?_ (fun _ => X86.Entails.rfl) (hRec rb retAddr cap hsp hdf hcap)
            refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
              (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)))))
            simp [readCallConvArgs, sysv6Ret2Cc, mkX86Cc]
            exact X86.Entails.rfl
          exact FnSpecAt.bupd_pre hW
        calleeGotSlots := fun c hc hGot => by
          obtain ⟨_, _, hF, _, _, _⟩ := nfCert_callees_mem c hc
          rw [hF] at hGot; cases hGot
        calleeStacks := fun c hc => by
          obtain ⟨_, _, _, hT, _, _⟩ := nfCert_callees_mem c hc
          rw [hT]; dsimp only [calleeStack, certS]
          change sn - 16 + 8 + nontrivial_freeCert.frameSize ≤ sn
          rw [nfCert_frameSize_eq]; omega
        dataRefAddrs := fun d hd => by
          obtain ⟨_, hCases⟩ := nfCert_dataRefs_mem d hd
          rcases hCases with
            ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · rw [h1, h2, h3]; exact ⟨hCtxDef, by
              simp [envCtx, X86.ObjLink.LinkPlacement.targetBase, hPl.sym_malloc_context]⟩
          · rw [h1, h2, h3]; exact ⟨hScDef, by
              simp [envCtx, X86.ObjLink.LinkPlacement.targetBase, hPl.sym_size_classes]⟩
          · rw [h1, h2, h3]; exact ⟨hCtxDef, by
              simp [envCtx, X86.ObjLink.LinkPlacement.targetBase, hPl.sym_malloc_context]⟩
          · rw [h1, h2, h3]; exact ⟨hCtxDef, by
              simp [envCtx, X86.ObjLink.LinkPlacement.targetBase, hPl.sym_malloc_context]⟩
          · rw [h1, h2, h3]; exact ⟨hCtxDef, by
              simp [envCtx, X86.ObjLink.LinkPlacement.targetBase, hPl.sym_malloc_context]⟩
        dataRefGotSlots := fun d hd hGot => by
          obtain ⟨hF, _⟩ := nfCert_dataRefs_mem d hd
          rw [hF] at hGot; cases hGot
        callIndSound := fun hInd => by
          dsimp only [certS] at hInd; rw [nfCert_no_callInd] at hInd; cases hInd
        switchTables := fun sw hsw => by
          dsimp only [certS] at hsw; rw [nfCert_no_switches] at hsw; cases hsw }
    have hLower : ProofLib.X86.Program.X86LowerCert runCfg (pl.atomAddr nontrivial_freeAtomId) ctx envCtx
        sysv6Ret2Cc sn .erased tls certS.toMidFn := by
      have h := x86LowerCert_of_shards_ext (cert := certS) (lm := .erased) (tls := tls)
        nfCert_ccId hHdrS hBlocksS hEnvOk
      simpa [certS, nfCert_atom_id] using h
    refine FnSpec.of_wpFnTerm_ctx (fn := nontrivial_freeCert.l2Fn) (envCtx := envCtx) hLower ?_
    intro ab args _
    have hFalseElim : ∀ {Q : X86.SepProp}, (ctx ∗ ⌜False⌝) ⊢ Q := fun {Q} =>
      X86.Entails.trans (X86.sepConj_elim_right _ _)
        (X86.Entails.trans (by rw [X86.sepConj_emp]; exact X86.Entails.rfl : ⌜False⌝ ⊢ (⌜False⌝ ∗ X86.emp))
          (X86.pure_sepConj_elim_left fun hf => False.elim hf))
    dsimp only; rw [nfCert_no_allocas, ProofLib.Core.V5.midAllocaRes_nil]
    have hEmpEq : x86V4Arch.logic.emp = X86.emp := rfl
    simp only [hEmpEq, X86.sepConj_emp, X86.emp_sepConj]
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩
    · change (ctx ∗ ⌜False⌝) ⊢ _; exact hFalseElim
    · change (ctx ∗ ⌜False⌝) ⊢ _; exact hFalseElim
    · change (ctx ∗ ⌜False⌝) ⊢ _; exact hFalseElim
    · change (ctx ∗ ⌜False⌝) ⊢ _; exact hFalseElim
    · change (ctx ∗ ⌜False⌝) ⊢ _; exact hFalseElim
    · change (ctx ∗ ⌜False⌝) ⊢ _; exact hFalseElim
    · cases a0 with
      | int w0 v0 =>
        cases w0 with
        | w64 =>
          cases a1 with
          | int w1 v1 =>
            cases w1 with
            | w64 =>
              refine X86.Entails.trans (by sep_perm :
                (ctx ∗ (⌜v0 = g.metaAddr ∧ v1 = BitVec.ofNat 64 idx⌝ ∗
                  VacatedHeapInv x86VmResources vg pl physAvail slotsAvail st0 gPos0 idx)) ⊢
                (⌜v0 = g.metaAddr ∧ v1 = BitVec.ofNat 64 idx⌝ ∗
                  (ctx ∗ VacatedHeapInv x86VmResources vg pl physAvail slotsAvail st0 gPos0 idx))) ?_
              refine X86.pure_sepConj_elim_left fun ⟨hv0, hv1⟩ => ?_
              subst hv0; subst hv1
              unfold VacatedHeapInv
              refine X86.Entails.trans (by sep_perm :
                (ctx ∗ ⌜Pure.VacatedSlotState st0 gPos0 idx ∧ X86VaBounds st0⌝ ∗ _) ⊢
                (⌜Pure.VacatedSlotState st0 gPos0 idx ∧ X86VaBounds st0⌝ ∗ (ctx ∗ _))) ?_
              refine X86.pure_sepConj_elim_left fun ⟨_, hVa0⟩ => ?_
              have hRecAll : NfRecAll vg pl envCtx physAvail slotsAvail st0 gPos0 idx hvac := by
                intro st1 pPos' pidx hvac1 pg hScLt hPsc48
                exact ⟨rfl, rfl, st1, pPos', pidx, hvac1, hScLt, hPsc48, rfl⟩
              have hEntry : nontrivial_freeCert.l2Fn.entry = 0 := by decide
              unfold ProofLib.V4.wpFnTerm
              rw [hEntry]
              refine X86.Entails.trans (X86.sepConj_mono_left _ hRodata) ?_
              have hB0 := nf_b0_wp (cfg := mkCallCfg tls) (ab := ab)
                (onExit := fun o _ => runCfg.onExit o)
                (F := X86.emp) (a2 := a2) (a3 := a3) (a4 := a4) (a5 := a5)
                (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) hvac hVa0 hRecAll
              simp only [X86.sepConj_emp] at hB0
              exact X86.Entails.trans (by sep_perm) hB0
            | _ => change (ctx ∗ ⌜False⌝) ⊢ _; exact hFalseElim
          | _ => change (ctx ∗ ⌜False⌝) ⊢ _; exact hFalseElim
        | _ => change (ctx ∗ ⌜False⌝) ⊢ _; exact hFalseElim
      | _ => change (ctx ∗ ⌜False⌝) ⊢ _; exact hFalseElim
    · change (ctx ∗ ⌜False⌝) ⊢ _; exact hFalseElim

/-- Full ProofLib V5 proof of `nontrivial_free(g, i)` over arbitrary `pl : LinkPlacement`,
    directly matching `FreeImpl.nontrivialFreeOpenFnSpec` (with optional `tls` and any
    `stackNeed ≥ 784`). -/
public theorem nontrivial_free_open_fnSpecAt {runCfg : X86.RunCfg}
    {vg : VaGranularity} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {tls : Option (BitVec 64)}
    {physAvail slotsAvail stackNeed : Nat}
    {st1 : Pure.MallocngState} {gPos idx : Nat}
    (hgPos : gPos < st1.groups.length)
    (hSn : 784 ≤ stackNeed)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hPl : MallocngX86Placement pl)
    (hCode : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hRodata : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hCtxDef : pl.isUndefWeakTarget (.sym "__malloc_context" false) = false)
    (hScDef : pl.isUndefWeakTarget (.sym "__malloc_size_classes" false) = false)
    (hNtfDef : pl.isUndefWeakTarget (.atom nontrivial_freeAtomId 0) = false) :
    FnSpecAt runCfg (pl.atomAddr nontrivial_freeAtomId) ctx
      { nontrivialFreeOpenFnSpec vg pl physAvail slotsAvail st1 gPos idx
          (st1.groups[gPos]'hgPos).metaAddr stackNeed with tls := tls } := by
  intro rb retAddr cap hsp hdf hcap
  by_cases hvac : Pure.VacatedSlotState st1 gPos idx
  · have hSnG : nontrivialFreeStackNeed (st1.groups[gPos]'hvac.1).sc ≤ stackNeed :=
      Nat.le_trans (nontrivialFreeStackNeed_le _) hSn
    have hCore := nontrivial_free_strong_ind (vg := vg) (tls := tls) hNoExt hPl hCode hRodata
      hCtxDef hScDef hNtfDef (49 - min (st1.groups[gPos]'hvac.1).sc 48)
      physAvail slotsAvail stackNeed st1 gPos idx hvac (Nat.le_refl _) hSnG
    refine X86.Reaches.conseq ?_ ?_ (hCore rb retAddr cap hsp hdf hcap)
    · refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)))))
      simp [nontrivialFreeOpenFnSpec, readCallConvArgs, sysv6Ret2Cc, mkX86Cc]
      exact X86.Entails.rfl
    · intro pc'
      refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' => ?_)
      refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ ?_)))
      rw [nfPost_eq]
      dsimp only [nontrivialFreeOpenFnSpec]
      exact nfPostStepStrong_to_nfPost vg pl physAvail slotsAvail st1 gPos hvac.1 _
  · refine X86.Reaches.conseq ?_ (fun _ => X86.Entails.rfl)
      (X86.Reaches.pure_left (φ := Pure.VacatedSlotState st1 gPos idx ∧ X86VaBounds st1)
        (P := X86.emp) fun ⟨hv, _⟩ => False.elim (hvac hv))
    refine X86.Entails.trans (X86.sepConj_elim_right _ _)
      (X86.Entails.trans (X86.sepConj_elim_right _ _)
        (X86.Entails.trans (X86.sepConj_elim_right _ _)
          (X86.Entails.trans (X86.sepConj_elim_right _ _)
            (X86.Entails.trans (X86.sepConj_elim_right _ _)
              (X86.Entails.trans (X86.sepConj_elim_right _ _) ?_)))))
    simp only [nontrivialFreeOpenFnSpec, readCallConvArgs, sysv6Ret2Cc, mkX86Cc, VacatedHeapInv]
    refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
    refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
    rw [X86.sepConj_emp]; exact X86.Entails.rfl

/-! ## 7. Open-Step `nontrivial_free` & `HeapP`-Parameterized `__libc_free` Contracts -/

/-- Open-step ProofLib V5 proof of `nontrivial_free(g, i)` over arbitrary `pl : LinkPlacement`,
    exporting `NontrivialFreeCallPost` and exact `unmapPages * 4096` return length (`stackNeed ≥ 784`). -/
public theorem nontrivial_free_open_step_fnSpecAt {runCfg : X86.RunCfg}
    {vg : VaGranularity} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {tls : Option (BitVec 64)}
    {physAvail slotsAvail stackNeed : Nat}
    {st1 : Pure.MallocngState} {gPos idx : Nat}
    (hgPos : gPos < st1.groups.length)
    (hSn : 784 ≤ stackNeed)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hPl : MallocngX86Placement pl)
    (hCode : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hRodata : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hCtxDef : pl.isUndefWeakTarget (.sym "__malloc_context" false) = false)
    (hScDef : pl.isUndefWeakTarget (.sym "__malloc_size_classes" false) = false)
    (hNtfDef : pl.isUndefWeakTarget (.atom nontrivial_freeAtomId 0) = false) :
    FnSpecAt runCfg (pl.atomAddr nontrivial_freeAtomId) ctx
      { nontrivialFreeOpenStepFnSpec vg pl physAvail slotsAvail st1 gPos idx hgPos
          (st1.groups[gPos]'hgPos).metaAddr stackNeed with tls := tls } := by
  intro rb retAddr cap hsp hdf hcap
  by_cases hvac : Pure.VacatedSlotState st1 gPos idx
  · have hSnG : nontrivialFreeStackNeed (st1.groups[gPos]'hvac.1).sc ≤ stackNeed :=
      Nat.le_trans (nontrivialFreeStackNeed_le _) hSn
    have hCore := nontrivial_free_strong_ind (vg := vg) (tls := tls) hNoExt hPl hCode hRodata
      hCtxDef hScDef hNtfDef (49 - min (st1.groups[gPos]'hvac.1).sc 48)
      physAvail slotsAvail stackNeed st1 gPos idx hvac (Nat.le_refl _) hSnG
    refine X86.Reaches.conseq ?_ ?_ (hCore rb retAddr cap hsp hdf hcap)
    · refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)))))
      simp [nontrivialFreeOpenStepFnSpec, nontrivialFreeGenFnSpec, readCallConvArgs, sysv6Ret2Cc, mkX86Cc]
      exact X86.Entails.rfl
    · intro pc'
      refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' => ?_)
      refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ ?_)))
      change nfPostStepStrong vg pl physAvail slotsAvail st1 gPos hvac.1 (readCallConvRets sysv6Ret2Cc rb') ⊢
        nfPostStep vg pl physAvail slotsAvail st1 gPos hgPos (readCallConvRets sysv6Ret2Cc rb')
      exact nfPostStepStrong_to_nfPostStep vg pl physAvail slotsAvail st1 gPos hvac.1 _
  · refine X86.Reaches.conseq ?_ (fun _ => X86.Entails.rfl)
      (X86.Reaches.pure_left (φ := Pure.VacatedSlotState st1 gPos idx ∧ X86VaBounds st1)
        (P := X86.emp) fun ⟨hv, _⟩ => False.elim (hvac hv))
    refine X86.Entails.trans (X86.sepConj_elim_right _ _)
      (X86.Entails.trans (X86.sepConj_elim_right _ _)
        (X86.Entails.trans (X86.sepConj_elim_right _ _)
          (X86.Entails.trans (X86.sepConj_elim_right _ _)
            (X86.Entails.trans (X86.sepConj_elim_right _ _)
              (X86.Entails.trans (X86.sepConj_elim_right _ _) ?_)))))
    simp only [nontrivialFreeOpenStepFnSpec, nontrivialFreeGenFnSpec, readCallConvArgs, sysv6Ret2Cc,
      mkX86Cc, VacatedHeapInv]
    refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
    refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
    rw [X86.sepConj_emp]; exact X86.Entails.rfl

/-- Closed open-step proof of `__libc_free(p)` composing `libc_free_open_step_fnSpecAt` with
    `nontrivial_free_open_step_fnSpecAt` (zero open `nontrivial_free` assumption): exposes
    `FreeBlockOpenPost` and full `unmapPages` physical + VA-slot refunds. -/
public theorem libc_free_closed_open_step_fnSpecAt {runCfg : X86.RunCfg}
    {vg : VaGranularity} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {tp : BitVec 64} {physAvail slotsAvail calleeStack : Nat}
    {st : Pure.MallocngState}
    {gPos idx aid req offUnits : Nat} (hgPos : gPos < st.groups.length)
    (hSn : 784 ≤ calleeStack)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hPl : MallocngX86Placement pl)
    (hCodeLf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hCodeNf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hRodata : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hMt : ctx ⊢ X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hCtxDef : pl.isUndefWeakTarget (.sym "__malloc_context" false) = false)
    (hScDef : pl.isUndefWeakTarget (.sym "__malloc_size_classes" false) = false)
    (hLibcDef : pl.isUndefWeakTarget (.sym "__libc" false) = false)
    (hLockDataDef : pl.isUndefWeakTarget (.sym "__malloc_lock" false) = false)
    (hNtfDef : pl.isUndefWeakTarget (.atom nontrivial_freeAtomId 0) = false)
    (hUnlockDef : pl.isUndefWeakTarget (.sym "__unlock" false) = false)
    (hErrnoDef : pl.isUndefWeakTarget (.sym "___errno_location" false) = false)
    (hMunmapDef : pl.isUndefWeakTarget (.sym "munmap" false) = false)
    (hLockFnDef : pl.isUndefWeakTarget (.sym "__lock" false) = false)
    (hUnlock :
      FnSpecAt runCfg (pl.symAddr "__unlock") ctx
        { unlockNoopFnSpec (pl.atomAddr malloc_lockAtomId) calleeStack with tls := some tp })
    (hErrno :
      FnSpecAt runCfg (pl.symAddr "___errno_location") ctx
        { errnoLocationFnSpec tp with stackNeed := calleeStack, tls := some tp })
    (hMunmap : ∀ (addr : BitVec 64) (len : Nat) (Preg : X86.SepProp),
      X86.MunmapRegion Preg addr (AsmCore.pageAlignUp len) len →
      FnSpecAt runCfg (pl.symAddr "munmap") ctx
        { munmapVmaExactFnSpecAt vg addr len Preg len with stackNeed := calleeStack, tls := some tp }) :
    FnSpecAt runCfg (pl.atomAddr libc_freeAtomId) ctx
      (libcFreeOpenStepFnSpec vg pl tp physAvail slotsAvail st gPos idx aid req offUnits hgPos
        (calleeStack + 48)) := by
  let st1 := Pure.vacateSlotState st gPos idx (vacatedHdr3 offUnits)
  have hSt1Groups : st1.groups = st.groups.set gPos
      { (st.groups[gPos]'hgPos) with slots := (st.groups[gPos]'hgPos).slots.set idx (.free (some (vacatedHdr3 offUnits))) } := by
    dsimp only [st1, Pure.vacateSlotState]; rw [List.getElem?_eq_getElem hgPos]
  have hgPos1 : gPos < st1.groups.length := by rw [hSt1Groups, List.length_set]; exact hgPos
  have hMetaEq : (st1.groups[gPos]'hgPos1).metaAddr = (st.groups[gPos]'hgPos).metaAddr := by
    simp only [hSt1Groups, List.getElem_set_self]
  have hNtf := nontrivial_free_open_step_fnSpecAt (runCfg := runCfg) (vg := vg) (pl := pl)
    (ctx := ctx) (tls := some tp) (physAvail := physAvail) (slotsAvail := slotsAvail)
    (stackNeed := calleeStack) (st1 := st1) (gPos := gPos) (idx := idx) hgPos1 hSn
    hNoExt hPl hCodeNf hRodata hCtxDef hScDef hNtfDef
  rw [hMetaEq] at hNtf
  exact libc_free_open_step_fnSpecAt hgPos hNoExt hPl hCodeLf hRodata hMt
    hCtxDef hScDef hLibcDef hLockDataDef hNtfDef hUnlockDef hErrnoDef hMunmapDef hLockFnDef
    hNtf hUnlock hErrno hMunmap

private theorem nf_reaches_fnSpec_false {runCfg : X86.RunCfg} {pc : BitVec 64}
    {A B C D E F : X86.SepProp} {Q : BitVec 64 → X86.SepProp} :
    X86.Reaches runCfg pc (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ ⌜False⌝) Q := by
  refine X86.Reaches.mono_pre (P' := ⌜False⌝ ∗ (A ∗ B ∗ C ∗ D ∗ E ∗ F)) (by sep_perm) ?_
  exact X86.Reaches.pure_left False.elim

private theorem nf_bupd_strip4_frame {A B C D E F R : X86.SepProp}
    (h : (E ∗ F) ⊢ |==> R) :
    ((A ∗ B ∗ C ∗ D ∗ E) ∗ F) ⊢ |==> (A ∗ B ∗ C ∗ D ∗ R) := by
  refine X86.Entails.trans (by sep_perm : ((A ∗ B ∗ C ∗ D ∗ E) ∗ F) ⊢ ((E ∗ F) ∗ (A ∗ B ∗ C ∗ D))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ h) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono (by sep_perm))

private theorem nf_fnSpecAt_drop_tls {runCfg : X86.RunCfg} {addr : BitVec 64}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {tp : BitVec 64} {s : FnSpec}
    (hTls : ctx ⊢ tlsRes (some tp))
    (h : FnSpecAt runCfg addr ctx { s with tls := some tp }) :
    FnSpecAt runCfg addr ctx { s with tls := none } := by
  intro rb retAddr cap hsp hdf hcap
  have h1 := h rb retAddr cap hsp hdf hcap
  refine X86.Reaches.conseq ?_ (fun _ => X86.Entails.rfl) h1
  dsimp only [tlsRes]
  rw [X86.emp_sepConj]
  refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup ctx))) ?_
  refine X86.Entails.trans (by sep_perm :
    ((ctx ∗ ctx) ∗ _) ⊢ (ctx ∗ (ctx ∗ _))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ hTls) ?_
  dsimp only [tlsRes]
  sep_perm

/-- `HeapP`-parameterized `__libc_free(ptr)` (`ptr ≠ 0`, explicit `tls := some tp`) over arbitrary
    `vg : VaGranularity` and `P, Q : HeapStatePred`, delivering exact `FreeBlockOpenPost` and full
    `unmapPages` physical + VA-slot refunds into `(physExtra, slotsExtra)`. -/
public theorem libc_free_heapP_tls_fnSpecAt {runCfg : X86.RunCfg}
    {ghost : X86.GhostNatMapOps} {vg : VaGranularity} {P Q : HeapStatePred}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {tp : BitVec 64} {γ : ghost.GName}
    {ptr : BitVec 64} {req physAvail slotsAvail calleeStack : Nat}
    (hSn : 784 ≤ calleeStack)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hPl : MallocngX86Placement pl)
    (hCodeLf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hCodeNf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hRodata : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hMt : ctx ⊢ X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hCtxDef : pl.isUndefWeakTarget (.sym "__malloc_context" false) = false)
    (hScDef : pl.isUndefWeakTarget (.sym "__malloc_size_classes" false) = false)
    (hLibcDef : pl.isUndefWeakTarget (.sym "__libc" false) = false)
    (hLockDataDef : pl.isUndefWeakTarget (.sym "__malloc_lock" false) = false)
    (hNtfDef : pl.isUndefWeakTarget (.atom nontrivial_freeAtomId 0) = false)
    (hUnlockDef : pl.isUndefWeakTarget (.sym "__unlock" false) = false)
    (hErrnoDef : pl.isUndefWeakTarget (.sym "___errno_location" false) = false)
    (hMunmapDef : pl.isUndefWeakTarget (.sym "munmap" false) = false)
    (hLockFnDef : pl.isUndefWeakTarget (.sym "__lock" false) = false)
    (hUnlock :
      FnSpecAt runCfg (pl.symAddr "__unlock") ctx
        { unlockNoopFnSpec (pl.atomAddr malloc_lockAtomId) calleeStack with tls := some tp })
    (hErrno :
      FnSpecAt runCfg (pl.symAddr "___errno_location") ctx
        { errnoLocationFnSpec tp with stackNeed := calleeStack, tls := some tp })
    (hMunmap : ∀ (addr : BitVec 64) (len : Nat) (Preg : X86.SepProp),
      X86.MunmapRegion Preg addr (AsmCore.pageAlignUp len) len →
      FnSpecAt runCfg (pl.symAddr "munmap") ctx
        { munmapVmaExactFnSpecAt vg addr len Preg len with stackNeed := calleeStack, tls := some tp })
    (hfree : ∀ (st st2 : Pure.MallocngState) (pe se gPos idx allocId off unmapPages : Nat)
      (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off →
      ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * off) →
      FreeBlockOpenPost st gPos idx allocId req off st2 unmapPages →
      Q st2 (physAvail + Pure.freePhysRefund req)
        (pe + (unmapPages * 4096 - Pure.freePhysRefund req))
        slotsAvail
        (se + if 0 < unmapPages then AtomSep.vmaTokenSlotCost vg (unmapPages * 4096) else 0)) :
    FnSpecAt runCfg (pl.atomAddr libc_freeAtomId) ctx
      { freeStepFnSpec
          (MallocngX86HeapPAt ghost vg P pl tp γ)
          (MallocngX86HeapPAt ghost vg Q pl tp γ)
          (freeBlockTok ghost γ) ptr req physAvail slotsAvail (calleeStack + 48) with
        tls := some tp } := by
  intro rb retAddr cap hsp hdf hcap
  dsimp only [freeStepFnSpec]
  cases hArgs : readCallConvArgs sysv6Cc rb with
  | nil => exact nf_reaches_fnSpec_false
  | cons a0 rest =>
    cases a0 with
    | int w0 p =>
      cases w0 with
      | w64 =>
        dsimp only [freeBlockTok, MallocngX86HeapPAt]
        refine X86.Reaches.mono_pre (by sep_perm :
          _ ⊢ (⌜p = ptr ∧ ptr ≠ 0#64⌝ ∗
               (∃ₛ aid info,
                 ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
                   ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
                   info.ptr = ptr ∧ info.reqSize = req⌝ ∗
                 ghost.frag γ aid .full (Pure.encodeBlockInfo info)) ∗
               (∃ₛ st pe se ret,
                 ⌜P st physAvail pe slotsAvail se⌝ ∗
                 ghost.auth γ st.allocTable ∗
                 sepList (fun k => ghost.frag γ k .full []) ret ∗
                 MallocngHeapInv x86VmResources vg pl (physAvail + pe) (slotsAvail + se) st ∗
                 AllocatorExtraInv (physAvail + pe) st ∗ ErrnoOwn tp) ∗
               (X86.ptsToUninit ptr req ∗
                ctx ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗
                X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
                X86.stackBytes (rb.readReg64 .rsp) cap))) ?_
        refine X86.Reaches.pure_left fun ⟨hpEq, hPtrNe0⟩ => ?_
        rw [X86.sepExists_sepConj_left]
        refine X86.Reaches.exists_left fun aid => ?_
        rw [X86.sepExists_sepConj_left]
        refine X86.Reaches.exists_left fun info => ?_
        rw [X86.sepConj_assoc]
        refine X86.Reaches.pure_left fun ⟨_, _, _, h64, hInfoPtr, hInfoReq⟩ => ?_
        refine X86.Reaches.mono_pre (by sep_perm :
          _ ⊢ ((∃ₛ st pe se ret,
                 ⌜P st physAvail pe slotsAvail se⌝ ∗
                 ghost.auth γ st.allocTable ∗
                 sepList (fun k => ghost.frag γ k .full []) ret ∗
                 MallocngHeapInv x86VmResources vg pl (physAvail + pe) (slotsAvail + se) st ∗
                 AllocatorExtraInv (physAvail + pe) st ∗ ErrnoOwn tp) ∗
               (ghost.frag γ aid .full (Pure.encodeBlockInfo info) ∗
                X86.ptsToUninit ptr req ∗
                ctx ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗
                X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
                X86.stackBytes (rb.readReg64 .rsp) cap))) ?_
        rw [X86.sepExists_sepConj_left]
        refine X86.Reaches.exists_left fun st => ?_
        rw [X86.sepExists_sepConj_left]
        refine X86.Reaches.exists_left fun pe => ?_
        rw [X86.sepExists_sepConj_left]
        refine X86.Reaches.exists_left fun se => ?_
        rw [X86.sepExists_sepConj_left]
        refine X86.Reaches.exists_left fun ret => ?_
        rw [X86.sepConj_assoc]
        refine X86.Reaches.pure_left fun hP => ?_
        have hInvOpen : MallocngHeapInv x86VmResources vg pl (physAvail + pe) (slotsAvail + se) st ⊢
            (⌜Pure.MallocngStateInv st ∧ X86VaBounds st⌝ ∗
             MallocngHeapInv x86VmResources vg pl (physAvail + pe) (slotsAvail + se) st) := by
          unfold MallocngHeapInv
          refine X86.pure_sepConj_elim_left fun h =>
            X86.pure_sepConj_intro_left h (X86.pure_sepConj_intro_left h X86.Entails.rfl)
        have hExtraOpen : AllocatorExtraInv (physAvail + pe) st ⊢
            (⌜4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
                (physAvail + pe) ≤ X86_MAX_HEAP_PHYS_INIT⌝ ∗
             AllocatorExtraInv (physAvail + pe) st) := by
          unfold AllocatorExtraInv
          refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_comm _ _)) ?_
          refine X86.pure_sepConj_elim_left fun ⟨h1, h2, h3⟩ =>
            X86.pure_sepConj_intro_left h1
              (X86.Entails.trans (X86.pure_sepConj_intro_left ⟨h1, h2, h3⟩ X86.Entails.rfl)
                (X86.Entails.of_eq (X86.sepConj_comm _ _)))
        have hLk : (ghost.auth γ st.allocTable ∗ ghost.frag γ aid .full (Pure.encodeBlockInfo info)) ⊢
            (⌜st.allocTable aid = some (Pure.encodeBlockInfo info)⌝ ∗
             ghost.auth γ st.allocTable ∗ ghost.frag γ aid .full (Pure.encodeBlockInfo info)) := by
          have h := X86.extract_pers (ghost.lookup (γ := γ) (m := st.allocTable) (k := aid)
            (dq := .full) (bs := Pure.encodeBlockInfo info))
          exact X86.Entails.trans h (by sep_perm)
        refine X86.Reaches.mono_pre (P' :=
          ⌜Pure.MallocngStateInv st ∧ X86VaBounds st⌝ ∗
          ⌜4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
            (physAvail + pe) ≤ X86_MAX_HEAP_PHYS_INIT⌝ ∗
          ⌜st.allocTable aid = some (Pure.encodeBlockInfo info)⌝ ∗
          (ctx ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗
           X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
           X86.stackBytes (rb.readReg64 .rsp) cap ∗
           X86.ptsToUninit p req ∗
           MallocngHeapInv x86VmResources vg pl (physAvail + pe) (slotsAvail + se) st ∗
           ErrnoOwn tp) ∗
          (ghost.auth γ st.allocTable ∗
           ghost.frag γ aid .full (Pure.encodeBlockInfo info) ∗
           sepList (fun k => ghost.frag γ k .full []) ret ∗
           AllocatorExtraInv (physAvail + pe) st)) ?_ ?_
        · rw [hpEq]
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ (MallocngHeapInv x86VmResources vg pl (physAvail + pe) (slotsAvail + se) st ∗
                 AllocatorExtraInv (physAvail + pe) st ∗
                 (ghost.auth γ st.allocTable ∗ ghost.frag γ aid .full (Pure.encodeBlockInfo info)) ∗
                 (sepList (fun k => ghost.frag γ k .full []) ret ∗ ErrnoOwn tp ∗
                  X86.ptsToUninit ptr req ∗
                  ctx ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗
                  X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
                  X86.stackBytes (rb.readReg64 .rsp) cap))) ?_
          refine X86.Entails.trans (X86.sepConj_mono hInvOpen
            (X86.sepConj_mono hExtraOpen (X86.sepConj_mono_left _ hLk))) ?_
          sep_perm
        refine X86.Reaches.pure_left fun ⟨hInv, _⟩ =>
          X86.Reaches.pure_left fun hCap0 =>
          X86.Reaches.pure_left fun hTbl => ?_
        have hPtrPos : 0 < ptr.toNat := Classical.byContradiction fun h0 =>
          hPtrNe0 (BitVec.eq_of_toNat_eq (by change ptr.toNat = (0#64).toNat; simp; omega))
        have hReqLt64 : info.reqSize < 2 ^ 64 := by omega
        obtain ⟨gPos, idx, hgPos, hidx, offUnits, _, hSl, hInfoPtrEq, _⟩ :=
          Pure.lookupUserAlloc hInv hReqLt64 hTbl
        rw [hInfoReq] at hSl
        have hPtrEq : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits) := by
          rw [← hInfoPtr, hInfoPtrEq]; rfl
        have hPEq : p = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits) := by
          rw [hpEq]; exact hPtrEq
        have hFree := libc_free_closed_open_step_fnSpecAt (runCfg := runCfg) (vg := vg) (pl := pl)
          (ctx := ctx) (tp := tp) (physAvail := physAvail + pe) (slotsAvail := slotsAvail + se)
          (calleeStack := calleeStack) (st := st) (gPos := gPos) (idx := idx)
          (aid := aid) (req := req) (offUnits := offUnits) hgPos hSn hNoExt hPl
          hCodeLf hCodeNf hRodata hMt hCtxDef hScDef hLibcDef hLockDataDef hNtfDef
          hUnlockDef hErrnoDef hMunmapDef hLockFnDef hUnlock hErrno hMunmap
        have hCall := X86.Reaches.frame
          (ghost.auth γ st.allocTable ∗
           ghost.frag γ aid .full (Pure.encodeBlockInfo info) ∗
           sepList (fun k => ghost.frag γ k .full []) ret ∗
           AllocatorExtraInv (physAvail + pe) st)
          (hFree rb retAddr cap hsp hdf hcap)
        refine X86.Reaches.bupd_post (X86.Reaches.conseq ?_ (fun pc' => ?_) hCall)
        · dsimp only [libcFreeOpenStepFnSpec]
          rw [hArgs]
          refine X86.sepConj_mono_left _ ?_
          refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)))))
          exact X86.pure_sepConj_intro_left ⟨hPEq, hidx, hSl⟩ X86.Entails.rfl
        · dsimp only [libcFreeOpenStepFnSpec]
          rw [X86.sepConj_comm _ (ghost.auth _ _ ∗ _), ← X86.sepConj_assoc,
              X86.sepConj_comm _ (⌜pc' = retAddr⌝), X86.sepConj_assoc]
          refine X86.Entails.trans ?_ (X86.bupd_frame_l _ _)
          refine X86.sepConj_mono_right _ ?_
          rw [X86.sepConj_comm _ (∃ₛ rb', _), X86.sepExists_sepConj_left]
          refine X86.sepExists_elim fun rb' => ?_
          refine X86.Entails.trans ?_ (X86.bupd_mono (X86.sepExists_intro _ rb'))
          refine nf_bupd_strip4_frame ?_
          rw [X86.sepExists_sepConj_left]
          refine X86.sepExists_elim fun st2 => ?_
          rw [X86.sepExists_sepConj_left]
          refine X86.sepExists_elim fun unmapPages => ?_
          rw [X86.sepConj_assoc]
          refine X86.pure_sepConj_elim_left fun ⟨hPost, _, hMa', hAv', hAvBrk', hBrk'⟩ => ?_
          have hCapVg : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
              physAvail + pe ≤ maxHeapPhysInit vg := by
            rw [maxHeapPhysInit_eq]; omega
          have hQ := hfree st st2 pe se gPos idx aid offUnits unmapPages hgPos hidx
            hInv hCapVg hP hSl hPtrEq hPost
          have hRefLe : Pure.freePhysRefund req ≤ unmapPages * 4096 := hPost.mmap_and_refund.2
          let pe' := pe + (unmapPages * 4096 - Pure.freePhysRefund req)
          let se' := se + if 0 < unmapPages then AtomSep.vmaTokenSlotCost vg (unmapPages * 4096) else 0
          have hPhysEq : physAvail + pe + unmapPages * 4096 =
              physAvail + Pure.freePhysRefund req + pe' := by dsimp only [pe']; omega
          have hSlotsEq : slotsAvail + se +
              (if 0 < unmapPages then AtomSep.vmaTokenSlotCost vg (unmapPages * 4096) else 0) =
              slotsAvail + se' := by dsimp only [se']; omega
          have hExtra' : AllocatorExtraInv (physAvail + pe) st ⊢
              AllocatorExtraInv (physAvail + Pure.freePhysRefund req + pe') st2 := by
            unfold AllocatorExtraInv
            rw [hAv', hAvBrk', hMa', hBrk']
            have hSum := hPost.phys_sum
            refine X86.sepConj_mono_right _ (X86.pure_elim fun ⟨h1, h2, h3⟩ =>
              X86.pure_intro ⟨by omega, h2, h3⟩)
          rw [hPhysEq, hSlotsEq]
          have hUpd := ghost.update (γ := γ) (m := st.allocTable) (k := aid)
            (Pure.encodeBlockInfo info) []
          rw [← hPost.allocTable_eq] at hUpd
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ ((ghost.auth γ st.allocTable ∗
                  ghost.frag γ aid .full (Pure.encodeBlockInfo info)) ∗
                 (AllocatorExtraInv (physAvail + pe) st ∗
                  sepList (fun k => ghost.frag γ k .full []) ret ∗
                  MallocngHeapInv x86VmResources vg pl
                    (physAvail + Pure.freePhysRefund req + pe') (slotsAvail + se') st2 ∗
                  ErrnoOwn tp))) ?_
          refine X86.Entails.trans
            (X86.sepConj_mono hUpd (X86.sepConj_mono_left _ hExtra')) ?_
          refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ st2)
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ pe')
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ se')
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ (aid :: ret))
          refine X86.pure_sepConj_intro_left hQ ?_
          dsimp only [sepList]
          sep_perm
      | w8 | w16 | w32 => exact nf_reaches_fnSpec_false
    | _ => exact nf_reaches_fnSpec_false

/-- `HeapP`-parameterized `__libc_free(ptr)` (`ptr ≠ 0`, `tls := none` via `hTls : ctx ⊢ tlsRes (some tp)`)
    over arbitrary `vg : VaGranularity` and `P, Q : HeapStatePred`, delivering exact
    `FreeBlockOpenPost` and full `unmapPages` physical + VA-slot refunds. -/
public theorem libc_free_heapP_fnSpecAt {runCfg : X86.RunCfg}
    {ghost : X86.GhostNatMapOps} {vg : VaGranularity} {P Q : HeapStatePred}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {tp : BitVec 64} {γ : ghost.GName}
    {ptr : BitVec 64} {req physAvail slotsAvail calleeStack : Nat}
    (hSn : 784 ≤ calleeStack)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hPl : MallocngX86Placement pl)
    (hTls : ctx ⊢ tlsRes (some tp))
    (hCodeLf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hCodeNf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hRodata : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hMt : ctx ⊢ X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hCtxDef : pl.isUndefWeakTarget (.sym "__malloc_context" false) = false)
    (hScDef : pl.isUndefWeakTarget (.sym "__malloc_size_classes" false) = false)
    (hLibcDef : pl.isUndefWeakTarget (.sym "__libc" false) = false)
    (hLockDataDef : pl.isUndefWeakTarget (.sym "__malloc_lock" false) = false)
    (hNtfDef : pl.isUndefWeakTarget (.atom nontrivial_freeAtomId 0) = false)
    (hUnlockDef : pl.isUndefWeakTarget (.sym "__unlock" false) = false)
    (hErrnoDef : pl.isUndefWeakTarget (.sym "___errno_location" false) = false)
    (hMunmapDef : pl.isUndefWeakTarget (.sym "munmap" false) = false)
    (hLockFnDef : pl.isUndefWeakTarget (.sym "__lock" false) = false)
    (hUnlock :
      FnSpecAt runCfg (pl.symAddr "__unlock") ctx
        { unlockNoopFnSpec (pl.atomAddr malloc_lockAtomId) calleeStack with tls := some tp })
    (hErrno :
      FnSpecAt runCfg (pl.symAddr "___errno_location") ctx
        { errnoLocationFnSpec tp with stackNeed := calleeStack, tls := some tp })
    (hMunmap : ∀ (addr : BitVec 64) (len : Nat) (Preg : X86.SepProp),
      X86.MunmapRegion Preg addr (AsmCore.pageAlignUp len) len →
      FnSpecAt runCfg (pl.symAddr "munmap") ctx
        { munmapVmaExactFnSpecAt vg addr len Preg len with stackNeed := calleeStack, tls := some tp })
    (hfree : ∀ (st st2 : Pure.MallocngState) (pe se gPos idx allocId off unmapPages : Nat)
      (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off →
      ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * off) →
      FreeBlockOpenPost st gPos idx allocId req off st2 unmapPages →
      Q st2 (physAvail + Pure.freePhysRefund req)
        (pe + (unmapPages * 4096 - Pure.freePhysRefund req))
        slotsAvail
        (se + if 0 < unmapPages then AtomSep.vmaTokenSlotCost vg (unmapPages * 4096) else 0)) :
    FnSpecAt runCfg (pl.atomAddr libc_freeAtomId) ctx
      (freeStepFnSpec
        (MallocngX86HeapPAt ghost vg P pl tp γ)
        (MallocngX86HeapPAt ghost vg Q pl tp γ)
        (freeBlockTok ghost γ) ptr req physAvail slotsAvail (calleeStack + 48)) :=
  nf_fnSpecAt_drop_tls hTls
    (libc_free_heapP_tls_fnSpecAt hSn hNoExt hPl hCodeLf hCodeNf hRodata hMt
      hCtxDef hScDef hLibcDef hLockDataDef hNtfDef hUnlockDef hErrnoDef hMunmapDef hLockFnDef
      hUnlock hErrno hMunmap hfree)

end VerifiedLibraries.MallocngX86.NontrivialFree
