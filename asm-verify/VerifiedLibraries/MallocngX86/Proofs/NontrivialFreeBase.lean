/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Lowering.Cert
public import ProofLib.X86.Program.Tiers
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreePure
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeEnqueuePure
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeErasePure
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeSlotPure
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeUnlinkPure
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeNestedPure
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeNestedGroupsPure
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeNestedErasePure
public import VerifiedLibraries.MallocngX86.Proofs.Spec
public import VerifiedLibraries.MallocngX86.Proofs.HeapInv
public import VerifiedLibraries.MallocngX86.Proofs.HeapOps
public import VerifiedLibraries.MallocngX86.Proofs.FreeImpl
public import VerifiedLibraries.MallocngX86.Proofs.HeapP

import ProofLib.X86.Sep.Tactics
import ProofLib.Core.V4.Tactics.ErasedStep
import VerifiedLibraries.MallocngX86.Proofs.V5Helpers

/-!
# Shared Base & Spatial Helpers for x86-64 `nontrivial_free`

Provides arch-independent `wpOps` step lemmas (`rmwAtm`, `casAtm`, 128-bit zero store),
`MetaSlot` / `FreeMetaRingSep` / `AllocCtx` spatial extraction and reassembly helpers,
`X86VaBounds` preservation lemmas, and recursive stack-budget bounds for `nontrivial_free`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MallocngX86.NontrivialFree

open _root_.X86 (X86_USER_VA_LIMIT)
open _root_.X86.ObjLink (LinkPlacement)
open AtomSep (Dfrac VaGranularity)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI
open ProofLib.X86.Program
open VerifiedLibraries.Mallocng
open VerifiedLibraries.MallocngX86
open scoped X86.SepNotation

/-! ## 1. Recursive Stack Budget -/

/-- Exact recursive stack budget for `nontrivial_free` at size class `sc`:
    each frame uses `frameSize + 8 = 16` bytes, and recursion depth is bounded by `48 - sc`
    (with `sc = 63` non-recursive). `nontrivialFreeStackNeed sc ≤ 784` for all `sc`. -/
@[expose] public def nontrivialFreeStackNeed (sc : Nat) : Nat :=
  16 * (49 - min sc 48)

public theorem nontrivialFreeStackNeed_le (sc : Nat) :
    nontrivialFreeStackNeed sc ≤ 784 := by
  unfold nontrivialFreeStackNeed; omega

public theorem nontrivialFreeStackNeed_step {sc psc : Nat} (hlt : sc < psc) (hpsc : psc < 48) :
    nontrivialFreeStackNeed psc + 16 ≤ nontrivialFreeStackNeed sc := by
  unfold nontrivialFreeStackNeed; omega

public theorem nontrivialFreeStackNeed_ge16 (sc : Nat) :
    16 ≤ nontrivialFreeStackNeed sc := by
  unfold nontrivialFreeStackNeed; omega

/-! ## 2. Atomic RMW, CAS, and 128-bit Zero-Store `wpOps` Helpers -/

public theorem wpOps_rmwAtm_or_w32 {envCtx : ProofLib.X86.V4.X86EnvCtx}
    {cfg : ProofLib.X86.V4.X86CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {P : MidProg} {addrVar valVar : VarId} {ord : AtomOrd} {rest : List Op}
    {env : List Val} {k : List Val → X86.SepProp}
    {a : BitVec 64} {oldV maskV : BitVec 32} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = a)
    (hVal : envGet env valVar = .int .w32 maskV)
    (hCont : (X86.ptsTo a .full (AsmCore.leBytes32 (oldV ||| maskV)) ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit
        rest (.int .w32 oldV :: env) k) :
    (X86.ptsTo a .full (AsmCore.leBytes32 oldV) ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit
        (.rmwAtm .or .w32 ord addrVar valVar :: rest) env k := by
  simp only [wpOps]
  refine X86.Entails.trans ?_ (X86.Entails.of_eq
    (wpOp_rmwAtm_erased_eq (A := progArch x86V4Arch .erased P envCtx cfg onExit)
      envCtx cfg ab onExit .or .w32 ord addrVar valVar env _).symm)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ (AsmCore.leBytes32 oldV))
  dsimp only [progArch, x86V4Arch]
  rw [hAddr, hVal, ProofLib.V4.Tactics.val_decodeLE_w32]
  have hEval : evalRmwVal .or .w32 (.int .w32 oldV) (.int .w32 maskV) = .int .w32 (oldV ||| maskV) := rfl
  rw [hEval, ProofLib.V4.Tactics.val_encodeLE_w32]
  refine X86.pure_sepConj_intro_left (by simp [AsmCore.leBytes32, MemW.bytes]) ?_
  refine X86.sepConj_mono_right _ (X86.sepImp_intro ?_)
  exact X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_comm _ _)) hCont

public theorem wpOps_rmwAtm_sub_w64 {envCtx : ProofLib.X86.V4.X86EnvCtx}
    {cfg : ProofLib.X86.V4.X86CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {P : MidProg} {addrVar valVar : VarId} {ord : AtomOrd} {rest : List Op}
    {env : List Val} {k : List Val → X86.SepProp}
    {a oldV deltaV : BitVec 64} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = a)
    (hVal : envGet env valVar = .int .w64 deltaV)
    (hCont : (X86.ptsTo a .full (AsmCore.leBytes64 (oldV - deltaV)) ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit
        rest (.int .w64 oldV :: env) k) :
    (X86.ptsTo a .full (AsmCore.leBytes64 oldV) ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit
        (.rmwAtm .sub .w64 ord addrVar valVar :: rest) env k := by
  simp only [wpOps]
  refine X86.Entails.trans ?_ (X86.Entails.of_eq
    (wpOp_rmwAtm_erased_eq (A := progArch x86V4Arch .erased P envCtx cfg onExit)
      envCtx cfg ab onExit .sub .w64 ord addrVar valVar env _).symm)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ (AsmCore.leBytes64 oldV))
  dsimp only [progArch, x86V4Arch]
  rw [hAddr, hVal, ProofLib.V4.Tactics.val_decodeLE_w64]
  have hEval : evalRmwVal .sub .w64 (.int .w64 oldV) (.int .w64 deltaV) = .int .w64 (oldV - deltaV) := rfl
  rw [hEval, ProofLib.V4.Tactics.val_encodeLE_w64]
  refine X86.pure_sepConj_intro_left (by simp [AsmCore.leBytes64, MemW.bytes]) ?_
  refine X86.sepConj_mono_right _ (X86.sepImp_intro ?_)
  exact X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_comm _ _)) hCont

public theorem wpOps_casAtm_w32_eq {envCtx : ProofLib.X86.V4.X86EnvCtx}
    {cfg : ProofLib.X86.V4.X86CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {P : MidProg} {addrVar expVar desVar : VarId} {os of_ : AtomOrd} {rest : List Op}
    {env : List Val} {k : List Val → X86.SepProp}
    {a : BitVec 64} {oldV desV : BitVec 32} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = a)
    (hExp : envGet env expVar = .int .w32 oldV)
    (hDes : envGet env desVar = .int .w32 desV)
    (hCont : (X86.ptsTo a .full (AsmCore.leBytes32 desV) ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit
        rest (.int .w32 oldV :: env) k) :
    (X86.ptsTo a .full (AsmCore.leBytes32 oldV) ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit
        (.casAtm .w32 os of_ addrVar expVar desVar :: rest) env k := by
  simp only [wpOps]
  refine X86.Entails.trans ?_ (X86.Entails.of_eq
    (wpOp_casAtm_erased_eq (A := progArch x86V4Arch .erased P envCtx cfg onExit)
      envCtx cfg ab onExit .w32 os of_ addrVar expVar desVar env _).symm)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ (AsmCore.leBytes32 oldV))
  dsimp only [progArch, x86V4Arch]
  rw [hAddr, hExp, hDes, ProofLib.V4.Tactics.val_decodeLE_w32]
  simp only [decide_true, ↓reduceIte, ProofLib.V4.Tactics.val_encodeLE_w32]
  refine X86.pure_sepConj_intro_left (by simp [AsmCore.leBytes32, MemW.bytes]) ?_
  refine X86.sepConj_mono_right _ (X86.sepImp_intro ?_)
  exact X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_comm _ _)) hCont

public theorem wpOps_store_w128_zero {envCtx : ProofLib.X86.V4.X86EnvCtx}
    {cfg : ProofLib.X86.V4.X86CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {P : MidProg} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → X86.SepProp} {a : BitVec 64} {oldBs : List (BitVec 8)} {F : X86.SepProp}
    (hLen : oldBs.length = 16)
    (hAddr : (envGet env addrVar).as64 = a)
    (hVal : envGet env valVar = .v128 0#128)
    (hCont : (X86.ptsTo a .full (AsmCore.leBytes128 0#128) ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit rest env k) :
    (X86.ptsTo a .full oldBs ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit
        (.store .w128 addrVar valVar :: rest) env k := by
  refine ProofLib.V4.Tactics.wpOps_store_full_erased
    (A := progArch x86V4Arch .erased P envCtx cfg onExit)
    (w := .w128) hAddr (by simpa [MemW.bytes] using hLen) ?_
  rw [hVal, ProofLib.V4.Tactics.val_encodeLE_w128]; exact hCont

/-! ## 3. Shared Environment, Postcondition, & `MetaSlot` / `FreeMetaRingSep` Helpers -/

/-- Data-reference symbol agreement bundle for `nontrivial_freeCert`. -/
public structure NfEnvOk (pl : LinkPlacement) (env : ProofLib.X86.Program.X86EnvCtx) : Prop where
  hSym1 : env.symAddr 1 = pl.atomAddr malloc_contextAtomId
  hSym2 : env.symAddr 2 = pl.atomAddr malloc_size_classesAtomId
  hSym3 : env.symAddr 3 = pl.atomAddr malloc_contextAtomId + 848#64
  hSym4 : env.symAddr 4 = pl.atomAddr malloc_contextAtomId + 912#64
  hSym6 : env.symAddr 6 = pl.atomAddr malloc_contextAtomId + 16#64

/-- Postcondition of `nontrivialFreeOpenFnSpec` for `(miBase, miLen)` return values. -/
@[expose] public def nfPost (vg : VaGranularity) (pl : LinkPlacement)
    (physAvail slotsAvail : Nat) (st1 : Pure.MallocngState) (gPos : Nat)
    (rets : List Val) : X86.SepProp :=
  (nontrivialFreeOpenFnSpec vg pl physAvail slotsAvail st1 gPos 0 0#64 0).spec.post [] rets

public theorem nfPost_eq (vg : VaGranularity) (pl : LinkPlacement)
    (physAvail slotsAvail : Nat) (st1 : Pure.MallocngState)
    (gPos idx : Nat) (gMeta : BitVec 64) (sn : Nat) (args rets : List Val) :
    (nontrivialFreeOpenFnSpec vg pl physAvail slotsAvail st1 gPos idx gMeta sn).spec.post args rets =
      nfPost vg pl physAvail slotsAvail st1 gPos rets := rfl

public theorem leBytes128_zero_eq :
    AsmCore.leBytes128 0#128 = AsmCore.leBytes64 0#64 ++ AsmCore.leBytes64 0#64 := by
  decide

public theorem metaSlot_split_for_zero (g : Pure.GroupDesc) :
    MetaSlot g ⊢
      (X86.ptsTo (g.metaAddr + 32#64) .full
          (AsmCore.leBytes64 (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages)) ∗
       X86.ptsTo g.metaAddr .full (AsmCore.leBytes64 g.prevMeta ++ AsmCore.leBytes64 g.nextMeta) ∗
       X86.ptsTo (g.metaAddr + 16#64) .full
          (AsmCore.leBytes64 g.groupAddr ++ AsmCore.leBytes32 g.availMask ++
           AsmCore.leBytes32 g.freedMask)) := by
  unfold MetaSlot X86.ptsToU64 X86.ptsToU32
  have h0 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV = g.metaAddr := by
    simp [Pure.META_OFF_PREV]
  have h8 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT = g.metaAddr + 8#64 := rfl
  have h16 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM = g.metaAddr + 16#64 := rfl
  have h24 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK = g.metaAddr + 24#64 := rfl
  have h28 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK = g.metaAddr + 28#64 := rfl
  have h32 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS = g.metaAddr + 32#64 := rfl
  rw [h0, h8, h16, h24, h28, h32]
  have hJoin1 : (X86.ptsTo g.metaAddr .full (AsmCore.leBytes64 g.prevMeta) ∗
      X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 g.nextMeta)) ⊢
      X86.ptsTo g.metaAddr .full (AsmCore.leBytes64 g.prevMeta ++ AsmCore.leBytes64 g.nextMeta) := by
    rw [X86.ptsTo_append (by simp [AsmCore.leBytes64])]
    have hl : (AsmCore.leBytes64 g.prevMeta).length = 8 := by simp [AsmCore.leBytes64]
    rw [hl]; exact X86.Entails.rfl
  have hJoin2 : (X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
      X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗
      X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask)) ⊢
      X86.ptsTo (g.metaAddr + 16#64) .full
        (AsmCore.leBytes64 g.groupAddr ++ AsmCore.leBytes32 g.availMask ++
         AsmCore.leBytes32 g.freedMask) := by
    rw [X86.ptsTo_append (by simp [AsmCore.leBytes64, AsmCore.leBytes32]),
        X86.ptsTo_append (by simp [AsmCore.leBytes64, AsmCore.leBytes32])]
    have hl1 : (AsmCore.leBytes64 g.groupAddr).length = 8 := by simp [AsmCore.leBytes64]
    have hl2 : (AsmCore.leBytes32 g.availMask).length = 4 := by simp [AsmCore.leBytes32]
    rw [List.length_append, hl1, hl2]
    have ha1 : g.metaAddr + 16#64 + BitVec.ofNat 64 8 = g.metaAddr + 24#64 := by bv_omega
    have ha2 : g.metaAddr + 16#64 + BitVec.ofNat 64 (8 + 4) = g.metaAddr + 28#64 := by bv_omega
    rw [ha1, ha2]; sep_perm
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 32#64) .full
          (AsmCore.leBytes64 (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages)) ∗
      (X86.ptsTo g.metaAddr .full (AsmCore.leBytes64 g.prevMeta) ∗
       X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 g.nextMeta)) ∗
      (X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
       X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗
       X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask)))) ?_
  exact X86.sepConj_mono_right _ (X86.sepConj_mono hJoin1 hJoin2)

public theorem zeroed_metaSlot_to_parts (m : BitVec 64) :
    (X86.ptsTo (m + 32#64) .full (AsmCore.leBytes64 0#64) ∗
     X86.ptsTo m .full (AsmCore.leBytes128 0#128) ∗
     X86.ptsTo (m + 16#64) .full (AsmCore.leBytes128 0#128)) ⊢
    |==> (X86.ptsTo m .full (AsmCore.leBytes64 0#64) ∗
          X86.ptsTo (m + 8#64) .full (AsmCore.leBytes64 0#64) ∗
          X86.ptsToUninit (m + 16#64) 24) := by
  have hSplit0 : X86.ptsTo m .full (AsmCore.leBytes128 0#128) =
      (X86.ptsTo m .full (AsmCore.leBytes64 0#64) ∗
       X86.ptsTo (m + 8#64) .full (AsmCore.leBytes64 0#64)) := by
    rw [leBytes128_zero_eq, X86.ptsTo_append (by simp [AsmCore.leBytes64])]
    have hl : (AsmCore.leBytes64 0#64).length = 8 := by simp [AsmCore.leBytes64]
    rw [hl]
  have hUn16 : X86.ptsTo (m + 16#64) .full (AsmCore.leBytes128 0#128) ⊢
      |==> X86.ptsToUninit (m + 16#64) 16 := by
    have hl : (AsmCore.leBytes128 0#128).length = 16 := by rw [leBytes128_zero_eq]; simp [AsmCore.leBytes64]
    simpa [hl] using X86.ptsTo_to_uninit (m + 16#64) (AsmCore.leBytes128 0#128)
  have hUn8 : X86.ptsTo (m + 32#64) .full (AsmCore.leBytes64 0#64) ⊢
      |==> X86.ptsToUninit (m + 32#64) 8 := by
    have hl : (AsmCore.leBytes64 0#64).length = 8 := by simp [AsmCore.leBytes64]
    simpa [hl] using X86.ptsTo_to_uninit (m + 32#64) (AsmCore.leBytes64 0#64)
  have hJoin24 : (X86.ptsToUninit (m + 16#64) 16 ∗ X86.ptsToUninit (m + 32#64) 8) ⊢
      X86.ptsToUninit (m + 16#64) 24 := by
    have h32 : m + 16#64 + BitVec.ofNat 64 16 = m + 32#64 := by bv_omega
    rw [← h32, ← X86.ptsToUninit_add (by omega)]
    exact X86.Entails.rfl
  rw [hSplit0]
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((X86.ptsTo (m + 16#64) .full (AsmCore.leBytes128 0#128) ∗
          X86.ptsTo (m + 32#64) .full (AsmCore.leBytes64 0#64)) ∗
         (X86.ptsTo m .full (AsmCore.leBytes64 0#64) ∗
          X86.ptsTo (m + 8#64) .full (AsmCore.leBytes64 0#64)))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _
    (X86.Entails.trans (X86.sepConj_mono hUn16 hUn8)
      (X86.Entails.trans (X86.bupd_sepConj _ _) (X86.bupd_mono hJoin24)))) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono (by sep_perm))

/-- `FreeMetaRingSep` push onto empty ring. -/
public theorem freeMetaRingSep_singleton (m : BitVec 64) :
    (X86.ptsTo m .full (AsmCore.leBytes64 m) ∗
     X86.ptsTo (m + 8#64) .full (AsmCore.leBytes64 m) ∗
     X86.ptsToUninit (m + 16#64) 24) ⊢ FreeMetaRingSep [m] := by
  unfold FreeMetaRingSep FreeMetaNode
  simp only [List.zipIdx_cons, List.zipIdx_nil, sepList_cons, sepList_nil,
    Pure.ringPrev, Pure.ringNext, List.length_singleton, Nat.zero_add,
    List.getD, X86.ptsToU64, Pure.META_OFF_PREV, Pure.META_OFF_NEXT, Pure.META_OFF_MEM]
  have h0 : m + BitVec.ofNat 64 0 = m := by bv_omega
  rw [h0]; sep_perm

private theorem sepList_zipIdx_congr {α : Type} {f g : α × Nat → X86.SepProp}
    {xs : List α} {k : Nat}
    (h : ∀ i (hi : i < xs.length), f (xs[i]'hi, k + i) = g (xs[i]'hi, k + i)) :
    sepList f (xs.zipIdx k) = sepList g (xs.zipIdx k) := by
  induction xs generalizing k with
  | nil => rfl
  | cons x tl ih =>
    simp only [List.zipIdx_cons, sepList_cons]
    have h0 : f (x, k) = g (x, k) := by
      have := h 0 (Nat.zero_lt_succ _)
      simpa using this
    rw [h0, ih (k := k + 1) (fun i hi => by
      have := h (i + 1) (Nat.succ_lt_succ hi)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)]

/-- Extract head's `prev` (`head + 0`) and tail's `next` (`tail + 8`) from any non-empty
    `FreeMetaRingSep xs` and reassemble `FreeMetaRingSep (xs ++ [m])` after inserting `m`. -/
public theorem freeMetaRingSep_push_nonempty {xs : List (BitVec 64)} (hne : xs ≠ [])
    {m : BitVec 64} :
    let head := xs.getD 0 0#64
    let tail := xs.getD (xs.length - 1) 0#64
    FreeMetaRingSep xs ⊢
      (X86.ptsTo head .full (AsmCore.leBytes64 tail) ∗
       X86.ptsTo (tail + 8#64) .full (AsmCore.leBytes64 head) ∗
       ((X86.ptsTo head .full (AsmCore.leBytes64 m) ∗
         X86.ptsTo (tail + 8#64) .full (AsmCore.leBytes64 m) ∗
         X86.ptsTo m .full (AsmCore.leBytes64 tail) ∗
         X86.ptsTo (m + 8#64) .full (AsmCore.leBytes64 head) ∗
         X86.ptsToUninit (m + 16#64) 24) -∗ FreeMetaRingSep (xs ++ [m]))) := by
  intro head tail
  rcases xs with _ | ⟨x, tl⟩
  · exact absurd rfl hne
  · cases tl with
    | nil =>
      have hHead : head = x := rfl
      have hTail : tail = x := rfl
      rw [hHead, hTail]
      unfold FreeMetaRingSep FreeMetaNode
      simp only [List.zipIdx_cons, List.zipIdx_nil, sepList_cons, sepList_nil,
        List.cons_append, List.nil_append, Pure.ringPrev, Pure.ringNext,
        List.length_cons, List.length_nil,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, X86.ptsToU64, Pure.META_OFF_PREV, Pure.META_OFF_NEXT, Pure.META_OFF_MEM]
      have hx0 : x + BitVec.ofNat 64 0 = x := by bv_omega
      have hm0 : m + BitVec.ofNat 64 0 = m := by bv_omega
      rw [hx0, hm0]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo x .full (AsmCore.leBytes64 x) ∗
             X86.ptsTo (x + 8#64) .full (AsmCore.leBytes64 x) ∗
             X86.ptsToUninit (x + 16#64) 24)) ?_
      refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepImp_intro (by sep_perm)))
    | cons y rest =>
      let xs' := x :: y :: rest
      have hne' : xs' ≠ [] := List.cons_ne_nil _ _
      have hLen : 2 ≤ xs'.length := by simp [xs']
      have hHead : head = x := rfl
      have hTailDef : tail = (y :: rest).getLast (List.cons_ne_nil y rest) := by
        dsimp only [tail]
        have hlt : (x :: y :: rest).length - 1 < (x :: y :: rest).length := by simp
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
            List.getLast_eq_getElem]
        simp
      let mid := (y :: rest).dropLast
      have hSplitTl : y :: rest = mid ++ [tail] := by
        rw [hTailDef]; exact (List.dropLast_concat_getLast (List.cons_ne_nil y rest)).symm
      have hMidLen : mid.length + 2 = xs'.length := by
        have := congrArg List.length hSplitTl; simp [xs'] at this ⊢; omega
      have hXsEq : xs' = x :: (mid ++ [tail]) := by simp only [xs', hSplitTl]
      have hRingPrev0 : Pure.ringPrev xs' 0 = tail := by
        simp [Pure.ringPrev, xs', tail]
      have hRingNextLast : Pure.ringNext xs' (mid.length + 1) = x := by
        simp [Pure.ringNext, xs', show mid.length + 1 + 1 = xs'.length by omega]
      have hRingPrevLast : Pure.ringPrev (xs' ++ [m]) (mid.length + 1) =
          Pure.ringPrev xs' (mid.length + 1) := by
        rw [Pure.ringPrev_append_old hne' (by omega)]
        simp
      have hRingNext0 : Pure.ringNext (xs' ++ [m]) 0 = Pure.ringNext xs' 0 := by
        rw [Pure.ringNext_append_old hne' (by omega)]
        have : 0 + 1 ≠ xs'.length := by omega
        simp [this]
      have hRingPrev0' : Pure.ringPrev (xs' ++ [m]) 0 = m := by
        rw [Pure.ringPrev_append_old hne' (by omega)]; simp
      have hRingNextLast' : Pure.ringNext (xs' ++ [m]) (mid.length + 1) = m := by
        rw [Pure.ringNext_append_old hne' (by omega)]
        have : mid.length + 1 + 1 = xs'.length := by omega
        simp [this]
      have hRingPrevM : Pure.ringPrev (xs' ++ [m]) xs'.length = tail := by
        rw [Pure.ringPrev_append_new]; simp [xs', tail]
      have hRingNextM : Pure.ringNext (xs' ++ [m]) xs'.length = x := by
        rw [Pure.ringNext_append_new]; simp [xs']
      have hMidCongr :
          sepList (fun p : BitVec 64 × Nat =>
            FreeMetaNode p.1 (Pure.ringPrev xs' p.2) (Pure.ringNext xs' p.2)) (mid.zipIdx 1) =
          sepList (fun p : BitVec 64 × Nat =>
            FreeMetaNode p.1 (Pure.ringPrev (xs' ++ [m]) p.2) (Pure.ringNext (xs' ++ [m]) p.2))
            (mid.zipIdx 1) := by
        refine sepList_zipIdx_congr fun i hi => ?_
        rw [Pure.ringPrev_append_old hne' (by omega), Pure.ringNext_append_old hne' (by omega)]
        have h2 : 1 + i + 1 ≠ xs'.length := by omega
        simp [h2]
      have hZipOld : xs'.zipIdx 0 = (x, 0) :: (mid.zipIdx 1 ++ [(tail, mid.length + 1)]) := by
        rw [hXsEq, List.zipIdx_cons, List.zipIdx_append, List.zipIdx_cons, List.zipIdx_nil]
        rw [show 1 + mid.length = mid.length + 1 by omega]
      have hZipNew : (xs' ++ [m]).zipIdx 0 =
          (x, 0) :: (mid.zipIdx 1 ++ [(tail, mid.length + 1), (m, xs'.length)]) := by
        rw [List.zipIdx_append, hZipOld, List.zipIdx_cons, List.zipIdx_nil]
        simp [List.cons_append, List.append_assoc]
      change FreeMetaRingSep xs' ⊢
        (X86.ptsTo head .full (AsmCore.leBytes64 tail) ∗
         X86.ptsTo (tail + 8#64) .full (AsmCore.leBytes64 head) ∗
         ((X86.ptsTo head .full (AsmCore.leBytes64 m) ∗
           X86.ptsTo (tail + 8#64) .full (AsmCore.leBytes64 m) ∗
           X86.ptsTo m .full (AsmCore.leBytes64 tail) ∗
           X86.ptsTo (m + 8#64) .full (AsmCore.leBytes64 head) ∗
           X86.ptsToUninit (m + 16#64) 24) -∗ FreeMetaRingSep (xs' ++ [m])))
      unfold FreeMetaRingSep
      rw [hZipOld, hZipNew]
      simp only [sepList_cons, sepList_append, sepList_nil]
      rw [hRingPrev0, hRingNextLast, hRingPrev0', hRingNext0, hRingPrevLast, hRingNextLast',
          hRingPrevM, hRingNextM, hMidCongr]
      unfold FreeMetaNode X86.ptsToU64
      have hx0 : x + BitVec.ofNat 64 Pure.META_OFF_PREV = x := by simp [Pure.META_OFF_PREV]
      have ht0 : tail + BitVec.ofNat 64 Pure.META_OFF_PREV = tail := by simp [Pure.META_OFF_PREV]
      have ht8 : tail + BitVec.ofNat 64 Pure.META_OFF_NEXT = tail + 8#64 := rfl
      have hm0 : m + BitVec.ofNat 64 Pure.META_OFF_PREV = m := by simp [Pure.META_OFF_PREV]
      have hm8 : m + BitVec.ofNat 64 Pure.META_OFF_NEXT = m + 8#64 := rfl
      have hm16 : m + BitVec.ofNat 64 Pure.META_OFF_MEM = m + 16#64 := rfl
      rw [hHead, hx0, ht0, ht8, hm0, hm8, hm16]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo x .full (AsmCore.leBytes64 tail) ∗
             X86.ptsTo (tail + 8#64) .full (AsmCore.leBytes64 x) ∗
             (X86.ptsTo (x + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full (AsmCore.leBytes64 (Pure.ringNext xs' 0)) ∗
              X86.ptsToUninit (x + BitVec.ofNat 64 Pure.META_OFF_MEM) 24 ∗
              sepList (fun p : BitVec 64 × Nat =>
                FreeMetaNode p.1 (Pure.ringPrev (xs' ++ [m]) p.2) (Pure.ringNext (xs' ++ [m]) p.2))
                (mid.zipIdx 1) ∗
              X86.ptsTo tail .full (AsmCore.leBytes64 (Pure.ringPrev xs' (mid.length + 1))) ∗
              X86.ptsToUninit (tail + BitVec.ofNat 64 Pure.META_OFF_MEM) 24))) ?_
      refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepImp_intro (by sep_perm)))

/-! ## 4. `X86VaBounds` Preservation Across `nontrivial_free` Transitions -/

/-- `X86VaBounds` depends only on `metaAreas` bases, group `(metaAddr, groupAddr, mapPages,
    physBytes, lastIdx, stride)`, and `brkCur`. -/
public theorem x86VaBounds_of_subset {st st' : Pure.MallocngState}
    (hVa : X86VaBounds st)
    (hMa : ∀ a ∈ st'.metaAreas, a ∈ st.metaAreas)
    (hBrk : st'.brkCur = st.brkCur)
    (hGrp : ∀ g' ∈ st'.groups, ∃ g ∈ st.groups,
      g'.metaAddr = g.metaAddr ∧ g'.groupAddr = g.groupAddr ∧
      g'.mapPages = g.mapPages ∧ g'.physBytes = g.physBytes ∧
      g'.lastIdx = g.lastIdx ∧ g'.stride = g.stride) :
    X86VaBounds st' := by
  refine ⟨fun a ha => hVa.1 a (hMa a ha), fun g' hg' => ?_, by rw [hBrk]; exact hVa.2.2⟩
  rcases hGrp g' hg' with ⟨g, hg, hm, hga, hmp, hp, hl, hs⟩
  rw [hm, hga, hmp, hp, hl, hs]
  exact hVa.2.1 g hg

public theorem x86VaBounds_pushFreeMeta {st : Pure.MallocngState} {m : BitVec 64}
    (hVa : X86VaBounds st) : X86VaBounds (Pure.pushFreeMetaState st m) :=
  hVa

public theorem x86VaBounds_updateFreeCounters {st : Pure.MallocngState}
    {usage' : List (BitVec 64)} {unmapSeq' : List (BitVec 8)} {seq' : BitVec 8}
    (hVa : X86VaBounds st) :
    X86VaBounds { st with usageByClass := usage', unmapSeq := unmapSeq', seq := seq' } :=
  hVa

/-! ## 5. Pure State Equalities & Group/Count Preservation Bridges -/

private theorem eraseAt_eq_take_drop {α : Type} (xs : List α) (i : Nat) :
    Pure.eraseAt xs i = xs.take i ++ xs.drop (i + 1) := by
  induction xs generalizing i with
  | nil => simp [Pure.eraseAt]
  | cons x tl ih =>
    cases i with
    | zero => simp [Pure.eraseAt]
    | succ k => simp only [Pure.eraseAt, List.take_succ_cons, List.drop_succ_cons, List.cons_append]

public theorem markVacatedSlotFreedState_eq_freeSlotInGroupState :
    Pure.markVacatedSlotFreedState = Pure.freeSlotInGroupState := by
  funext st gPos idx
  unfold Pure.markVacatedSlotFreedState Pure.freeSlotInGroupState
  rfl

public theorem enqueueVacatedGroupState_eq_enqueueFreedGroupState :
    Pure.enqueueVacatedGroupState = Pure.enqueueFreedGroupState := by
  funext st gPos idx
  unfold Pure.enqueueVacatedGroupState Pure.enqueueFreedGroupState
  cases st.groups[gPos]? with
  | none => rfl
  | some g =>
    dsimp only
    congr 1

public theorem pushFreeMetaState_eq_returnFreeMetaState :
    Pure.pushFreeMetaState = Pure.returnFreeMetaState :=
  rfl

public theorem unlinkAndEraseMmapGroupState_eq_eraseMmapGroupState :
    Pure.unlinkAndEraseMmapGroupState = Pure.eraseMmapGroupState := by
  funext st gPos optRIdx usage'
  unfold Pure.unlinkAndEraseMmapGroupState Pure.eraseMmapGroupState
  cases st.groups[gPos]? with
  | none => rfl
  | some g =>
    cases optRIdx with
    | none => simp only [eraseAt_eq_take_drop]
    | some rIdx =>
      dsimp only
      have h1 := eraseAt_eq_take_drop (st.activeRings.getD g.sc []) rIdx
      have h2 := eraseAt_eq_take_drop st.groups gPos
      simp only [h1, h2]; rfl

public theorem unlinkAndEraseNestedGroupState_eq_eraseNestedGroupState :
    Pure.unlinkAndEraseNestedGroupState = Pure.eraseNestedGroupState := by
  funext st gPos pPos pidx phdr3 optRIdx usage'
  unfold Pure.unlinkAndEraseNestedGroupState Pure.eraseNestedGroupState
  cases st.groups[gPos]? with
  | none => rfl
  | some g =>
    cases st.groups[pPos]? with
    | none => rfl
    | some pg =>
      cases optRIdx with
      | none =>
        dsimp only
        have h2 := eraseAt_eq_take_drop (st.groups.set pPos { pg with slots := pg.slots.set pidx (.free (some phdr3)) }) gPos
        simp only [h2]
      | some rIdx =>
        dsimp only
        have h1 := eraseAt_eq_take_drop (st.activeRings.getD g.sc []) rIdx
        have h2 := eraseAt_eq_take_drop (st.groups.set pPos { pg with slots := pg.slots.set pidx (.free (some phdr3)) }) gPos
        simp only [h1, h2]; rfl

public theorem GroupPreservedFrom.refl (g : Pure.GroupDesc) : GroupPreservedFrom g g :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem GroupPreservedFrom.trans {g2 g1 g0 : Pure.GroupDesc}
    (h1 : GroupPreservedFrom g2 g1) (h2 : GroupPreservedFrom g1 g0) :
    GroupPreservedFrom g2 g0 :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
   h1.2.2.2.1.trans h2.2.2.2.1, h1.2.2.2.2.1.trans h2.2.2.2.2.1,
   h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1, h1.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.trans h2.2.2.2.2.2.2.2⟩

public theorem GroupsSubPreserved.refl (gs : List Pure.GroupDesc) : GroupsSubPreserved gs gs :=
  fun g hg => ⟨g, hg, GroupPreservedFrom.refl g⟩

public theorem GroupsSubPreserved.trans {gs2 gs1 gs0 : List Pure.GroupDesc}
    (h1 : GroupsSubPreserved gs2 gs1) (h2 : GroupsSubPreserved gs1 gs0) :
    GroupsSubPreserved gs2 gs0 := fun g2 hg2 => by
  obtain ⟨g1, hg1, hp1⟩ := h1 g2 hg2
  obtain ⟨g0, hg0, hp2⟩ := h2 g1 hg1
  exact ⟨g0, hg0, GroupPreservedFrom.trans hp1 hp2⟩

private theorem groupPreservedFrom_of_meta_upd {g g' : Pure.GroupDesc}
    (h1 : g'.groupId = g.groupId) (h2 : g'.sc = g.sc) (h3 : g'.lastIdx = g.lastIdx)
    (h4 : g'.mapPages = g.mapPages) (h5 : g'.slots = g.slots) (h6 : g'.parentSlot = g.parentSlot) :
    GroupPreservedFrom g' g :=
  ⟨h1, h2, h3, h4, by simp [Pure.GroupDesc.stride, h2, h3, h4],
   by simp [groupUserAllocReqs, h5], h6, by simp [Pure.userAllocIds, h5]⟩

private theorem groupsSubPreserved_map {gs : List Pure.GroupDesc} (f : Pure.GroupDesc → Pure.GroupDesc)
    (hf : ∀ x, GroupPreservedFrom (f x) x) :
    GroupsSubPreserved (gs.map f) gs := fun g' hg' => by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg'
  exact ⟨x, hx, hf x⟩

private theorem groupsSubPreserved_eraseAt (gs : List Pure.GroupDesc) (i : Nat) :
    GroupsSubPreserved (Pure.eraseAt gs i) gs := fun g' hg' => by
  rw [eraseAt_eq_take_drop] at hg'
  rcases List.mem_append.mp hg' with h | h
  · exact ⟨g', List.mem_of_mem_take h, GroupPreservedFrom.refl g'⟩
  · exact ⟨g', List.mem_of_mem_drop h, GroupPreservedFrom.refl g'⟩

private theorem groupsSubPreserved_set {gs : List Pure.GroupDesc} {i : Nat} {g' : Pure.GroupDesc}
    (h : ∀ hi : i < gs.length, GroupPreservedFrom g' (gs[i]'hi)) :
    GroupsSubPreserved (gs.set i g') gs := fun x hx => by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  have hk0 : k < gs.length := by simpa using hk
  by_cases hki : k = i
  · subst hki; rw [List.getElem_set_self]
    exact ⟨gs[k]'hk0, List.getElem_mem hk0, h hk0⟩
  · rw [List.getElem_set_ne (Ne.symm hki)]
    exact ⟨gs[k]'hk0, List.getElem_mem hk0, GroupPreservedFrom.refl _⟩

public theorem GroupsSubPreserved_markVacatedSlotFreed (st : Pure.MallocngState) (gPos idx : Nat) :
    GroupsSubPreserved (Pure.markVacatedSlotFreedState st gPos idx).groups st.groups := by
  unfold Pure.markVacatedSlotFreedState
  cases hget : st.groups[gPos]? with
  | none => exact GroupsSubPreserved.refl _
  | some g =>
    refine groupsSubPreserved_set fun hi => ?_
    have hge : g = st.groups[gPos]'hi := by
      have := List.getElem?_eq_getElem hi; rw [this] at hget; exact Option.some.inj hget.symm
    rw [← hge]
    exact groupPreservedFrom_of_meta_upd rfl rfl rfl rfl rfl rfl

public theorem GroupsSubPreserved_enqueueVacatedGroup (st : Pure.MallocngState) (gPos idx : Nat) :
    GroupsSubPreserved (Pure.enqueueVacatedGroupState st gPos idx).groups st.groups := by
  unfold Pure.enqueueVacatedGroupState
  cases st.groups[gPos]? with
  | none => exact GroupsSubPreserved.refl _
  | some g =>
    refine groupsSubPreserved_map _ fun x => ?_
    unfold Pure.enqueueGroupMap
    split
    · exact groupPreservedFrom_of_meta_upd rfl rfl rfl rfl rfl rfl
    · split
      · exact groupPreservedFrom_of_meta_upd rfl rfl rfl rfl rfl rfl
      · exact GroupPreservedFrom.refl x

public theorem GroupsSubPreserved_activateHeadGroup (st : Pure.MallocngState) (gPos newActive : Nat) :
    GroupsSubPreserved (Pure.activateHeadGroupState st gPos newActive).groups st.groups := by
  unfold Pure.activateHeadGroupState
  cases hget : st.groups[gPos]? with
  | none => exact GroupsSubPreserved.refl _
  | some g =>
    refine groupsSubPreserved_set fun hi => ?_
    have hge : g = st.groups[gPos]'hi := by
      have := List.getElem?_eq_getElem hi; rw [this] at hget; exact Option.some.inj hget.symm
    rw [← hge]
    exact groupPreservedFrom_of_meta_upd rfl rfl rfl rfl rfl rfl

private theorem dequeueGroupMap_preserved (gid : Nat) (restAddrs : List (BitVec 64))
    (rest : List Nat) (x : Pure.GroupDesc) :
    GroupPreservedFrom (Pure.dequeueGroupMap gid restAddrs rest x) x := by
  unfold Pure.dequeueGroupMap
  split
  · exact groupPreservedFrom_of_meta_upd rfl rfl rfl rfl rfl rfl
  · split
    · exact groupPreservedFrom_of_meta_upd rfl rfl rfl rfl rfl rfl
    · exact GroupPreservedFrom.refl x

public theorem GroupsSubPreserved_unlinkAndEraseMmapGroup (st : Pure.MallocngState)
    (gPos : Nat) (optRIdx : Option Nat) (usage' : List (BitVec 64)) :
    GroupsSubPreserved (Pure.unlinkAndEraseMmapGroupState st gPos optRIdx usage').groups st.groups := by
  unfold Pure.unlinkAndEraseMmapGroupState
  cases st.groups[gPos]? with
  | none => exact GroupsSubPreserved.refl _
  | some g =>
    cases optRIdx with
    | none => exact groupsSubPreserved_eraseAt st.groups gPos
    | some rIdx =>
      exact GroupsSubPreserved.trans (groupsSubPreserved_map _ (dequeueGroupMap_preserved _ _ _))
        (groupsSubPreserved_eraseAt st.groups gPos)

private theorem groupUserAllocReqs_set_nested_to_free (slots : List Pure.SlotStatus)
    {pidx gid preq poff : Nat} (hpidx : pidx < slots.length)
    (hsl : slots[pidx]'hpidx = .nestedGroup gid preq poff) (phdr3 : BitVec 8 × BitVec 16) :
    (slots.set pidx (.free (some phdr3))).filterMap
      (fun sl => match sl with | .userAlloc _ r _ => some r | _ => none) =
    slots.filterMap (fun sl => match sl with | .userAlloc _ r _ => some r | _ => none) := by
  induction slots generalizing pidx with
  | nil => nomatch hpidx
  | cons x tl ih =>
    cases pidx with
    | zero =>
      simp only [List.getElem_cons_zero] at hsl
      simp [hsl]
    | succ k =>
      simp only [List.getElem_cons_succ] at hsl
      simp only [List.set_cons_succ, List.filterMap_cons]
      rw [ih (Nat.lt_of_succ_lt_succ hpidx) hsl]

private theorem userAllocIds_set_nested_to_free (slots : List Pure.SlotStatus)
    {pidx gid preq poff : Nat} (hpidx : pidx < slots.length)
    (hsl : slots[pidx]'hpidx = .nestedGroup gid preq poff) (phdr3 : BitVec 8 × BitVec 16) :
    (slots.set pidx (.free (some phdr3))).filterMap
      (fun sl => match sl with | .userAlloc aid _ _ => some aid | _ => none) =
    slots.filterMap (fun sl => match sl with | .userAlloc aid _ _ => some aid | _ => none) := by
  induction slots generalizing pidx with
  | nil => nomatch hpidx
  | cons x tl ih =>
    cases pidx with
    | zero =>
      simp only [List.getElem_cons_zero] at hsl
      simp [hsl]
    | succ k =>
      simp only [List.getElem_cons_succ] at hsl
      simp only [List.set_cons_succ, List.filterMap_cons]
      rw [ih (Nat.lt_of_succ_lt_succ hpidx) hsl]

public theorem GroupsSubPreserved_unlinkAndEraseNestedGroup {st : Pure.MallocngState}
    {gPos pPos pidx gid preq poff : Nat}
    (hpPos : pPos < st.groups.length)
    (hpidx : pidx < (st.groups[pPos]'hpPos).slots.length)
    (hpg_sl : (st.groups[pPos]'hpPos).slots[pidx]'hpidx = .nestedGroup gid preq poff)
    (phdr3 : BitVec 8 × BitVec 16) (optRIdx : Option Nat) (usage' : List (BitVec 64)) :
    GroupsSubPreserved
      (Pure.unlinkAndEraseNestedGroupState st gPos pPos pidx phdr3 optRIdx usage').groups
      st.groups := by
  unfold Pure.unlinkAndEraseNestedGroupState
  cases st.groups[gPos]? with
  | none => exact GroupsSubPreserved.refl _
  | some g =>
    rw [List.getElem?_eq_getElem hpPos]
    dsimp only
    let pg := st.groups[pPos]'hpPos
    let pg' : Pure.GroupDesc := { pg with slots := pg.slots.set pidx (.free (some phdr3)) }
    have hSet : GroupsSubPreserved (st.groups.set pPos pg') st.groups :=
      groupsSubPreserved_set fun _ =>
        ⟨rfl, rfl, rfl, rfl, rfl,
         groupUserAllocReqs_set_nested_to_free pg.slots hpidx hpg_sl phdr3, rfl,
         userAllocIds_set_nested_to_free pg.slots hpidx hpg_sl phdr3⟩
    cases optRIdx with
    | none => exact GroupsSubPreserved.trans (groupsSubPreserved_eraseAt _ gPos) hSet
    | some rIdx =>
      exact GroupsSubPreserved.trans
        (GroupsSubPreserved.trans (groupsSubPreserved_map _ (dequeueGroupMap_preserved _ _ _))
          (groupsSubPreserved_eraseAt _ gPos))
        hSet

public theorem UserAllocCountsEq_of_groups_eq {st1 st2 : Pure.MallocngState}
    (h : st1.groups = st2.groups) : UserAllocCountsEq st1 st2 :=
  ⟨by simp [Pure.slottedUserAllocCount, h],
   by simp [Pure.mmap63UserAllocCount, h],
   fun gidLo => by simp [Pure.slottedUserAllocCountAfter, h]⟩

private theorem list_map_sum_set_eq_base {α : Type} (f : α → Nat) (xs : List α)
    {i : Nat} (hi : i < xs.length) (x : α) (heq : f x = f (xs[i]'hi)) :
    ((xs.set i x).map f).sum = (xs.map f).sum := by
  induction xs generalizing i with
  | nil => nomatch hi
  | cons a tl ih =>
    cases i with
    | zero => simp [heq]
    | succ k =>
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
      rw [ih (Nat.lt_of_succ_lt_succ hi) heq]

private theorem list_filter_map_sum_set_eq {α : Type} (p : α → Bool) (f : α → Nat) (xs : List α)
    {i : Nat} (hi : i < xs.length) (x : α) (hp : p x = p (xs[i]'hi)) (hf : f x = f (xs[i]'hi)) :
    (((xs.set i x).filter p).map f).sum = ((xs.filter p).map f).sum := by
  induction xs generalizing i with
  | nil => nomatch hi
  | cons a tl ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.filter_cons, List.getElem_cons_zero] at hp hf ⊢
      rw [hp]; cases p a <;> simp [hf]
    | succ k =>
      simp only [List.set_cons_succ, List.filter_cons, List.getElem_cons_succ] at hp hf ⊢
      cases p a <;> simp [ih (Nat.lt_of_succ_lt_succ hi) hp hf]

public theorem UserAllocCountsEq_activateHeadGroup (st : Pure.MallocngState) (gPos newActive : Nat) :
    UserAllocCountsEq (Pure.activateHeadGroupState st gPos newActive) st := by
  unfold Pure.activateHeadGroupState
  by_cases hgPos : gPos < st.groups.length
  · rw [List.getElem?_eq_getElem hgPos]
    dsimp only
    let g := st.groups[gPos]'hgPos
    let g' : Pure.GroupDesc := { g with
      activeIdx := newActive
      availMask := Pure.fullSlotMask32 newActive &&& g.freedMask
      freedMask := g.freedMask &&& (0#32 - (2#32 <<< BitVec.ofNat 32 newActive)) }
    refine ⟨?_, ?_, fun gidLo => ?_⟩
    · simp only [Pure.slottedUserAllocCount]
      exact list_filter_map_sum_set_eq _ _ st.groups hgPos g' rfl rfl
    · simp only [Pure.mmap63UserAllocCount]
      exact list_filter_map_sum_set_eq _ _ st.groups hgPos g' rfl rfl
    · simp only [Pure.slottedUserAllocCountAfter]
      exact list_filter_map_sum_set_eq _ _ st.groups hgPos g' rfl rfl
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hgPos)]
    exact UserAllocCountsEq.refl st

/-- Activating the new head group preserves `PoolStructInvWithInFlight` unconditionally (even
    when another group holds a vacated slot, because `availMask' ||| freedMask' = g.freedMask`). -/
public theorem PoolStructInvWithInFlight_activateHeadGroup_any {st : Pure.MallocngState}
    {k gPos newActive : Nat}
    (hp : Pure.PoolStructInvWithInFlight st k)
    (hgPos : gPos < st.groups.length)
    (hav0 : (st.groups[gPos]'hgPos).availMask = 0#32)
    (hact32 : newActive < 32) :
    Pure.PoolStructInvWithInFlight (Pure.activateHeadGroupState st gPos newActive) k := by
  let g := st.groups[gPos]'hgPos
  let mask := Pure.fullSlotMask32 newActive
  let g' : Pure.GroupDesc := { g with
    activeIdx := newActive
    availMask := mask &&& g.freedMask
    freedMask := g.freedMask &&& (0#32 - (2#32 <<< BitVec.ofNat 32 newActive)) }
  have hst' : Pure.activateHeadGroupState st gPos newActive = { st with groups := st.groups.set gPos g' } := by
    unfold Pure.activateHeadGroupState; rw [List.getElem?_eq_getElem hgPos]
  have hor : g'.freedMask ||| g'.availMask = g.freedMask ||| g.availMask := by
    dsimp only [g', mask]
    rw [Pure.neg_two_shift_eq_not_fullSlotMask32 hact32, hav0]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi,
      decide_true]
    cases (Pure.fullSlotMask32 newActive).getLsbD i <;> cases g.freedMask.getLsbD i <;> rfl
  have hall_eq : g'.isAllFree = g.isAllFree := by
    unfold Pure.GroupDesc.isAllFree
    rw [hor]
  have hset_mem : ∀ x ∈ st.groups.set gPos g', x = g' ∨ x ∈ st.groups := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    by_cases hji : j = gPos
    · subst hji; left; simp
    · right; rw [List.getElem_set_ne (Ne.symm hji)]; exact List.getElem_mem (by simpa using hj)
  have hfilter_sum : ∀ sc : Nat,
      (((st.groups.set gPos g').filter (·.sc == sc)).map (fun x => x.lastIdx + 1)).sum =
      ((st.groups.filter (·.sc == sc)).map (fun x => x.lastIdx + 1)).sum := by
    intro sc
    have hgo : ∀ (gs : List Pure.GroupDesc) (i : Nat) (hi : i < gs.length) (x' : Pure.GroupDesc),
        x'.sc = (gs[i]'hi).sc → x'.lastIdx = (gs[i]'hi).lastIdx →
        (((gs.set i x').filter (·.sc == sc)).map (fun x => x.lastIdx + 1)).sum =
        ((gs.filter (·.sc == sc)).map (fun x => x.lastIdx + 1)).sum := by
      intro gs i hi x' hsc hl
      induction gs generalizing i with
      | nil => nomatch hi
      | cons a tl ih =>
        cases i with
        | zero =>
          simp only [List.set_cons_zero, List.filter_cons, List.getElem_cons_zero] at hsc hl ⊢
          rw [hsc]; cases a.sc == sc <;> simp [hl]
        | succ m =>
          simp only [List.set_cons_succ, List.filter_cons, List.getElem_cons_succ] at hsc hl ⊢
          cases a.sc == sc <;> simp [ih m (Nat.lt_of_succ_lt_succ hi) hsc hl]
    exact hgo st.groups gPos hgPos g' rfl rfl
  rw [hst']
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro sc hsc
    dsimp only; rw [hfilter_sum sc]; exact hp.usage_sum sc hsc
  · intro x hx hall
    rcases hset_mem x hx with rfl | hx0
    · rw [hall_eq] at hall
      have h := hp.all_free_ring g (List.getElem_mem hgPos) hall
      dsimp only [g', Pure.GroupDesc.stride] at h ⊢
      refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ?_⟩
      intro y hy hy_all hy_sc
      rcases hset_mem y hy with rfl | hy0
      · rfl
      · exact h.2.2.2.2.2 y hy0 hy_all hy_sc
    · have h := hp.all_free_ring x hx0 hall
      refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ?_⟩
      intro y hy hy_all hy_sc
      rcases hset_mem y hy with rfl | hy0
      · rw [hall_eq] at hy_all
        exact h.2.2.2.2.2 g (List.getElem_mem hgPos) hy_all hy_sc
      · exact h.2.2.2.2.2 y hy0 hy_all hy_sc
  · intro x hx hmp0
    rcases hset_mem x hx with rfl | hx0
    · exact hp.nested_sc_bound g (List.getElem_mem hgPos) hmp0
    · exact hp.nested_sc_bound x hx0 hmp0
  · simpa using hp.meta_supply
  · intro x hx y hy pidx hps
    rcases hset_mem x hx with rfl | hx0
    · rcases hset_mem y hy with rfl | hy0
      · exact hp.nested_gid_lt g (List.getElem_mem hgPos) g (List.getElem_mem hgPos) pidx hps
      · exact hp.nested_gid_lt g (List.getElem_mem hgPos) y hy0 pidx hps
    · rcases hset_mem y hy with rfl | hy0
      · exact hp.nested_gid_lt x hx0 g (List.getElem_mem hgPos) pidx hps
      · exact hp.nested_gid_lt x hx0 y hy0 pidx hps

public theorem userAllocCount_eq_zero_of_all_free {st : Pure.MallocngState} {gPos idx : Nat}
    (hvac : Pure.VacatedSlotState st gPos idx)
    (hall : (1#32 <<< idx) +
      ((st.groups[gPos]'hvac.1).freedMask ||| (st.groups[gPos]'hvac.1).availMask) =
      Pure.fullSlotMask32 (st.groups[gPos]'hvac.1).lastIdx) :
    (st.groups[gPos]'hvac.1).userAllocCount = 0 := by
  obtain ⟨hallFree, _, _, _⟩ := Pure.vacated_all_slots_free hvac hall
  unfold Pure.GroupDesc.userAllocCount
  have hzero : ∀ (xs : List Pure.SlotStatus),
      (∀ sl ∈ xs, ∃ oh, sl = .free oh) →
      (xs.map Pure.slotUserAllocCount).sum = 0 := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons x tl ih =>
      obtain ⟨oh, rfl⟩ := hxs x List.mem_cons_self
      simp [Pure.slotUserAllocCount, ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)]
  refine hzero _ fun sl hsl => ?_
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hsl
  exact hallFree j hj

/-- When `1 <<< idx + (g.freedMask ||| g.availMask) ≠ fullSlotMask32 g.lastIdx` on a vacated
    slot `(gPos, idx)`:
    1. setting `freedMask := g.freedMask ||| (1 <<< idx)` leaves `isAllFree = false`,
    2. `g.lastIdx ≠ 0`. -/
public theorem vacated_not_allFree_facts {st : Pure.MallocngState} {gPos idx : Nat}
    (hvac : Pure.VacatedSlotState st gPos idx)
    (hnall : (1#32 <<< idx) +
      ((st.groups[gPos]'hvac.1).freedMask ||| (st.groups[gPos]'hvac.1).availMask) ≠
      Pure.fullSlotMask32 (st.groups[gPos]'hvac.1).lastIdx) :
    let g := st.groups[gPos]'hvac.1
    ({ g with freedMask := g.freedMask ||| (1#32 <<< idx) } : Pure.GroupDesc).isAllFree = false ∧
    g.lastIdx ≠ 0 := by
  intro g
  obtain ⟨hgPos, hidx, hdr3, req, off, hsl_free, hinv_w⟩ := hvac
  let gw : Pure.GroupDesc := { g with slots := g.slots.set idx (.userAlloc st.nextAllocId req off) }
  have hgw_mem : gw ∈ (Pure.withDummyUserAlloc st gPos idx req off).groups := by
    unfold Pure.withDummyUserAlloc; rw [List.getElem?_eq_getElem hgPos]
    exact List.mem_of_getElem (i := gPos) (h := by simp [hgPos]) (by simp [gw, g])
  have hgw := hinv_w.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 gw hgw_mem
  obtain ⟨_, _, _, _, _, hlast32, _, _, _, _, _, _, _, _, _, _, hsl_len,
    _, _, hav_bnd, hfm_bnd, _, _, hsl_wf⟩ := hgw
  dsimp only [gw] at hlast32 hsl_len hav_bnd hfm_bnd hsl_wf
  have hidx_len : idx < gw.slots.length := by simpa [gw] using hidx
  have hsw := hsl_wf idx hidx_len
  have hsl_gw : gw.slots[idx]'hidx_len = .userAlloc st.nextAllocId req off := by
    dsimp only [gw]; simp
  rw [hsl_gw] at hsw
  have hbit0_or : (g.availMask ||| g.freedMask).getLsbD idx = false := by
    have h1 := hsw.1
    cases hb : (g.availMask ||| g.freedMask).getLsbD idx <;> simp [hb] at h1 ⊢
  have hbit0 : (g.freedMask ||| g.availMask).getLsbD idx = false := by
    rw [BitVec.getLsbD_or, Bool.or_comm, ← BitVec.getLsbD_or]; exact hbit0_or
  have hidx_lt32 : idx < 32 := by have : idx < g.slots.length := hidx; rw [List.length_set] at hsl_len; omega
  have hAddEqOr : (1#32 <<< idx) + (g.freedMask ||| g.availMask) =
      (g.freedMask ||| (1#32 <<< idx)) ||| g.availMask := by
    have hDisj : (1#32 <<< idx) &&& (g.freedMask ||| g.availMask) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro j _
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, Pure.getLsbD_one_shift32 hidx_lt32]
      by_cases hj : j = idx
      · subst hj; simp [hbit0]
      · simp [hj]
    have hXor : (1#32 <<< idx) + (g.freedMask ||| g.availMask) =
        (1#32 <<< idx) ||| (g.freedMask ||| g.availMask) :=
      BitVec.add_eq_or_of_and_eq_zero _ _ hDisj
    rw [hXor]
    apply BitVec.eq_of_getLsbD_eq; intro j _
    simp only [BitVec.getLsbD_or]
    cases (1#32 <<< idx).getLsbD j <;> cases g.freedMask.getLsbD j <;>
      cases g.availMask.getLsbD j <;> rfl
  have hNotAll : ({ g with freedMask := g.freedMask ||| (1#32 <<< idx) } : Pure.GroupDesc).isAllFree = false := by
    unfold Pure.GroupDesc.isAllFree
    dsimp only
    rw [beq_eq_false_iff_ne]
    rw [← hAddEqOr]
    exact hnall
  have hLastNe0 : g.lastIdx ≠ 0 := by
    intro h0
    have hidx0 : idx = 0 := by
      have : idx < g.slots.length := hidx
      rw [List.length_set] at hsl_len; omega
    rw [h0] at hav_bnd hfm_bnd
    simp only [Nat.zero_add, Nat.pow_one] at hav_bnd hfm_bnd
    have hav_bit : g.availMask.getLsbD 0 = false := by
      rw [hidx0, BitVec.getLsbD_or] at hbit0_or
      cases ha : g.availMask.getLsbD 0 with
      | false => rfl
      | true => rw [ha] at hbit0_or; simp at hbit0_or
    have hfm_bit : g.freedMask.getLsbD 0 = false := by
      rw [hidx0, BitVec.getLsbD_or] at hbit0_or
      cases hf : g.freedMask.getLsbD 0 with
      | false => rfl
      | true => rw [hf] at hbit0_or; simp at hbit0_or
    have hav0 : g.availMask = 0#32 := by
      have htb : g.availMask.toNat.testBit 0 = false := by
        simpa [BitVec.getLsbD_eq_getElem, BitVec.getElem_eq_testBit_toNat] using hav_bit
      have hmod : g.availMask.toNat % 2 = 0 := by
        rw [Nat.testBit_zero] at htb; simp at htb; exact htb
      apply BitVec.eq_of_toNat_eq
      change g.availMask.toNat = 0; omega
    have hfm0 : g.freedMask = 0#32 := by
      have htb : g.freedMask.toNat.testBit 0 = false := by
        simpa [BitVec.getLsbD_eq_getElem, BitVec.getElem_eq_testBit_toNat] using hfm_bit
      have hmod : g.freedMask.toNat % 2 = 0 := by
        rw [Nat.testBit_zero] at htb; simp at htb; exact htb
      apply BitVec.eq_of_toNat_eq
      change g.freedMask.toNat = 0; omega
    apply hnall
    change (1#32 <<< idx) + (g.freedMask ||| g.availMask) = Pure.fullSlotMask32 g.lastIdx
    rw [hidx0, h0, hav0, hfm0]
    decide
  exact ⟨hNotAll, hLastNe0⟩

/-- In a `PoolStructInv` state, any live group `g'` with `24 ≤ g'.sc` has `g'.nestedSlotCount = 0`. -/
public theorem groupDesc_nestedSlotCount_zero_of_sc24 {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) (hp : Pure.PoolStructInv st)
    {g : Pure.GroupDesc} (hg : g ∈ st.groups) (hsc24 : 24 ≤ g.sc) :
    g.nestedSlotCount = 0 := by
  have hgw := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g hg
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsl_wf⟩ := hgw
  unfold Pure.GroupDesc.nestedSlotCount
  have hzero : ∀ (xs : List Pure.SlotStatus),
      (∀ sl ∈ xs, ∀ cid cr co, sl ≠ .nestedGroup cid cr co) →
      (xs.map Pure.slotNestedCount).sum = 0 := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons x tl ih =>
      have hx0 : Pure.slotNestedCount x = 0 := by
        cases x with
        | free _ => rfl
        | userAlloc _ _ _ => rfl
        | nestedGroup cid cr co => exact absurd rfl (hxs _ List.mem_cons_self cid cr co)
      simp [hx0, ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)]
  refine hzero _ fun sl hsl cid cr co heq => ?_
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hsl
  have hsw := hsl_wf j hj
  rw [heq] at hsw
  obtain ⟨cg, hcg_mem, _, _, _, hcg_ps, _⟩ := hsw.2.2.2.2
  have hlt := hp.nested_gid_lt cg hcg_mem g hg j hcg_ps
  omega

/-- Contradiction for `large_last_unmap` on any non-all-free branch: if `39 ≤ g'.sc < 48` and
    `g'.userAllocCount = 0` under `MallocngStateInv st' ∧ PoolStructInv st'`, then `g'` cannot
    have `g'.isAllFree = false`. -/
public theorem large_last_unmap_absurd {st' : Pure.MallocngState}
    (hinv' : Pure.MallocngStateInv st') (hp' : Pure.PoolStructInv st')
    {g' : Pure.GroupDesc} (hg' : g' ∈ st'.groups)
    (hsc39 : 39 ≤ g'.sc) (hua0 : g'.userAllocCount = 0) (hnot : g'.isAllFree = false) :
    False := by
  have hgw' := hinv'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g' hg'
  have hpos := Pure.nonFreeCount_pos_of_not_allFree hgw' hnot
  have hadd := Pure.GroupDesc.nonFreeCount_eq_add g'
  have hnest0 := groupDesc_nestedSlotCount_zero_of_sc24 hinv' hp' hg' (by omega)
  omega

/-- Pure `freePhysRefund req ≤ unmapPages * 4096` given the `MMAP_SC` unmap fact. -/
public theorem freePhysRefund_le_unmap {st : Pure.MallocngState}
    {gPos idx allocId req off unmapPages : Nat}
    (hinv : Pure.MallocngStateInv st) (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hmm : (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC →
      unmapPages = (st.groups[gPos]'hgPos).mapPages) :
    Pure.freePhysRefund req ≤ unmapPages * 4096 := by
  unfold Pure.freePhysRefund
  split
  · exact Nat.zero_le _
  · rename_i hge
    have hthr : Pure.MMAP_THRESHOLD ≤ req := Nat.le_of_not_lt hge
    let g := st.groups[gPos]'hgPos
    have hgw := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g (List.getElem_mem hgPos)
    obtain ⟨_, _, _, _, _, _, _, _, _, hmmap_wf, _, _, _, _, _, _, _, _, _, _, _, _, _, hsl_wf⟩ := hgw
    have hsw := hsl_wf idx hidx
    rw [hsl] at hsw
    have hfit : 16 * off + req + 4 ≤ g.stride := hsw.2.2.2.1
    have hsc63 : g.sc = Pure.MMAP_SC := hsw.2.2.2.2.1 hthr
    have hump : unmapPages = g.mapPages := hmm hsc63
    have hstr63 : g.stride = g.mapPages * 4096 - 16 := by
      unfold Pure.GroupDesc.stride Pure.groupStride; simp [hsc63, Pure.MMAP_SC]
    have hmp_pos : 0 < g.mapPages := (hmmap_wf hsc63).2.1
    have hle : req + 20 ≤ g.mapPages * 4096 := by omega
    rw [hump]
    unfold AsmCore.Process.pageAlignUp AsmCore.Obj.pageSize
    omega

/-- Exact count of `0 < g.mapPages` groups preserved (minus `1` iff `0 < unmapPages`) across
    any `GroupsSubPreserved` transition that preserves `physBytes` sum and erases a mapped group
    whenever `0 < unmapPages`. -/
public theorem mapped_count_of_sub_erased {gs' gs : List Pure.GroupDesc} {unmapPages : Nat}
    (hnd' : (gs'.map Pure.GroupDesc.groupId).Nodup)
    (hnd : (gs.map Pure.GroupDesc.groupId).Nodup)
    (hsub : GroupsSubPreserved gs' gs)
    (hsum : (gs'.map Pure.GroupDesc.physBytes).sum + unmapPages * 4096 =
      (gs.map Pure.GroupDesc.physBytes).sum)
    (herase : 0 < unmapPages →
      ∃ g ∈ gs, 0 < g.mapPages ∧ unmapPages = g.mapPages ∧ ∀ g' ∈ gs', g'.groupId ≠ g.groupId) :
    (gs'.filter (fun g => decide (0 < g.mapPages))).length + (if 0 < unmapPages then 1 else 0) =
      (gs.filter (fun g => decide (0 < g.mapPages))).length := by
  have hzero : ∀ l : List Pure.GroupDesc, (l.map Pure.GroupDesc.physBytes).sum = 0 →
      (l.filter (fun x => decide (0 < x.mapPages))).length = 0 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons x tl ihl =>
      simp only [List.map_cons, List.sum_cons, Pure.GroupDesc.physBytes] at hl
      have hxm : x.mapPages = 0 := by omega
      simp only [List.filter_cons, hxm, Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ihl (by omega)
  induction gs' generalizing gs with
  | nil =>
    simp only [List.filter_nil, List.length_nil, List.map_nil, List.sum_nil, Nat.zero_add] at hsum ⊢
    by_cases hu : 0 < unmapPages
    · obtain ⟨g, hg, hmp, hump, _⟩ := herase hu
      obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hg
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons,
        Pure.GroupDesc.physBytes] at hsum
      have hl1 : (l1.map Pure.GroupDesc.physBytes).sum = 0 := by omega
      have hl2 : (l2.map Pure.GroupDesc.physBytes).sum = 0 := by omega
      simp only [List.filter_append, List.filter_cons, List.length_append, hmp, decide_true,
        ↓reduceIte, hu, hzero l1 hl1, hzero l2 hl2, List.length_cons]
    · have hu0 : unmapPages = 0 := by omega
      rw [hu0, Nat.zero_mul] at hsum
      simp only [hu, ↓reduceIte]
      exact (hzero gs hsum.symm).symm
  | cons g' tl' ih =>
    have hnd_tl' : (tl'.map Pure.GroupDesc.groupId).Nodup := (List.nodup_cons.mp hnd').2
    have hnot_tl' : g'.groupId ∉ tl'.map Pure.GroupDesc.groupId := (List.nodup_cons.mp hnd').1
    obtain ⟨g, hg_mem, hg_pres⟩ := hsub g' List.mem_cons_self
    obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hg_mem
    have hg_id : g'.groupId = g.groupId := hg_pres.1
    have hg_mp : g'.mapPages = g.mapPages := hg_pres.2.2.2.1
    have hg_pb : g'.physBytes = g.physBytes := by simp [Pure.GroupDesc.physBytes, hg_mp]
    have hnd_rem : ((l1 ++ l2).map Pure.GroupDesc.groupId).Nodup := by
      rw [List.map_append, List.map_cons] at hnd
      rw [List.map_append]
      exact hnd.sublist (List.Sublist.append_left (List.sublist_cons_self _ _) _)
    have hgid_not_rem : g.groupId ∉ (l1 ++ l2).map Pure.GroupDesc.groupId := by
      rw [List.map_append, List.map_cons] at hnd
      have h1 := List.nodup_append.mp hnd
      intro hmem
      rw [List.map_append, List.mem_append] at hmem
      rcases hmem with hm1 | hm2
      · exact h1.2.2 g.groupId hm1 g.groupId List.mem_cons_self rfl
      · exact (List.nodup_cons.mp h1.2.1).1 hm2
    have hsub_rem : GroupsSubPreserved tl' (l1 ++ l2) := fun x hx => by
      obtain ⟨y, hy, hpres⟩ := hsub x (List.mem_cons_of_mem _ hx)
      have hne_gid : y.groupId ≠ g.groupId := by
        intro heq
        apply hnot_tl'
        exact List.mem_map.mpr ⟨x, hx, hpres.1.trans (heq.trans hg_id.symm)⟩
      have hy_rem : y ∈ l1 ++ l2 := by
        rcases List.mem_append.mp hy with hm1 | hm2
        · exact List.mem_append_left _ hm1
        · rcases List.mem_cons.mp hm2 with rfl | hm2'
          · exact absurd rfl hne_gid
          · exact List.mem_append_right _ hm2'
      exact ⟨y, hy_rem, hpres⟩
    have hsum_rem : (tl'.map Pure.GroupDesc.physBytes).sum + unmapPages * 4096 =
        ((l1 ++ l2).map Pure.GroupDesc.physBytes).sum := by
      simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append] at hsum ⊢
      omega
    have herase_rem : 0 < unmapPages →
        ∃ x ∈ l1 ++ l2, 0 < x.mapPages ∧ unmapPages = x.mapPages ∧
          ∀ y ∈ tl', y.groupId ≠ x.groupId := fun hu => by
      obtain ⟨x, hx, hmp, hump, hne⟩ := herase hu
      have hx_ne : x.groupId ≠ g.groupId := by
        have := hne g' List.mem_cons_self
        omega
      have hx_rem : x ∈ l1 ++ l2 := by
        rcases List.mem_append.mp hx with hm1 | hm2
        · exact List.mem_append_left _ hm1
        · rcases List.mem_cons.mp hm2 with rfl | hm2'
          · exact absurd rfl hx_ne
          · exact List.mem_append_right _ hm2'
      exact ⟨x, hx_rem, hmp, hump, fun y hy => hne y (List.mem_cons_of_mem _ hy)⟩
    have hih := ih hnd_tl' hnd_rem hsub_rem hsum_rem herase_rem
    simp only [List.filter_cons, List.filter_append, List.length_append, hg_mp] at hih ⊢
    by_cases hmp : 0 < g.mapPages <;>
      simp only [hmp, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;>
      omega

/-! ## 6. Open-Step `NontrivialFreeCallPost` & `FreeBlockOpenPost` Bridges -/

/-- Full open-step pure postcondition returned by `nontrivial_free(g0.metaAddr, idx)` on vacated
    state `st`, matching ARM64's `NontrivialFreeCallPost` plus `X86VaBounds` and `AllocatorExtraInv`
    auxiliary fields. -/
public structure NontrivialFreeCallPost (st : Pure.MallocngState) (g0 : Pure.GroupDesc)
    (st' : Pure.MallocngState) (unmapPages : Nat) : Prop where
  inv : Pure.MallocngStateInv st'
  vaBounds : X86VaBounds st'
  pool_inv : ∀ k, Pure.PoolStructInvWithInFlight st k → Pure.PoolStructInvWithInFlight st' k
  allocTable_eq : st'.allocTable = st.allocTable
  metaAreas_eq : st'.metaAreas = st.metaAreas
  availMetaAreas_eq : st'.availMetaAreas = st.availMetaAreas
  availMetaAreaBrk_eq : st'.availMetaAreaBrk = st.availMetaAreaBrk
  brkStart_eq : st'.brkStart = st.brkStart
  counts_eq : UserAllocCountsEq st' st
  next_avail : st'.nextGroupId = st.nextGroupId ∧ st'.availMetaCount = st.availMetaCount
  groups_ring_len :
    st'.groups.length + st'.freeMetaRing.length = st.groups.length + st.freeMetaRing.length
  sub_preserved : GroupsSubPreserved st'.groups st.groups
  phys_sum :
    (st'.groups.map Pure.GroupDesc.physBytes).sum + unmapPages * 4096 =
      (st.groups.map Pure.GroupDesc.physBytes).sum
  mmap_unmap : g0.sc = Pure.MMAP_SC →
    unmapPages = g0.mapPages ∧ ∀ g' ∈ st'.groups, g'.groupId ≠ g0.groupId
  singleton_short_unmap :
    g0.sc < 48 ∧ g0.lastIdx = 0 ∧ 0 < g0.mapPages ∧ g0.stride < Pure.sizeClassStride g0.sc →
      unmapPages = g0.mapPages
  large_last_unmap :
    Pure.PoolStructInv st →
      39 ≤ g0.sc ∧ g0.sc < 48 ∧ 0 < g0.mapPages ∧ g0.userAllocCount = 0 →
      unmapPages = g0.mapPages
  unmapped_erased :
    0 < unmapPages →
      ∃ g ∈ st.groups, 0 < g.mapPages ∧ unmapPages = g.mapPages ∧
        ∀ g' ∈ st'.groups, g'.groupId ≠ g.groupId

/-- Open-step `FnSpec` for `nontrivial_free(g, i)` carrying `NontrivialFreeCallPost` and exact
    `unmapPages * 4096` return length (`miLen`). -/
@[expose] public def nontrivialFreeOpenStepFnSpec (vg : VaGranularity) (pl : LinkPlacement)
    (physAvail slotsAvail : Nat) (st1 : Pure.MallocngState) (gPos idx : Nat)
    (hgPos : gPos < st1.groups.length) (gMeta : BitVec 64)
    (stackNeed : Nat := 0) : FnSpec :=
  nontrivialFreeGenFnSpec vg pl physAvail slotsAvail st1 gPos idx gMeta
    (fun st' miLen =>
      ∃ unmapPages : Nat,
        miLen = BitVec.ofNat 64 (unmapPages * 4096) ∧
        unmapPages * 4096 < 2 ^ 64 ∧
        NontrivialFreeCallPost st1 (st1.groups[gPos]'hgPos) st' unmapPages)
    stackNeed

/-- Postcondition of `nontrivialFreeOpenStepFnSpec` for `(miBase, miLen)` return values. -/
@[expose] public def nfPostStep (vg : VaGranularity) (pl : LinkPlacement)
    (physAvail slotsAvail : Nat) (st1 : Pure.MallocngState) (gPos : Nat)
    (hgPos : gPos < st1.groups.length) (rets : List Val) : X86.SepProp :=
  (nontrivialFreeOpenStepFnSpec vg pl physAvail slotsAvail st1 gPos 0 hgPos 0#64 0).spec.post [] rets

public theorem nfPostStep_eq (vg : VaGranularity) (pl : LinkPlacement)
    (physAvail slotsAvail : Nat) (st1 : Pure.MallocngState)
    (gPos idx : Nat) (hgPos : gPos < st1.groups.length) (gMeta : BitVec 64)
    (sn : Nat) (args rets : List Val) :
    (nontrivialFreeOpenStepFnSpec vg pl physAvail slotsAvail st1 gPos idx hgPos gMeta sn).spec.post
        args rets =
      nfPostStep vg pl physAvail slotsAvail st1 gPos hgPos rets := rfl

private theorem list_filter_mapPages_set_eq (gs : List Pure.GroupDesc) {i : Nat}
    (hi : i < gs.length) (x : Pure.GroupDesc) (hmp : x.mapPages = (gs[i]'hi).mapPages) :
    ((gs.set i x).filter (fun g => decide (0 < g.mapPages))).length =
      (gs.filter (fun g => decide (0 < g.mapPages))).length := by
  induction gs generalizing i with
  | nil => nomatch hi
  | cons a tl ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.filter_cons]
      simp only [List.getElem_cons_zero] at hmp
      rw [hmp]
      cases decide (0 < a.mapPages) <;> simp
    | succ k =>
      simp only [List.set_cons_succ, List.filter_cons]
      have hih := ih (Nat.lt_of_succ_lt_succ hi) (by simpa using hmp)
      cases decide (0 < a.mapPages) <;> simp [hih]

private theorem slotUserAllocCount_set_free_sub (xs : List Pure.SlotStatus) {i aid req off : Nat}
    (hi : i < xs.length) (hs : xs[i]'hi = .userAlloc aid req off) (hdr : Option (BitVec 8 × BitVec 16)) :
    ((xs.set i (.free hdr)).map Pure.slotUserAllocCount).sum + 1 =
      (xs.map Pure.slotUserAllocCount).sum := by
  induction xs generalizing i with
  | nil => nomatch hi
  | cons x tl ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hs
      simp [List.set_cons_zero, hs, Pure.slotUserAllocCount]; omega
    | succ k =>
      simp only [List.getElem_cons_succ] at hs
      have hih := ih (Nat.lt_of_succ_lt_succ hi) hs
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
      omega

/-- Lift `NontrivialFreeCallPost` on vacated state `st1 = vacateSlotState st gPos idx (vacatedHdr3 off)`
    to `FreeBlockOpenPost st gPos idx allocId req off st' unmapPages`. -/
public theorem freeBlockOpenPost_of_nontrivialFree {st st' : Pure.MallocngState}
    {gPos idx allocId req off unmapPages : Nat}
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hgPos1 : gPos < (Pure.vacateSlotState st gPos idx (vacatedHdr3 off)).groups.length)
    (hcall : NontrivialFreeCallPost (Pure.vacateSlotState st gPos idx (vacatedHdr3 off))
      ((Pure.vacateSlotState st gPos idx (vacatedHdr3 off)).groups[gPos]'hgPos1) st' unmapPages) :
    FreeBlockOpenPost st gPos idx allocId req off st' unmapPages := by
  let st1 := Pure.vacateSlotState st gPos idx (vacatedHdr3 off)
  let g0 := st.groups[gPos]'hgPos
  let g1 := st1.groups[gPos]'hgPos1
  have hVacPure := Pure.vacateUserAlloc_inv (vacatedHdr3 off) hinv hgPos hidx hsl
  have hst1_eq : st1 = { st with
      groups := st.groups.set gPos { g0 with slots := g0.slots.set idx (.free (some (vacatedHdr3 off))) } } := by
    dsimp only [st1, Pure.vacateSlotState]; rw [List.getElem?_eq_getElem hgPos]
  have hg1_eq : g1 = { g0 with slots := g0.slots.set idx (.free (some (vacatedHdr3 off))) } := by
    dsimp only [g1]; simp [hst1_eq, List.getElem_set_self]
  have hphys1 : (st1.groups.map Pure.GroupDesc.physBytes).sum =
      (st.groups.map Pure.GroupDesc.physBytes).sum := by
    rw [hst1_eq]; exact list_map_sum_set_eq_base Pure.GroupDesc.physBytes st.groups hgPos _ rfl
  have hnd1 : (st1.groups.map Pure.GroupDesc.groupId).Nodup := by
    have hnd : (st.groups.map Pure.GroupDesc.groupId).Nodup :=
      hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hst1_eq]
    have hmap : (st.groups.set gPos { g0 with slots := g0.slots.set idx (.free (some (vacatedHdr3 off))) }).map
        Pure.GroupDesc.groupId = st.groups.map Pure.GroupDesc.groupId :=
      Pure.map_set_eq_of_eq Pure.GroupDesc.groupId st.groups gPos hgPos _ rfl
    rwa [hmap]
  have hnd' : (st'.groups.map Pure.GroupDesc.groupId).Nodup :=
    hcall.inv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmap_cnt1 : (st1.groups.filter (fun g => decide (0 < g.mapPages))).length =
      (st.groups.filter (fun g => decide (0 < g.mapPages))).length := by
    rw [hst1_eq]
    exact list_filter_mapPages_set_eq st.groups hgPos _ rfl
  have hg1_sc : g1.sc = g0.sc := by rw [hg1_eq]
  have hg1_mp : g1.mapPages = g0.mapPages := by rw [hg1_eq]
  have hg1_id : g1.groupId = g0.groupId := by rw [hg1_eq]
  have hg1_li : g1.lastIdx = g0.lastIdx := by rw [hg1_eq]
  have hg1_str : g1.stride = g0.stride := by rw [hg1_eq]; rfl
  have hmmap_eq : g0.sc = Pure.MMAP_SC →
      unmapPages = g0.mapPages ∧ ∀ g' ∈ st'.groups, g'.groupId ≠ g0.groupId := fun hsc => by
    have h := hcall.mmap_unmap (by change g1.sc = Pure.MMAP_SC; rw [hg1_sc]; exact hsc)
    change unmapPages = g1.mapPages ∧ ∀ g' ∈ st'.groups, g'.groupId ≠ g1.groupId at h
    rwa [hg1_mp, hg1_id] at h
  refine
    { hgPos := hgPos
      inv := hcall.inv
      pool_inv := fun hp => by
        have hv := Pure.PoolStructInv_vacateSlot (vacatedHdr3 off) hp hgPos hidx hsl
        exact Pure.PoolStructInvWithInFlight_zero_iff.mp
          (hcall.pool_inv 0 (Pure.PoolStructInvWithInFlight_zero_iff.mpr hv.1))
      allocTable_eq := hcall.allocTable_eq.trans hVacPure.2.1
      meta_next :=
        ⟨by rw [hcall.metaAreas_eq]; change st1.metaAreas.length = st.metaAreas.length; rw [hst1_eq],
         by rw [hcall.next_avail.1]; change st1.nextGroupId = st.nextGroupId; rw [hst1_eq]⟩
      meta_budget_eq := by
        have hgl : st'.groups.length + st'.freeMetaRing.length =
            st1.groups.length + st1.freeMetaRing.length := hcall.groups_ring_len
        have hav : st'.availMetaCount = st1.availMetaCount := hcall.next_avail.2
        have h1 : st1.groups.length = st.groups.length := by rw [hst1_eq]; simp
        have h2 : st1.freeMetaRing.length = st.freeMetaRing.length := by rw [hst1_eq]
        have h3 : st1.availMetaCount = st.availMetaCount := by rw [hst1_eq]
        omega
      vac_counts_sub := ⟨hcall.counts_eq, hcall.sub_preserved⟩
      phys_sum := by rw [hcall.phys_sum, hphys1]
      mapped_count_eq := by
        rw [← hmap_cnt1]
        exact mapped_count_of_sub_erased hnd' hnd1 hcall.sub_preserved hcall.phys_sum
          hcall.unmapped_erased
      mmap_and_refund := ⟨hmmap_eq, freePhysRefund_le_unmap hinv hgPos hidx hsl (fun h => (hmmap_eq h).1)⟩
      singleton_short_unmap := fun h => by
        have h1 : unmapPages = g1.mapPages := hcall.singleton_short_unmap
          ⟨by rw [hg1_sc]; exact h.1, by rw [hg1_li]; exact h.2.1,
           by rw [hg1_mp]; exact h.2.2.1, by rw [hg1_str, hg1_sc]; exact h.2.2.2⟩
        rwa [hg1_mp] at h1
      large_last_unmap := fun hp ⟨h39, h48, hua1⟩ => by
        have hmp0 : 0 < g0.mapPages := by
          by_cases hm0 : g0.mapPages = 0
          · have hnb := hp.nested_sc_bound g0 (List.getElem_mem hgPos) hm0
            have h39' : 39 ≤ g0.sc := h39
            omega
          · omega
        have hv := Pure.PoolStructInv_vacateSlot (vacatedHdr3 off) hp hgPos hidx hsl
        have hua1_0 : g1.userAllocCount = 0 := by
          have h := slotUserAllocCount_set_free_sub g0.slots hidx hsl (some (vacatedHdr3 off))
          have hua1' : (g0.slots.map Pure.slotUserAllocCount).sum = 1 := hua1
          change (g1.slots.map Pure.slotUserAllocCount).sum = 0
          rw [hg1_eq]; dsimp only; omega
        have hres : unmapPages = g1.mapPages := hcall.large_last_unmap hv.1
          ⟨by rw [hg1_sc]; exact h39, by rw [hg1_sc]; exact h48,
           by rw [hg1_mp]; exact hmp0, hua1_0⟩
        exact ⟨hmp0, by rwa [hg1_mp] at hres⟩
      unmapped_erased := hcall.unmapped_erased }

/-- Fast-path (`g.freedMask ≠ 0`, non-all-free) construction of `FreeBlockOpenPost` with
    `unmapPages = 0`. -/
public theorem freeBlockOpenPost_of_fastPath {st : Pure.MallocngState}
    {gPos idx allocId req off : Nat}
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hFm : (st.groups[gPos]'hgPos).freedMask ≠ 0#32)
    (hNotAll : (((st.groups[gPos]'hgPos).availMask ||| (st.groups[gPos]'hgPos).freedMask) |||
      (1#32 <<< idx)) ≠ Pure.fullSlotMask32 (st.groups[gPos]'hgPos).lastIdx)
    (hinv2 : Pure.MallocngStateInv
      (Pure.markVacatedSlotFreedState (Pure.vacateSlotState st gPos idx (vacatedHdr3 off)) gPos idx)) :
    FreeBlockOpenPost st gPos idx allocId req off
      (Pure.markVacatedSlotFreedState (Pure.vacateSlotState st gPos idx (vacatedHdr3 off)) gPos idx) 0 := by
  let st1 := Pure.vacateSlotState st gPos idx (vacatedHdr3 off)
  let st2 := Pure.markVacatedSlotFreedState st1 gPos idx
  let g0 := st.groups[gPos]'hgPos
  have hVacPure := Pure.vacateUserAlloc_inv (vacatedHdr3 off) hinv hgPos hidx hsl
  have hst1_eq : st1 = { st with
      groups := st.groups.set gPos { g0 with slots := g0.slots.set idx (.free (some (vacatedHdr3 off))) } } := by
    dsimp only [st1, Pure.vacateSlotState]; rw [List.getElem?_eq_getElem hgPos]
  have hgPos1 : gPos < st1.groups.length := by rw [hst1_eq]; simp [hgPos]
  let g1 := st1.groups[gPos]'hgPos1
  have hg1_eq : g1 = { g0 with slots := g0.slots.set idx (.free (some (vacatedHdr3 off))) } := by
    dsimp only [g1]; simp [hst1_eq, List.getElem_set_self]
  let g2 : Pure.GroupDesc := { g1 with freedMask := g1.freedMask ||| (1#32 <<< idx) }
  have hst2_eq : st2 = { st1 with groups := st1.groups.set gPos g2 } := by
    dsimp only [st2, Pure.markVacatedSlotFreedState]; rw [List.getElem?_eq_getElem hgPos1]
  have hgw0 := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g0 (List.getElem_mem hgPos)
  obtain ⟨_, _, _, _, _, _, _, _, _, hmmap_wf, _, _, _, _, _, _, hsl_len,
    _, _, _, hfm_bnd, _, _, hsl_wf⟩ := hgw0
  have hLastNe0 : g0.lastIdx ≠ 0 := by
    intro h0
    have hidx' : idx < g0.slots.length := hidx
    have hidx0 : idx = 0 := by omega
    have hsw := hsl_wf idx hidx
    rw [hsl] at hsw
    have hbit0 : (g0.availMask ||| g0.freedMask).getLsbD 0 = false := by
      have h1 := hsw.1; rw [hidx0] at h1
      cases hb : (g0.availMask ||| g0.freedMask).getLsbD 0 with
      | false => rfl
      | true => rw [hb] at h1; simp at h1
    have hfm_bit : g0.freedMask.getLsbD 0 = false := by
      rw [BitVec.getLsbD_or] at hbit0
      cases hf : g0.freedMask.getLsbD 0 with
      | false => rfl
      | true => rw [hf] at hbit0; simp at hbit0
    rw [h0] at hfm_bnd
    simp only [Nat.zero_add, Nat.pow_one] at hfm_bnd
    have htb : g0.freedMask.toNat.testBit 0 = false := by
      simpa [BitVec.getLsbD_eq_getElem, BitVec.getElem_eq_testBit_toNat] using hfm_bit
    have hmod : g0.freedMask.toNat % 2 = 0 := by
      rw [Nat.testBit_zero] at htb; simp at htb; exact htb
    exact hFm (BitVec.eq_of_toNat_eq (by change g0.freedMask.toNat = 0; omega))
  have hsc_ne_mmap : g0.sc ≠ Pure.MMAP_SC := fun h63 => hLastNe0 (hmmap_wf h63).1
  have hNotAll2 : g2.isAllFree = false := by
    unfold Pure.GroupDesc.isAllFree
    rw [beq_eq_false_iff_ne]
    intro heq
    apply hNotAll
    have : (g0.availMask ||| g0.freedMask) ||| (1#32 <<< idx) = g2.freedMask ||| g2.availMask := by
      dsimp only [g2]; rw [hg1_eq]; dsimp only
      apply BitVec.eq_of_getLsbD_eq; intro j _
      simp only [BitVec.getLsbD_or]
      cases g0.availMask.getLsbD j <;> cases g0.freedMask.getLsbD j <;>
        cases (1#32 <<< idx).getLsbD j <;> rfl
    rw [this]
    have hl : g2.lastIdx = g0.lastIdx := by dsimp only [g2]; rw [hg1_eq]
    rwa [hl] at heq
  have hFree2 : ∀ k, Pure.PoolStructInvWithInFlight st1 k → Pure.PoolStructInvWithInFlight st2 k := fun k hp1 => by
    have h := Pure.PoolStructInvWithInFlight_freeSlotInGroup_notAllFree (idx := idx) hp1 hgPos1 hNotAll2
    simpa [st2, markVacatedSlotFreedState_eq_freeSlotInGroupState] using h.1
  have hCounts2 : UserAllocCountsEq st2 st1 := by
    refine ⟨?_, ?_, fun gidLo => ?_⟩
    · simp only [Pure.slottedUserAllocCount]; rw [hst2_eq]
      exact list_filter_map_sum_set_eq _ _ st1.groups hgPos1 g2 rfl rfl
    · simp only [Pure.mmap63UserAllocCount]; rw [hst2_eq]
      exact list_filter_map_sum_set_eq _ _ st1.groups hgPos1 g2 rfl rfl
    · simp only [Pure.slottedUserAllocCountAfter]; rw [hst2_eq]
      exact list_filter_map_sum_set_eq _ _ st1.groups hgPos1 g2 rfl rfl
  have hPhys2 : (st2.groups.map Pure.GroupDesc.physBytes).sum =
      (st.groups.map Pure.GroupDesc.physBytes).sum := by
    have hp1 : (st1.groups.map Pure.GroupDesc.physBytes).sum = (st.groups.map Pure.GroupDesc.physBytes).sum := by
      rw [hst1_eq]; exact list_map_sum_set_eq_base Pure.GroupDesc.physBytes st.groups hgPos _ rfl
    have hp2 : (st2.groups.map Pure.GroupDesc.physBytes).sum = (st1.groups.map Pure.GroupDesc.physBytes).sum := by
      rw [hst2_eq]; exact list_map_sum_set_eq_base Pure.GroupDesc.physBytes st1.groups hgPos1 g2 rfl
    exact hp2.trans hp1
  have hAlloc2 : st2.allocTable = st1.allocTable := by
    funext k; unfold Pure.MallocngState.allocTable; rw [hst2_eq]
    dsimp only
    have hfind : (st1.groups.set gPos g2).findSome? (Pure.groupAllocHit · k) =
        st1.groups.findSome? (Pure.groupAllocHit · k) := by
      have hgo : ∀ (gs : List Pure.GroupDesc) (i : Nat) (hi : i < gs.length) (x : Pure.GroupDesc),
          Pure.groupAllocHit x k = Pure.groupAllocHit (gs[i]'hi) k →
          (gs.set i x).findSome? (Pure.groupAllocHit · k) =
          gs.findSome? (Pure.groupAllocHit · k) := by
        intro gs i hi x hx
        induction gs generalizing i with
        | nil => nomatch hi
        | cons a tl ih =>
          cases i with
          | zero => simp [List.findSome?_cons, hx]
          | succ m =>
            simp only [List.set_cons_succ, List.findSome?_cons]
            rw [ih m (Nat.lt_of_succ_lt_succ hi) hx]
      exact hgo st1.groups gPos hgPos1 g2 (by unfold Pure.groupAllocHit; rfl)
    rw [hfind]
  have hMapCnt : (st2.groups.filter (fun g => decide (0 < g.mapPages))).length =
      (st.groups.filter (fun g => decide (0 < g.mapPages))).length := by
    have h2 : (st2.groups.filter (fun g => decide (0 < g.mapPages))).length =
        (st1.groups.filter (fun g => decide (0 < g.mapPages))).length := by
      rw [hst2_eq]; exact list_filter_mapPages_set_eq st1.groups hgPos1 g2 rfl
    have h1 : (st1.groups.filter (fun g => decide (0 < g.mapPages))).length =
        (st.groups.filter (fun g => decide (0 < g.mapPages))).length := by
      rw [hst1_eq]; exact list_filter_mapPages_set_eq st.groups hgPos _ rfl
    exact h2.trans h1
  refine
    { hgPos := hgPos
      inv := hinv2
      pool_inv := fun hp => by
        have hv := Pure.PoolStructInv_vacateSlot (vacatedHdr3 off) hp hgPos hidx hsl
        exact Pure.PoolStructInvWithInFlight_zero_iff.mp
          (hFree2 0 (Pure.PoolStructInvWithInFlight_zero_iff.mpr hv.1))
      allocTable_eq := hAlloc2.trans hVacPure.2.1
      meta_next :=
        ⟨by change st2.metaAreas.length = st.metaAreas.length; rw [hst2_eq, hst1_eq],
         by change st2.nextGroupId = st.nextGroupId; rw [hst2_eq, hst1_eq]⟩
      meta_budget_eq := by
        change st2.groups.length + st2.freeMetaRing.length + st2.availMetaCount =
          st.groups.length + st.freeMetaRing.length + st.availMetaCount
        rw [hst2_eq, hst1_eq]; simp
      vac_counts_sub := ⟨hCounts2, GroupsSubPreserved_markVacatedSlotFreed st1 gPos idx⟩
      phys_sum := by simpa using hPhys2
      mapped_count_eq := by simpa using hMapCnt
      mmap_and_refund := ⟨fun h63 => absurd h63 hsc_ne_mmap,
        freePhysRefund_le_unmap hinv hgPos hidx hsl (fun h63 => absurd h63 hsc_ne_mmap)⟩
      singleton_short_unmap := fun ⟨_, h0, _, _⟩ => absurd h0 hLastNe0
      large_last_unmap := fun hp ⟨h39, h48, hua1⟩ => by
        have hv := Pure.PoolStructInv_vacateSlot (vacatedHdr3 off) hp hgPos hidx hsl
        have hp2 : Pure.PoolStructInv st2 :=
          Pure.PoolStructInvWithInFlight_zero_iff.mp
            (hFree2 0 (Pure.PoolStructInvWithInFlight_zero_iff.mpr hv.1))
        have hg2_mem : g2 ∈ st2.groups := by
          rw [hst2_eq]; exact List.mem_of_getElem (i := gPos) (h := by simp [hgPos1]) (by simp)
        have hua2 : g2.userAllocCount = 0 := by
          have h := slotUserAllocCount_set_free_sub g0.slots hidx hsl (some (vacatedHdr3 off))
          have hua1' : (g0.slots.map Pure.slotUserAllocCount).sum = 1 := hua1
          change (g2.slots.map Pure.slotUserAllocCount).sum = 0
          dsimp only [g2]; rw [hg1_eq]; dsimp only; omega
        have h39' : 39 ≤ g2.sc := by dsimp only [g2]; rw [hg1_eq]; exact h39
        exact False.elim (large_last_unmap_absurd hinv2 hp2 hg2_mem h39' hua2 hNotAll2)
      unmapped_erased := fun h => by omega }

/-- Open-step `FnSpec` for `__libc_free(p)` exposing `FreeBlockOpenPost` and full
    `(unmapPages * 4096, if 0 < unmapPages then vmaTokenSlotCost vg (unmapPages * 4096) else 0)`
    refund into `MallocngHeapInv`. -/
@[expose] public def libcFreeOpenStepFnSpec (vg : VaGranularity) (pl : LinkPlacement)
    (tp : BitVec 64) (physAvail slotsAvail : Nat)
    (st : Pure.MallocngState) (gPos idx aid req offUnits : Nat)
    (hgPos : gPos < st.groups.length) (stackNeed : Nat := 0) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := some tp
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 p :: _ =>
          let g := st.groups[gPos]'hgPos
          ⌜p = g.slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits) ∧
            ∃ hidx : idx < g.slots.length, g.slots[idx]'hidx = .userAlloc aid req offUnits⌝ ∗
          X86.ptsToUninit p req ∗
          MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
          ErrnoOwn tp
        | _ => ⌜False⌝
      post := fun _ _ =>
        ∃ₛ (st2 : Pure.MallocngState) (unmapPages : Nat),
          ⌜FreeBlockOpenPost st gPos idx aid req offUnits st2 unmapPages ∧
            X86VaBounds st2 ∧
            st2.metaAreas = st.metaAreas ∧
            st2.availMetaAreas = st.availMetaAreas ∧
            st2.availMetaAreaBrk = st.availMetaAreaBrk ∧
            st2.brkStart = st.brkStart⌝ ∗
          MallocngHeapInv x86VmResources vg pl
            (physAvail + unmapPages * 4096)
            (slotsAvail + if 0 < unmapPages then AtomSep.vmaTokenSlotCost vg (unmapPages * 4096) else 0)
            st2 ∗
          ErrnoOwn tp }

/-- Open-step proof of `__libc_free(p)` parameterized by an open-step `nontrivial_free` spec:
    discharges both the fast path (`freeBlockOpenPost_of_fastPath`) and the slow path
    (`freeBlockOpenPost_of_nontrivialFree`) with exact `unmapPages` physical + VA-slot refunds. -/
public theorem libc_free_open_step_fnSpecAt {runCfg : X86.RunCfg}
    {vg : VaGranularity} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {tp : BitVec 64} {physAvail slotsAvail calleeStack : Nat}
    {st : Pure.MallocngState}
    {gPos idx aid req offUnits : Nat} (hgPos : gPos < st.groups.length)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hPl : MallocngX86Placement pl)
    (hCode : ctx ⊢ X86.ObjLink.CodeAtomLoaded libc_freeAtom pl)
    (hRodata : ctx ⊢ X86.ObjLink.RODataAtomLoaded malloc_size_classesAtom pl)
    (hMt : ctx ⊢ X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hCtxDef : pl.isUndefWeakTarget (.sym "__malloc_context" false) = false)
    (hScDef : pl.isUndefWeakTarget (.sym "__malloc_size_classes" false) = false)
    (hLibcDef : pl.isUndefWeakTarget (.sym "__libc" false) = false)
    (hLockDataDef : pl.isUndefWeakTarget (.sym "__malloc_lock" false) = false)
    (hNtfDef : pl.isUndefWeakTarget (.atom { unit := "mallocng_free", idx := 3 } 0) = false)
    (hUnlockDef : pl.isUndefWeakTarget (.sym "__unlock" false) = false)
    (hErrnoDef : pl.isUndefWeakTarget (.sym "___errno_location" false) = false)
    (hMunmapDef : pl.isUndefWeakTarget (.sym "munmap" false) = false)
    (hLockFnDef : pl.isUndefWeakTarget (.sym "__lock" false) = false)
    (hNtf :
      let st1 := Pure.vacateSlotState st gPos idx (vacatedHdr3 offUnits)
      have hgPos1 : gPos < st1.groups.length := by
        dsimp only [st1, Pure.vacateSlotState]; rw [List.getElem?_eq_getElem hgPos]; simp [hgPos]
      FnSpecAt runCfg (pl.atomAddr { unit := "mallocng_free", idx := 3 }) ctx
        { nontrivialFreeOpenStepFnSpec vg pl physAvail slotsAvail st1 gPos idx hgPos1
            (st.groups[gPos]'hgPos).metaAddr calleeStack with tls := some tp })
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
  have hgPos1 : gPos < st1.groups.length := by
    dsimp only [st1, Pure.vacateSlotState]; rw [List.getElem?_eq_getElem hgPos]; simp [hgPos]
  have hst1_aux : st1.metaAreas = st.metaAreas ∧ st1.availMetaAreas = st.availMetaAreas ∧
      st1.availMetaAreaBrk = st.availMetaAreaBrk ∧ st1.brkStart = st.brkStart := by
    dsimp only [st1, Pure.vacateSlotState]; rw [List.getElem?_eq_getElem hgPos]
    exact ⟨rfl, rfl, rfl, rfl⟩
  exact libc_free_open_gen_fnSpecAt hgPos
    (fun st' miLen =>
      ∃ unmapPages : Nat,
        miLen = BitVec.ofNat 64 (unmapPages * 4096) ∧
        unmapPages * 4096 < 2 ^ 64 ∧
        NontrivialFreeCallPost st1 (st1.groups[gPos]'hgPos1) st' unmapPages)
    ((libcFreeOpenStepFnSpec vg pl tp physAvail slotsAvail st gPos idx aid req offUnits hgPos
      (calleeStack + 48)).spec.post [] [])
    hNoExt hPl hCode hRodata hMt hCtxDef hScDef hLibcDef hLockDataDef hNtfDef
    hUnlockDef hErrnoDef hMunmapDef hLockFnDef hNtf hUnlock hErrno hMunmap
    (fun hinv hidx hsl hFm hNotAll => by
      let st2 := Pure.markVacatedSlotFreedState st1 gPos idx
      have hExtract : MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st2 ⊢
          (⌜Pure.MallocngStateInv st2 ∧ X86VaBounds st2⌝ ∗
           MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st2) := by
        unfold MallocngHeapInv
        refine X86.pure_sepConj_elim_left fun h =>
          X86.pure_sepConj_intro_left h (X86.pure_sepConj_intro_left h X86.Entails.rfl)
      refine X86.Entails.trans (X86.sepConj_mono_left _ hExtract) ?_
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (⌜Pure.MallocngStateInv st2 ∧ X86VaBounds st2⌝ ∗
             (MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st2 ∗ ErrnoOwn tp))) ?_
      refine X86.pure_sepConj_elim_left fun ⟨hinv2, hva2⟩ => ?_
      have hst2_aux : st2.metaAreas = st.metaAreas ∧ st2.availMetaAreas = st.availMetaAreas ∧
          st2.availMetaAreaBrk = st.availMetaAreaBrk ∧ st2.brkStart = st.brkStart := by
        dsimp only [st2, Pure.markVacatedSlotFreedState]
        rw [List.getElem?_eq_getElem hgPos1]; exact hst1_aux
      dsimp only [libcFreeOpenStepFnSpec]
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ st2)
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ 0)
      refine X86.pure_sepConj_intro_left
        ⟨freeBlockOpenPost_of_fastPath hinv hgPos hidx hsl hFm hNotAll hinv2,
         hva2, hst2_aux.1, hst2_aux.2.1, hst2_aux.2.2.1, hst2_aux.2.2.2⟩ ?_
      simp only [Nat.zero_mul, Nat.add_zero, Nat.lt_irrefl, ↓reduceIte]
      exact X86.Entails.rfl)
    (fun hinv hidx hsl st' ⟨unmapPages, hMiEq, hMiLt, hCall⟩ => by
      have hump0 : unmapPages = 0 := by
        have htoNat : (BitVec.ofNat 64 (unmapPages * 4096)).toNat = 0 := by
          rw [← hMiEq]; rfl
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMiLt] at htoNat
        omega
      subst hump0
      dsimp only [libcFreeOpenStepFnSpec]
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ st')
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ 0)
      refine X86.pure_sepConj_intro_left
        ⟨freeBlockOpenPost_of_nontrivialFree hinv hgPos hidx hsl hgPos1 hCall,
         hCall.vaBounds,
         hCall.metaAreas_eq.trans hst1_aux.1,
         hCall.availMetaAreas_eq.trans hst1_aux.2.1,
         hCall.availMetaAreaBrk_eq.trans hst1_aux.2.2.1,
         hCall.brkStart_eq.trans hst1_aux.2.2.2⟩ ?_
      simp only [Nat.zero_mul, Nat.add_zero, Nat.lt_irrefl, ↓reduceIte]
      exact X86.Entails.rfl)
    (fun hinv hidx hsl st' miLen _ hMiPos _ ⟨unmapPages, hMiEq, hMiLt, hCall⟩ => by
      have hMiNat : miLen.toNat = unmapPages * 4096 := by
        rw [hMiEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMiLt]
      have humpPos : 0 < unmapPages := by omega
      dsimp only [libcFreeOpenStepFnSpec]
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ st')
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ unmapPages)
      refine X86.pure_sepConj_intro_left
        ⟨freeBlockOpenPost_of_nontrivialFree hinv hgPos hidx hsl hgPos1 hCall,
         hCall.vaBounds,
         hCall.metaAreas_eq.trans hst1_aux.1,
         hCall.availMetaAreas_eq.trans hst1_aux.2.1,
         hCall.availMetaAreaBrk_eq.trans hst1_aux.2.2.1,
         hCall.brkStart_eq.trans hst1_aux.2.2.2⟩ ?_
      simp only [hMiNat, humpPos, ↓reduceIte]
      exact X86.Entails.rfl)

end VerifiedLibraries.MallocngX86.NontrivialFree
