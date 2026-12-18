/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import Lean
public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import ProofLib.VDec
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Runtime.AllocShims
import GeneratedLean.VDec.ProtoSessionStructCloneDecomp

/-! # `<SessionStructure as Clone>::clone` (`Protocol.SessionClone`) — VDec `0-sorry` `AbiCallOk` contracts -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionClone

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk Dfrac MachineRegs SepProp SepPersistent Entails emp ptsTo ptsToU32 ptsToU64 ptsToUninit ptsTo_append ptsToUninit_add ptsToUninit_zero sepExists_intro sepExists_elim pure_sepConj_elim_left sepConj_assoc emp_sepConj sepConj_emp)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustAllocSym rustNoAllocShimSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (unifiedRdlAllocSpec unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolSessionSerializeCtx ProtocolSessionSerializeCoreCtx protocolSessionSerializeCtx_to_core
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own VecProtoMessageKeyOwn OptProtoChainKeyOwn ProtoChainData ProtoChainOwn ProtoChainSliceOwn VecProtoChainOwn OptProtoChainOwn ProtoPendingPreKeyData OptPendingPreKeyOwn ProtoPendingKyberData OptPendingKyberOwn ProtoSessionData SessionStructureOwn)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp ofNat64_toNat ofNat64_eq_zero_iff reloc_protoChain vecU8ClonePhysCost vecU8CloneSlotsCost protoChainClonePhysCost protoChainCloneSlotsCost optChainClonePhysCost optChainCloneSlotsCost vecChainClonePhysCost vecChainCloneSlotsCost optPendingPreKeyClonePhysCost optPendingPreKeyCloneSlotsCost optPendingKyberClonePhysCost optPendingKyberCloneSlotsCost sessionStructureClonePhysCost sessionStructureCloneSlotsCost ProtoChainCloneBounded SessionStructureCloneBounded ClonedVecParts max_malloc_req_lt_pow63 clonedVecParts_empty clonedVecParts_nonempty pack_clonedVecParts pack_rustVecU8Src memcpy_u8_pure memcpy_in_rt ClonedVecChainParts pack_clonedVecChainParts ze64_trunc32)
open LibsignalBinary.Proofs.Protocol.SessionClone1 (protoChainCloneAtom protoChainCloneSym protoChainCloneSpec protoChainCloneSpec_frameX16 protoChainCloneSpec_frameX30 protoChainCloneCostSpec protoChainCloneCostSpec_frameX16 protoChainCloneCostSpec_frameX30 proto_chain_clone_atom_ok proto_chain_clone_sym_ok)
open LibsignalBinary.Proofs.Protocol.SessionClone2 (sessionStructureCloneAtom sessionStructureCloneSym chainSliceCost chainSliceCost_std_phys chainSliceCost_std_slots leBytes128_slice leBytes64_slice preKeyIdBytes optPreKeyId_eq_ptsTo)
open VDec.Lift (abiCallSpec calleeEnvOfList calleeEntryOk_abi calleeEntryOk_abi_atom)
open GeneratedLean.VDec.ProtoSessionStructCloneDecomp (protoSessionStructCloneIR protoSessionStructCloneMachCFG protoSessionStructCloneHints protoSessionStructClone_decompiled protoSessionStructClone_all64)

attribute [local simp] unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30 protoChainCloneCostSpec_frameX16 protoChainCloneCostSpec_frameX30

export LibsignalBinary.Proofs.Protocol.SessionClone0 (ProtoMessageKeyCloneBounded ProtoChainCloneBounded SessionStructureCloneBounded protoChainClonePhysCost protoChainCloneSlotsCost)
export LibsignalBinary.Proofs.Protocol.SessionClone0 (sessionStructureClonePhysCost sessionStructureCloneSlotsCost vecU8ClonePhysCost vecU8CloneSlotsCost)
export LibsignalBinary.Proofs.Protocol.SessionClone1 (protoChainCloneAtom protoChainCloneSym protoChainCloneSpec protoChainCloneSpec_frameX16 protoChainCloneSpec_frameX30)
export LibsignalBinary.Proofs.Protocol.SessionClone1 (proto_chain_clone_atom_ok proto_chain_clone_sym_ok)
export LibsignalBinary.Proofs.Protocol.SessionClone2 (sessionStructureCloneAtom sessionStructureCloneSym)

@[expose] def optChainCost (f : ProtoChainData → Nat) : Option ProtoChainData → Nat
  | none => 0
  | some ch => f ch
@[expose] def vecChainCost (rcBufF : Nat → Nat) (chF : ProtoChainData → Nat) (chs : List ProtoChainData) : Nat :=
  if chs.length = 0 then 0 else rcBufF (104 * chs.length) + chainSliceCost chF chs

@[expose] def sessionStructureCloneCostSpec (heap : Nat → Nat → SepProp)
    (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (ssPhys ssSlots : ProtoSessionData → Nat)
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData)
    (physAvail slotsAvail allocStackNeed : Nat) (chainStack : Nat := 208) : AbiSpec :=
  { stackNeed := (448 + chainStack) + allocStackNeed, pre := fun rb => ⌜rb.x0 = sretPtr ∧ rb.x1 = srcPtr ∧ sretPtr.toNat + 344 ≤ 2 ^ 64 ∧ SessionStructureCloneBounded sd ∧ ssPhys sd ≤ physAvail ∧ ssSlots sd ≤ slotsAvail⌝ ∗
      ptsToUninit sretPtr 344 ∗ SessionStructureOwn srcBlock srcPtr dq sd ∗ heap physAvail slotsAvail, post := fun _ _ => SessionStructureOwn dstBlock sretPtr .full sd ∗ SessionStructureOwn srcBlock srcPtr dq sd ∗
      heap (physAvail - ssPhys sd) (slotsAvail - ssSlots sd) }
#derive_abi_frames sessionStructureCloneCostSpec

@[expose] def sessionStructureCloneSpec (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec :=
  { stackNeed := 656 + allocStackNeed, pre := fun rb => ⌜rb.x0 = sretPtr ∧ rb.x1 = srcPtr ∧ sretPtr.toNat + 344 ≤ 2 ^ 64 ∧ SessionStructureCloneBounded sd ∧ sessionStructureClonePhysCost sd ≤ physAvail ∧ sessionStructureCloneSlotsCost sd ≤ slotsAvail⌝ ∗
      ptsToUninit sretPtr 344 ∗ SessionStructureOwn srcBlock srcPtr dq sd ∗ heap physAvail slotsAvail, post := fun _ _ => SessionStructureOwn dstBlock sretPtr .full sd ∗ SessionStructureOwn srcBlock srcPtr dq sd ∗
      heap (physAvail - sessionStructureClonePhysCost sd) (slotsAvail - sessionStructureCloneSlotsCost sd) }

private meta def isArithProp (ty : Lean.Expr) : Bool :=
  let h := ty.cleanupAnnotations.getAppFn
  h.isConstOf ``LE.le || h.isConstOf ``LT.lt || h.isConstOf ``GE.ge ||
  h.isConstOf ``GT.gt || h.isConstOf ``Eq || h.isConstOf ``Ne ||
  h.isConstOf ``Not || h.isConstOf ``And || h.isConstOf ``Or

private meta def fvarsOverlap (a b : Lean.FVarIdSet) : Bool :=
  a.any fun fv => b.contains fv


private meta partial def pmNatVal? (e : Lean.Expr) : Option Nat :=
  let e := e.cleanupAnnotations
  if let some n := e.rawNatLit? then some n
  else if e.isAppOfArity ``OfNat.ofNat 3 then (e.getArg! 1).rawNatLit?
  else if e.isAppOfArity ``HAdd.hAdd 6 then
    match pmNatVal? (e.getArg! 4), pmNatVal? (e.getArg! 5) with
    | some a, some b => some (a + b) | _, _ => none
  else if e.isAppOfArity ``HSub.hSub 6 then
    match pmNatVal? (e.getArg! 4), pmNatVal? (e.getArg! 5) with
    | some a, some b => some (a - b) | _, _ => none
  else if e.isAppOfArity ``HMul.hMul 6 then
    match pmNatVal? (e.getArg! 4), pmNatVal? (e.getArg! 5) with
    | some a, some b => some (a * b) | _, _ => none
  else if e.isAppOfArity ``Min.min 4 then
    match pmNatVal? (e.getArg! 2), pmNatVal? (e.getArg! 3) with
    | some a, some b => some (min a b) | _, _ => none
  else if e.isAppOfArity ``Max.max 4 then
    match pmNatVal? (e.getArg! 2), pmNatVal? (e.getArg! 3) with
    | some a, some b => some (max a b) | _, _ => none
  else none

private meta def tryClosedNat (g : Lean.MVarId) : Lean.MetaM Bool := g.withContext do
  let ty := (← Lean.instantiateMVars (← g.getType)).cleanupAnnotations
  let tryClose (prf : Lean.Expr) : Lean.MetaM Bool := do
    let saved ← Lean.saveState
    try
      if ← Lean.Meta.isDefEq (← Lean.Meta.inferType prf) ty then
        g.assign prf; return true
      else Lean.restoreState saved; return false
    catch _ => Lean.restoreState saved; return false
  let rflTrue ← Lean.Meta.mkEqRefl (Lean.mkConst ``Bool.true)
  if ty.isAppOfArity ``LE.le 4 then
    if let (some a, some b) := (pmNatVal? (ty.getArg! 2), pmNatVal? (ty.getArg! 3)) then
      if a ≤ b then
        let prf := Lean.mkApp3 (Lean.mkConst ``Nat.le_of_ble_eq_true) (ty.getArg! 2) (ty.getArg! 3) rflTrue
        if (← tryClose prf) then return true
  else if ty.isAppOfArity ``LT.lt 4 then
    if let (some a, some b) := (pmNatVal? (ty.getArg! 2), pmNatVal? (ty.getArg! 3)) then
      if a < b then
        let prf := Lean.mkApp3 (Lean.mkConst ``Nat.le_of_ble_eq_true) (Lean.mkApp (Lean.mkConst ``Nat.succ) (ty.getArg! 2)) (ty.getArg! 3) rflTrue
        if (← tryClose prf) then return true
  else if let some (_, l, r) := ty.eq? then
    if let (some a, some b) := (pmNatVal? l, pmNatVal? r) then
      if a == b then
        if (← tryClose (← Lean.Meta.mkEqRefl l)) then return true
  return false

private meta def tryRewriteEqAndClose (g : Lean.MVarId) : Lean.MetaM Bool := g.withContext do
  if (← tryClosedNat g) then return true
  let ty := (← Lean.instantiateMVars (← g.getType)).cleanupAnnotations
  let seed := (Lean.collectFVars {} ty).fvarSet
  if seed.isEmpty then return false
  let lctx ← Lean.getLCtx
  let mut eqs : Array Lean.Expr := #[]
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let dty := (← Lean.instantiateMVars decl.type).cleanupAnnotations
    if let some (_, dl, dr) := dty.eq? then
      if (pmNatVal? dr).isSome then
        let dfvs := (Lean.collectFVars {} dl).fvarSet
        if fvarsOverlap dfvs seed then
          eqs := eqs.push decl.toExpr
  if eqs.isEmpty then return false
  let saved ← Lean.saveState
  try
    let mut curG := g
    for heq in eqs do
      let res? ← curG.withContext do
        try
          let res ← curG.rewrite (← curG.getType) heq false
          let g' ← curG.replaceTargetEq res.eNew res.eqProof
          return some g'
        catch _ => return none
      if let some g' := res? then
        curG := g'
        if (← tryClosedNat curG) then return true
    Lean.restoreState saved
    return false
  catch _ =>
    Lean.restoreState saved
    return false

private meta def pmOmegaCore (g : Lean.MVarId) : Lean.MetaM Unit := do
  if (← tryRewriteEqAndClose g) then return
  if (← Lean.Meta.withReducibleAndInstances do
      let saved ← Lean.saveState
      try g.assumption; return true
      catch _ => Lean.restoreState saved; return false) then
    return
  let some g ← g.falseOrByContra | return
  g.withContext do
    let type ← g.getType
    let lctx ← Lean.getLCtx
    let mut negFVar? : Option Lean.FVarId := none
    let mut cands : Array (Lean.Expr × Lean.Expr × Lean.FVarIdSet × Bool) := #[]
    for decl in lctx do
      if decl.isImplementationDetail then continue
      negFVar? := some decl.fvarId
    let some negFVar := negFVar? | throwError "pm_omega: empty context"
    let negExpr := Lean.mkFVar negFVar
    let negTy ← Lean.instantiateMVars (← Lean.Meta.inferType negExpr)
    let seed0 := (Lean.collectFVars {} negTy).fvarSet
    let mut ignoreSet : Lean.FVarIdSet := {}
    for decl in lctx do
      if decl.isImplementationDetail then continue
      let s := decl.userName.toString
      if s == "onExit" || s == "pl" || s == "ctx" || s == "F" || s == "K" || s == "m" || s == "B" || s == "R" || s == "ab" || s == "retQ" || s == "abortPre" || s == "callocStack" || s == "hk" || s == "block" || s == "heap" || s == "bs" || s == "deps" || s == "mode" || s == "dq" || s == "tailPost" || s == "curM" || s == "curF" || s == "cur" || s == "rest" || s == "rest0" || s == "bp" || s == "sp" || s == "dp" || s == "mp" || s == "bl" || s == "msgPtr" || s == "bufPtrPtr" || s == "slicePtr" || s == "dataPtr" || s == "sretPtr" || s == "srcPtr" || s == "sd" || s == "Frame" || s == "post" || s == "rb" || s == "rb0" then
        ignoreSet := ignoreSet.insert decl.fvarId
    let seedTight := seed0.foldl (init := ({} : Lean.FVarIdSet)) fun acc fv =>
      if ignoreSet.contains fv then acc else acc.insert fv
    for decl in lctx do
      if decl.isImplementationDetail || decl.fvarId == negFVar then continue
      let nmStr := decl.userName.toString
      if nmStr.startsWith "hcb_sc" then continue
      let ty ← Lean.instantiateMVars decl.type
      if !(← Lean.Meta.isProp ty) then continue
      if !isArithProp ty then continue
      let fvs := (Lean.collectFVars {} ty).fvarSet
      let isAnd := ty.cleanupAnnotations.getAppFn.isConstOf ``And
      cands := cands.push (decl.toExpr, ty, fvs, !isAnd)
    let tryFacts (facts : List Lean.Expr) : Lean.MetaM Bool := do
      let saved ← Lean.saveState
      try
        let g' ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar type
        Lean.Elab.Tactic.Omega.omega facts g'.mvarId! {}
        let prf ← Lean.instantiateMVars g'
        g.assign prf
        return true
      catch _ =>
        Lean.restoreState saved
        return false
    if (← tryFacts [negExpr]) then return
    let mut t1aRaw : Array (Lean.Expr × Lean.FVarIdSet × Nat) := #[]
    let mut t1b : Array Lean.Expr := #[negExpr]
    let mut fvs1 := seedTight
    for (e, ty, fvs, nonAnd) in cands do
      if fvarsOverlap fvs seedTight then
        t1b := t1b.push e
        if nonAnd then t1aRaw := t1aRaw.push (e, fvs, ty.approxDepth.toNat)
        fvs1 := fvs.foldl (init := fvs1) fun acc fv => if ignoreSet.contains fv then acc else acc.insert fv
    let t1aSorted := t1aRaw.qsort (fun a b => a.2.2 < b.2.2)
    -- Tier 0.5: single-fact omega (minimal kernel certificate!)
    for (e, _, _) in t1aSorted do
      if (← tryFacts [negExpr, e]) then return
    -- Tier 0.6: facts whose non-ignored fvars are a subset of seedTight
    let mut tSub : Array Lean.Expr := #[negExpr]
    for (e, fvs, _) in t1aSorted do
      let allIn := fvs.all fun fv => ignoreSet.contains fv || seedTight.contains fv
      if allIn then tSub := tSub.push e
    if tSub.size > 2 && tSub.size ≤ t1aSorted.size && (← tryFacts tSub.toList) then return
    -- Tier 0.75: 2-fact omega (bounded to first 10 simplest facts -> at most 45 pairs)
    let lim := min t1aSorted.size 4
    for i in [:lim] do
      for j in [i+1:lim] do
        if (← tryFacts [negExpr, t1aSorted[i]!.1, t1aSorted[j]!.1]) then return
    let t1a := #[negExpr] ++ t1aSorted.map (·.1)
    if t1a.size > 1 && (← tryFacts t1a.toList) then return
    if t1b.size > t1a.size && (← tryFacts t1b.toList) then return
    let mut t2 : Array Lean.Expr := #[negExpr]
    for (e, _, fvs, _) in cands do
      if fvarsOverlap fvs fvs1 then
        t2 := t2.push e
    if t2.size > t1b.size && (← tryFacts t2.toList) then return
    let mut t3 : Array Lean.Expr := #[negExpr]
    for (e, _, fvs, _) in cands do
      if fvarsOverlap fvs seed0 || fvarsOverlap fvs fvs1 then
        t3 := t3.push e
    if t3.size > 1 && (← tryFacts t3.toList) then return
    let allFacts := #[negExpr] ++ cands.map (·.1)
    if (← tryFacts allFacts.toList) then return
    let allHyps := (← Lean.getLocalHyps).toList
    let g' ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar type
    Lean.Elab.Tactic.Omega.omega allHyps g'.mvarId! {}
    g.assign (← Lean.instantiateMVars g')

local elab "pm_omega" : tactic => Lean.Elab.Tactic.liftMetaFinishingTactic pmOmegaCore

private theorem bv_add_assoc_eq (x a b c : BitVec 64) (h : a + b = c) : (x + a) + b = x + c := by
  rw [BitVec.add_assoc, h]

private theorem bv_add_congr_left {a b c : BitVec 64} (h : a = b) : a + c = b + c :=
  congrArg (· + c) h

private theorem bv_add3_eq (x a b d c : BitVec 64) (h : a + b + d = c) :
    ((x + a) + b) + d = x + c := by
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc a b d, h]

private theorem bv_add2_eq_add2 (x a b c d e : BitVec 64) (h1 : a + b = e) (h2 : c + d = e) :
    (x + a) + b = (x + c) + d := by
  rw [BitVec.add_assoc, h1, BitVec.add_assoc, h2]

private theorem bv_add_sub_eq (x a b c : BitVec 64) (h : a - b = c) : (x + a) - b = x + c := by
  subst h; bv_omega

private theorem bv_sub_eq_sub_add (x a b c : BitVec 64) (h : b - c = a) : x - a = (x - b) + c := by
  subst h; bv_omega

private theorem nat_add_le_of_assoc {a b c d : Nat} (h : a + (b + c) ≤ d) : a + b + c ≤ d := by
  rw [Nat.add_assoc]; exact h

private theorem ab_bnd0 {x : BitVec 64} {bound sz : Nat}
    (hx : x.toNat + bound ≤ 2 ^ 64) (hle : Nat.ble sz bound = true) :
    x.toNat + sz ≤ 2 ^ 64 := by
  have h := Nat.le_of_ble_eq_true hle; omega

private theorem ab_bnd {x : BitVec 64} {bound off sz : Nat}
    (hx : x.toNat + bound ≤ 2 ^ 64) (hle : Nat.ble (off + sz) bound = true) :
    (x + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have h := Nat.le_of_ble_eq_true hle
  have hxlt := x.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  by_cases h1 : off < 2 ^ 64
  · rw [Nat.mod_eq_of_lt h1]
    by_cases h2 : x.toNat + off < 2 ^ 64
    · rw [Nat.mod_eq_of_lt h2]; omega
    · have : sz = 0 := by omega
      subst this; exact Nat.le_of_lt (Nat.mod_lt _ (by decide))
  · have : sz = 0 := by omega
    subst this; exact Nat.le_of_lt (Nat.mod_lt _ (by decide))

private theorem ab_bnd2 {x : BitVec 64} {bound a b sz : Nat}
    (hx : x.toNat + bound ≤ 2 ^ 64) (hle : Nat.ble (a + b + sz) bound = true) :
    (x + BitVec.ofNat 64 a + BitVec.ofNat 64 b).toNat + sz ≤ 2 ^ 64 := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact ab_bnd hx hle

private theorem ab_bnd3 {x : BitVec 64} {bound a b c sz : Nat}
    (hx : x.toNat + bound ≤ 2 ^ 64) (hle : Nat.ble (a + b + c + sz) bound = true) :
    (x + BitVec.ofNat 64 a + BitVec.ofNat 64 b + BitVec.ofNat 64 c).toNat + sz ≤ 2 ^ 64 := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
  have h := Nat.le_of_ble_eq_true hle
  exact ab_bnd hx (Nat.ble_eq.mpr (by omega))

private theorem ab_bnd_sub {x : BitVec 64} {bound d sz : Nat}
    (hle : bound ≤ x.toNat) (h1 : Nat.ble d bound = true) (h2 : Nat.ble sz d = true)
    (h3 : Nat.ble d (2 ^ 64 - 1) = true) :
    (x - BitVec.ofNat 64 d).toNat + sz ≤ 2 ^ 64 := by
  have hd_le := Nat.le_of_ble_eq_true h1
  have hsz := Nat.le_of_ble_eq_true h2
  have hd64 : d < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_of_ble_eq_true h3) (by decide)
  have hxlt := x.isLt
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd64]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd64]
  omega

private theorem ab_bnd_sub_add {x : BitVec 64} {bound d k sz : Nat}
    (hle : bound ≤ x.toNat) (h1 : Nat.ble d bound = true) (h2 : Nat.ble (k + sz) d = true)
    (h3 : Nat.ble d (2 ^ 64 - 1) = true) :
    ((x - BitVec.ofNat 64 d) + BitVec.ofNat 64 k).toNat + sz ≤ 2 ^ 64 := by
  have hsub := ab_bnd_sub hle h1 (Nat.ble_eq.mpr (Nat.le_refl d)) h3
  exact ab_bnd hsub h2

private theorem ab_bnd_sub_add2 {x : BitVec 64} {bound d k1 k2 sz : Nat}
    (hle : bound ≤ x.toNat) (h1 : Nat.ble d bound = true) (h2 : Nat.ble (k1 + k2 + sz) d = true)
    (h3 : Nat.ble d (2 ^ 64 - 1) = true) :
    (((x - BitVec.ofNat 64 d) + BitVec.ofNat 64 k1) + BitVec.ofNat 64 k2).toNat + sz ≤ 2 ^ 64 := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact ab_bnd_sub_add hle h1 h2 h3

private theorem ab_al {x : BitVec 64} {m k bound off : Nat}
    (hal : x.toNat % m = 0) (hx : x.toNat + bound ≤ 2 ^ 64)
    (hkm : Nat.beq (m % k) 0 = true) (hkoff : Nat.beq (off % k) 0 = true)
    (hlt : Nat.ble (off + 1) bound = true) :
    (x + BitVec.ofNat 64 off).toNat % k = 0 := by
  have h1 := Nat.eq_of_beq_eq_true hkm
  have h2 := Nat.eq_of_beq_eq_true hkoff
  have h3 := Nat.le_of_ble_eq_true hlt
  have hxlt := x.isLt
  have hoff64 : off < 2 ^ 64 := by omega
  have hsum : x.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff64, Nat.mod_eq_of_lt hsum]
  have hxk : x.toNat % k = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h1) (Nat.dvd_of_mod_eq_zero hal))
  rw [Nat.add_mod, hxk, h2, Nat.zero_mod]

private theorem ab_al2 {x : BitVec 64} {m k bound a b : Nat}
    (hal : x.toNat % m = 0) (hx : x.toNat + bound ≤ 2 ^ 64)
    (hkm : Nat.beq (m % k) 0 = true) (hkoff : Nat.beq ((a + b) % k) 0 = true)
    (hlt : Nat.ble (a + b + 1) bound = true) :
    (x + BitVec.ofNat 64 a + BitVec.ofNat 64 b).toNat % k = 0 := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact ab_al hal hx hkm hkoff hlt

private theorem ab_al_sub {x : BitVec 64} {m k bound d : Nat}
    (hal : x.toNat % m = 0) (hle : bound ≤ x.toNat)
    (hkm : Nat.beq (m % k) 0 = true) (hkd : Nat.beq (d % k) 0 = true)
    (h1 : Nat.ble d bound = true) (h3 : Nat.ble d (2 ^ 64 - 1) = true) :
    (x - BitVec.ofNat 64 d).toNat % k = 0 := by
  have h1' := Nat.le_of_ble_eq_true h1
  have hd64 : d < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_of_ble_eq_true h3) (by decide)
  have hm := Nat.eq_of_beq_eq_true hkm
  have hd := Nat.eq_of_beq_eq_true hkd
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd64]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd64]
  have hxk : k ∣ x.toNat := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hm) (Nat.dvd_of_mod_eq_zero hal)
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_sub hxk (Nat.dvd_of_mod_eq_zero hd))

private theorem ab_al_sub_add {x : BitVec 64} {m k bound d off : Nat}
    (hal : x.toNat % m = 0) (hle : bound ≤ x.toNat)
    (hkm : Nat.beq (m % k) 0 = true) (hkd : Nat.beq (d % k) 0 = true)
    (hkoff : Nat.beq (off % k) 0 = true)
    (h1 : Nat.ble d bound = true) (h2 : Nat.ble (off + 1) d = true)
    (h3 : Nat.ble d (2 ^ 64 - 1) = true) :
    ((x - BitVec.ofNat 64 d) + BitVec.ofNat 64 off).toNat % k = 0 := by
  have hsub_al := ab_al_sub hal hle hkm hkd h1 h3
  have hsub_bnd := ab_bnd_sub hle h1 (Nat.ble_eq.mpr (Nat.le_refl d)) h3
  exact ab_al hsub_al hsub_bnd (Nat.beq_eq.mpr (Nat.mod_self k)) hkoff h2

private theorem ab_ne0 {x : BitVec 64} {bound off : Nat}
    (hx : x.toNat + bound ≤ 2 ^ 64) (hpos : Nat.ble 1 off = true) (hlt : Nat.ble (off + 1) bound = true) :
    x + BitVec.ofNat 64 off ≠ 0#64 := by
  have h1 := Nat.le_of_ble_eq_true hpos
  have h2 := Nat.le_of_ble_eq_true hlt
  intro heq; have h0 := congrArg BitVec.toNat heq
  have hxlt := x.isLt
  have hoff64 : off < 2 ^ 64 := by omega
  have hsum : x.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff64, Nat.mod_eq_of_lt hsum] at h0
  change _ = 0 at h0; omega

private theorem ab_ne0_2 {x : BitVec 64} {bound a b : Nat}
    (hx : x.toNat + bound ≤ 2 ^ 64) (hpos : Nat.ble 1 (a + b) = true) (hlt : Nat.ble (a + b + 1) bound = true) :
    x + BitVec.ofNat 64 a + BitVec.ofNat 64 b ≠ 0#64 := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact ab_ne0 hx hpos hlt

private theorem ab_ne0_sub_add {x : BitVec 64} {bound d off : Nat}
    (hle : bound ≤ x.toNat) (hpos : Nat.ble 1 off = true) (hoff : Nat.ble (off + 1) d = true)
    (h1 : Nat.ble d bound = true) (h3 : Nat.ble d (2 ^ 64 - 1) = true) :
    (x - BitVec.ofNat 64 d) + BitVec.ofNat 64 off ≠ 0#64 := by
  have hsub_bnd := ab_bnd_sub hle h1 (Nat.ble_eq.mpr (Nat.le_refl d)) h3
  exact ab_ne0 hsub_bnd hpos hoff

private meta partial def natLit? (e : Lean.Expr) : Option Nat :=
  let e := e.cleanupAnnotations
  if let some n := e.rawNatLit? then some n
  else if e.isAppOfArity ``OfNat.ofNat 3 then
    (e.getArg! 1).rawNatLit?
  else if e.isAppOfArity ``BitVec.ofNat 2 then
    natLit? (e.getArg! 1)
  else if e.isAppOfArity ``BitVec.ofInt 2 then
    natLit? (e.getArg! 1)
  else if e.isAppOfArity ``HAdd.hAdd 6 then
    match natLit? (e.getArg! 4), natLit? (e.getArg! 5) with
    | some a, some b => some (a + b)
    | _, _ => none
  else if e.isAppOfArity ``HSub.hSub 6 then
    match natLit? (e.getArg! 4), natLit? (e.getArg! 5) with
    | some a, some b => some (a - b)
    | _, _ => none
  else if e.isAppOfArity ``HMul.hMul 6 then
    match natLit? (e.getArg! 4), natLit? (e.getArg! 5) with
    | some a, some b => some (a * b)
    | _, _ => none
  else if e.isAppOfArity ``HPow.hPow 6 then
    match natLit? (e.getArg! 4), natLit? (e.getArg! 5) with
    | some a, some b => if b ≤ 64 then some (a ^ b) else none
    | _, _ => none
  else none

private meta partial def peelBvAdd (e : Lean.Expr) : Lean.Expr × List Nat :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``HAdd.hAdd 6 then
    match natLit? (e.getArg! 5) with
    | some k =>
      let (base, offs) := peelBvAdd (e.getArg! 4)
      (base, offs ++ [k])
    | none => (e, [])
  else (e, [])

private meta def peelBvSub (e : Lean.Expr) : Option (Lean.Expr × Nat) :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``HSub.hSub 6 then
    match natLit? (e.getArg! 5) with
    | some d => some (e.getArg! 4, d)
    | none => none
  else none

private meta def tryFastBv (g : Lean.MVarId) : Lean.MetaM Bool := g.withContext do
  let ty ← Lean.instantiateMVars (← g.getType)
  let ty := ty.cleanupAnnotations
  let tryClose (prf : Lean.Expr) : Lean.MetaM Bool := do
    let saved ← Lean.saveState
    try
      let pty ← Lean.Meta.inferType prf
      if ← Lean.Meta.isDefEq pty ty then
        g.assign prf
        return true
      else
        Lean.restoreState saved; return false
    catch _ =>
      Lean.restoreState saved; return false
  let rflTrue ← Lean.Meta.mkEqRefl (Lean.mkConst ``Bool.true)
  let mkBv (n : Nat) := Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkRawNatLit 64) (Lean.mkRawNatLit n)
  -- 1. Equality
  if let some (eqTy, lhs, rhs) := ty.eq? then
    let eqTy := eqTy.cleanupAnnotations
    if eqTy.isAppOfArity ``BitVec 1 then
      -- 1a. x + a + ... = x + c + ...
      let (lb, loffs) := peelBvAdd lhs
      let (rb, roffs) := peelBvAdd rhs
      if lb == rb then
        let lsum := loffs.foldl (· + ·) 0
        let rsum := roffs.foldl (· + ·) 0
        if lsum % (2 ^ 64) == rsum % (2 ^ 64) && !loffs.isEmpty && !roffs.isEmpty then
          let mkBvAdd (a b : Lean.Expr) : Lean.MetaM Lean.Expr :=
            Lean.Meta.mkAppM ``HAdd.hAdd #[a, b]
          let normChain (base : Lean.Expr) (offs : List Nat) : Lean.MetaM (Option (Lean.Expr × Nat)) := do
            match offs with
            | [] => return none
            | [o0] =>
              let s0 := o0 % (2 ^ 64)
              return some (← Lean.Meta.mkEqRefl (← mkBvAdd base (mkBv s0)), s0)
            | o0 :: o1 :: rest =>
              let s01 := (o0 + o1) % (2 ^ 64)
              let mut curLhs ← mkBvAdd (← mkBvAdd base (mkBv o0)) (mkBv o1)
              let mut prf := Lean.mkApp5 (Lean.mkConst ``bv_add_assoc_eq) base (mkBv o0) (mkBv o1) (mkBv s01)
                (← Lean.Meta.mkEqRefl (mkBv s01))
              let mut acc := s01
              for oi in rest do
                let nxt := (acc + oi) % (2 ^ 64)
                let curRhs ← mkBvAdd base (mkBv acc)
                let h1 := Lean.mkApp4 (Lean.mkConst ``bv_add_congr_left) curLhs curRhs (mkBv oi) prf
                let h2 := Lean.mkApp5 (Lean.mkConst ``bv_add_assoc_eq) base (mkBv acc) (mkBv oi) (mkBv nxt)
                  (← Lean.Meta.mkEqRefl (mkBv nxt))
                prf ← Lean.Meta.mkEqTrans h1 h2
                curLhs ← mkBvAdd curLhs (mkBv oi)
                acc := nxt
              return some (prf, acc)
          if let (some (prfL, _), some (prfR, _)) := (← normChain lb loffs, ← normChain rb roffs) then
            let prf ← Lean.Meta.mkEqTrans prfL (← Lean.Meta.mkEqSymm prfR)
            if (← tryClose prf) then return true
      -- 1b. (x + a) - b = x + c
      if let some (lsubL, b) := peelBvSub lhs then
        let (xL, xOffs) := peelBvAdd lsubL
        if xOffs.length == 1 && xL == rb && roffs.length == 1 then
          let a := xOffs[0]!; let c := roffs[0]!
          if a ≥ b && (a - b) % (2 ^ 64) == c % (2 ^ 64) then
            let prf := Lean.mkApp5 (Lean.mkConst ``bv_add_sub_eq) xL (mkBv a) (mkBv b) (mkBv c)
              (← Lean.Meta.mkEqRefl (mkBv c))
            if (← tryClose prf) then return true
      -- 1c. x - a = (x - b) + c
      if let some (xL, a) := peelBvSub lhs then
        if roffs.length == 1 then
          if let some (xR, b) := peelBvSub rb then
            let c := roffs[0]!
            if xL == xR && b ≥ c && (b - c) % (2 ^ 64) == a % (2 ^ 64) then
              let prf := Lean.mkApp5 (Lean.mkConst ``bv_sub_eq_sub_add) xL (mkBv a) (mkBv b) (mkBv c)
                (← Lean.Meta.mkEqRefl (mkBv a))
              if (← tryClose prf) then return true
    -- 2. Alignment: p.toNat % k = 0
    if lhs.isAppOfArity ``HMod.hMod 6 && natLit? rhs == some 0 then
      if let some k := natLit? (lhs.getArg! 5) then
        if k > 0 then
          let arg := (lhs.getArg! 4).cleanupAnnotations
          if arg.isAppOfArity ``BitVec.toNat 2 then
            let (base, offs) := peelBvAdd (arg.getArg! 1)
            let offSum := offs.foldl (· + ·) 0
            if offSum % k == 0 then
              let lctx ← Lean.getLCtx
              -- 2a. base + offs
              if offs.length == 1 || offs.length == 2 then
                let mut alHyps : Array (Lean.Expr × Nat) := #[]
                let mut bndHyps : Array (Lean.Expr × Nat) := #[]
                for decl in lctx do
                  if decl.isImplementationDetail then continue
                  let dty := (← Lean.instantiateMVars decl.type).cleanupAnnotations
                  if let some (_, dl, dr) := dty.eq? then
                    if dl.isAppOfArity ``HMod.hMod 6 && natLit? dr == some 0 then
                      if let some m := natLit? (dl.getArg! 5) then
                        if m % k == 0 then
                          let da := (dl.getArg! 4).cleanupAnnotations
                          if da.isAppOfArity ``BitVec.toNat 2 && da.getArg! 1 == base then
                            alHyps := alHyps.push (decl.toExpr, m)
                  else if dty.isAppOfArity ``LE.le 4 && natLit? (dty.getArg! 3) == some (2 ^ 64) then
                    let dl := (dty.getArg! 2).cleanupAnnotations
                    if dl.isAppOfArity ``HAdd.hAdd 6 then
                      let da := (dl.getArg! 4).cleanupAnnotations
                      if da.isAppOfArity ``BitVec.toNat 2 && da.getArg! 1 == base then
                        if let some b := natLit? (dl.getArg! 5) then
                          if offSum < b then bndHyps := bndHyps.push (decl.toExpr, b)
                for (hal, m) in alHyps do
                  for (hb, b) in bndHyps do
                    let prf := match offs with
                      | [o0] => Lean.mkAppN (Lean.mkConst ``ab_al)
                          #[base, Lean.mkRawNatLit m, Lean.mkRawNatLit k, Lean.mkRawNatLit b,
                            Lean.mkRawNatLit o0, hal, hb, rflTrue, rflTrue, rflTrue]
                      | [o0, o1] => Lean.mkAppN (Lean.mkConst ``ab_al2)
                          #[base, Lean.mkRawNatLit m, Lean.mkRawNatLit k, Lean.mkRawNatLit b,
                            Lean.mkRawNatLit o0, Lean.mkRawNatLit o1, hal, hb, rflTrue, rflTrue, rflTrue]
                      | _ => hb
                    if (← tryClose prf) then return true
              -- 2b. (x - d) or (x - d) + off
              if let some (xBase, d) := peelBvSub base then
                if d % k == 0 && d < 2 ^ 64 && offs.length ≤ 1 then
                  let mut alHyps : Array (Lean.Expr × Nat) := #[]
                  let mut leHyps : Array (Lean.Expr × Nat) := #[]
                  for decl in lctx do
                    if decl.isImplementationDetail then continue
                    let dty := (← Lean.instantiateMVars decl.type).cleanupAnnotations
                    if let some (_, dl, dr) := dty.eq? then
                      if dl.isAppOfArity ``HMod.hMod 6 && natLit? dr == some 0 then
                        if let some m := natLit? (dl.getArg! 5) then
                          if m % k == 0 then
                            let da := (dl.getArg! 4).cleanupAnnotations
                            if da.isAppOfArity ``BitVec.toNat 2 && da.getArg! 1 == xBase then
                              alHyps := alHyps.push (decl.toExpr, m)
                    else if dty.isAppOfArity ``LE.le 4 then
                      let dr := (dty.getArg! 3).cleanupAnnotations
                      if dr.isAppOfArity ``BitVec.toNat 2 && dr.getArg! 1 == xBase then
                        if let some b := natLit? (dty.getArg! 2) then
                          if d ≤ b then leHyps := leHyps.push (decl.toExpr, b)
                  for (hal, m) in alHyps do
                    for (hle, b) in leHyps do
                      if offs.isEmpty then
                        let prf := Lean.mkAppN (Lean.mkConst ``ab_al_sub)
                          #[xBase, Lean.mkRawNatLit m, Lean.mkRawNatLit k, Lean.mkRawNatLit b,
                            Lean.mkRawNatLit d, hal, hle, rflTrue, rflTrue, rflTrue, rflTrue]
                        if (← tryClose prf) then return true
                      else if offs.length == 1 && offs[0]! < d then
                        let prf := Lean.mkAppN (Lean.mkConst ``ab_al_sub_add)
                          #[xBase, Lean.mkRawNatLit m, Lean.mkRawNatLit k, Lean.mkRawNatLit b,
                            Lean.mkRawNatLit d, Lean.mkRawNatLit offs[0]!, hal, hle,
                            rflTrue, rflTrue, rflTrue, rflTrue, rflTrue, rflTrue]
                        if (← tryClose prf) then return true
  -- 3. Upper bound: p.toNat + sz ≤ 2 ^ 64 or p.toNat + sz1 + sz2 ≤ 2 ^ 64
  if ty.isAppOfArity ``LE.le 4 && natLit? (ty.getArg! 3) == some (2 ^ 64) then
    let lhs := (ty.getArg! 2).cleanupAnnotations
    if lhs.isAppOfArity ``HAdd.hAdd 6 then
      let (pExpr?, sz?, wrapAssoc) :=
        let a := (lhs.getArg! 4).cleanupAnnotations
        match natLit? (lhs.getArg! 5) with
        | some s2 =>
          if a.isAppOfArity ``BitVec.toNat 2 then (some (a.getArg! 1), some s2, none)
          else if a.isAppOfArity ``HAdd.hAdd 6 then
            let aa := (a.getArg! 4).cleanupAnnotations
            match natLit? (a.getArg! 5) with
            | some s1 =>
              if aa.isAppOfArity ``BitVec.toNat 2 then
                (some (aa.getArg! 1), some (s1 + s2), some (aa, a.getArg! 5, lhs.getArg! 5))
              else (none, none, none)
            | none => (none, none, none)
          else (none, none, none)
        | none => (none, none, none)
      if let (some pExpr, some sz) := (pExpr?, sz?) then
        let finish (prf : Lean.Expr) : Lean.MetaM Bool := do
          let prf' := match wrapAssoc with
            | none => prf
            | some (aa, s1e, s2e) =>
              Lean.mkAppN (Lean.mkConst ``nat_add_le_of_assoc) #[aa, s1e, s2e, ty.getArg! 3, prf]
          tryClose prf'
        let (base, offs) := peelBvAdd pExpr
        let totalOff := offs.foldl (· + ·) 0
        let lctx ← Lean.getLCtx
        -- 3a. base has bound hyp: base.toNat + b ≤ 2 ^ 64
        for decl in lctx do
          if decl.isImplementationDetail then continue
          let dty := (← Lean.instantiateMVars decl.type).cleanupAnnotations
          if dty.isAppOfArity ``LE.le 4 && natLit? (dty.getArg! 3) == some (2 ^ 64) then
            let dl := (dty.getArg! 2).cleanupAnnotations
            if dl.isAppOfArity ``HAdd.hAdd 6 then
              let da := (dl.getArg! 4).cleanupAnnotations
              if da.isAppOfArity ``BitVec.toNat 2 && da.getArg! 1 == base then
                if let some b := natLit? (dl.getArg! 5) then
                  if totalOff + sz ≤ b then
                    let prf? := match offs with
                      | [] => some <| Lean.mkAppN (Lean.mkConst ``ab_bnd0)
                          #[base, Lean.mkRawNatLit b, Lean.mkRawNatLit sz, decl.toExpr, rflTrue]
                      | [o0] => some <| Lean.mkAppN (Lean.mkConst ``ab_bnd)
                          #[base, Lean.mkRawNatLit b, Lean.mkRawNatLit o0, Lean.mkRawNatLit sz, decl.toExpr, rflTrue]
                      | [o0, o1] => some <| Lean.mkAppN (Lean.mkConst ``ab_bnd2)
                          #[base, Lean.mkRawNatLit b, Lean.mkRawNatLit o0, Lean.mkRawNatLit o1, Lean.mkRawNatLit sz, decl.toExpr, rflTrue]
                      | [o0, o1, o2] => some <| Lean.mkAppN (Lean.mkConst ``ab_bnd3)
                          #[base, Lean.mkRawNatLit b, Lean.mkRawNatLit o0, Lean.mkRawNatLit o1, Lean.mkRawNatLit o2, Lean.mkRawNatLit sz, decl.toExpr, rflTrue]
                      | _ => none
                    if let some prf := prf? then
                      if (← finish prf) then return true
        -- 3b. base = xBase - d, with hyp b ≤ xBase.toNat
        if let some (xBase, d) := peelBvSub base then
          if totalOff + sz ≤ d && d < 2 ^ 64 then
            for decl in lctx do
              if decl.isImplementationDetail then continue
              let dty := (← Lean.instantiateMVars decl.type).cleanupAnnotations
              if dty.isAppOfArity ``LE.le 4 then
                let dr := (dty.getArg! 3).cleanupAnnotations
                if dr.isAppOfArity ``BitVec.toNat 2 && dr.getArg! 1 == xBase then
                  if let some b := natLit? (dty.getArg! 2) then
                    if d ≤ b then
                      let prf? := match offs with
                        | [] => some <| Lean.mkAppN (Lean.mkConst ``ab_bnd_sub)
                            #[xBase, Lean.mkRawNatLit b, Lean.mkRawNatLit d, Lean.mkRawNatLit sz, decl.toExpr, rflTrue, rflTrue, rflTrue]
                        | [o0] => some <| Lean.mkAppN (Lean.mkConst ``ab_bnd_sub_add)
                            #[xBase, Lean.mkRawNatLit b, Lean.mkRawNatLit d, Lean.mkRawNatLit o0, Lean.mkRawNatLit sz, decl.toExpr, rflTrue, rflTrue, rflTrue]
                        | [o0, o1] => some <| Lean.mkAppN (Lean.mkConst ``ab_bnd_sub_add2)
                            #[xBase, Lean.mkRawNatLit b, Lean.mkRawNatLit d, Lean.mkRawNatLit o0, Lean.mkRawNatLit o1, Lean.mkRawNatLit sz, decl.toExpr, rflTrue, rflTrue, rflTrue]
                        | _ => none
                      if let some prf := prf? then
                        if (← finish prf) then return true
  -- 4. Non-zero: p ≠ 0#64
  if ty.isAppOfArity ``Ne 3 && natLit? (ty.getArg! 2) == some 0 then
    let (base, offs) := peelBvAdd (ty.getArg! 1)
    let offSum := offs.foldl (· + ·) 0
    if offSum > 0 then
      let lctx ← Lean.getLCtx
      if offs.length == 1 || offs.length == 2 then
        for decl in lctx do
          if decl.isImplementationDetail then continue
          let dty := (← Lean.instantiateMVars decl.type).cleanupAnnotations
          if dty.isAppOfArity ``LE.le 4 && natLit? (dty.getArg! 3) == some (2 ^ 64) then
            let dl := (dty.getArg! 2).cleanupAnnotations
            if dl.isAppOfArity ``HAdd.hAdd 6 then
              let da := (dl.getArg! 4).cleanupAnnotations
              if da.isAppOfArity ``BitVec.toNat 2 && da.getArg! 1 == base then
                if let some b := natLit? (dl.getArg! 5) then
                  if offSum < b then
                    let prf := match offs with
                      | [o0] => Lean.mkAppN (Lean.mkConst ``ab_ne0)
                          #[base, Lean.mkRawNatLit b, Lean.mkRawNatLit o0, decl.toExpr, rflTrue, rflTrue]
                      | [o0, o1] => Lean.mkAppN (Lean.mkConst ``ab_ne0_2)
                          #[base, Lean.mkRawNatLit b, Lean.mkRawNatLit o0, Lean.mkRawNatLit o1, decl.toExpr, rflTrue, rflTrue]
                      | _ => decl.toExpr
                    if (← tryClose prf) then return true
      if let some (xBase, d) := peelBvSub base then
        if offs.length == 1 && offSum < d && d < 2 ^ 64 then
          for decl in lctx do
            if decl.isImplementationDetail then continue
            let dty := (← Lean.instantiateMVars decl.type).cleanupAnnotations
            if dty.isAppOfArity ``LE.le 4 then
              let dr := (dty.getArg! 3).cleanupAnnotations
              if dr.isAppOfArity ``BitVec.toNat 2 && dr.getArg! 1 == xBase then
                if let some b := natLit? (dty.getArg! 2) then
                  if d ≤ b then
                    let prf := Lean.mkAppN (Lean.mkConst ``ab_ne0_sub_add)
                      #[xBase, Lean.mkRawNatLit b, Lean.mkRawNatLit d, Lean.mkRawNatLit offs[0]!,
                        decl.toExpr, rflTrue, rflTrue, rflTrue, rflTrue]
                    if (← tryClose prf) then return true
  return false

local elab "fast_bv" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  if (← tryFastBv g) then
    Lean.Elab.Tactic.replaceMainGoal []
  else
    Lean.Elab.Tactic.evalTactic (← `(tactic| bv_omega))

/-! ## 1. Private Layout, Relocation, & Splitting Helpers -/
private theorem forget_ptsTo (a : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (h : bs.length = n) :
    ptsTo a .full bs ⊢ |==> ptsToUninit a n := h ▸ AtomSep.ptsTo_uninit_of_full a bs
private theorem forget_u64 (a v : BitVec 64) : ptsToU64 a .full v ⊢ |==> ptsToUninit a 8 :=
  forget_ptsTo a (leBytes64 v) 8 (by simp)
private theorem forget_u32 (a : BitVec 64) (v : BitVec 32) : ptsToU32 a .full v ⊢ |==> ptsToUninit a 4 :=
  forget_ptsTo a (leBytes32 v) 4 (by simp)
private theorem forget_16 (a : BitVec 64) (v : BitVec 128) : ptsTo a .full (leBytes128 v) ⊢ |==> ptsToUninit a 16 :=
  forget_ptsTo a (leBytes128 v) 16 (by simp)

private theorem ptsTo_eq_u64 (a : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 8) :
    ptsTo a .full bs = ptsToU64 a .full (word64OfBytesLE bs 0) := by
  dsimp only [ptsToU64]; rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by pm_omega), List.drop_zero, List.take_of_length_le (by pm_omega)]
private theorem ptsTo_eq_u32 (a : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 4) :
    ptsTo a .full bs = ptsToU32 a .full (word32OfBytesLE bs 0) := by
  dsimp only [ptsToU32]; rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by pm_omega), List.drop_zero, List.take_of_length_le (by pm_omega)]
private theorem ptsTo_eq_128 (a : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 16) :
    ptsTo a .full bs = ptsTo a .full (leBytes128 (word128OfBytesLE bs 0)) := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by pm_omega), List.drop_zero, List.take_of_length_le (by pm_omega)]

private theorem addPState_eq_zero_of_lt63 {x : Nat} (h63 : x < 2 ^ 63) :
    (AtomSep.addPState (BitVec.ofNat 64 x) 1#64).z = false := by
  have hgen : ∀ v : BitVec 64, v < 0x8000000000000000#64 → (AtomSep.addPState v 1#64).z = false := by
    intro v hv; simp only [AtomSep.addPState, AtomSep.AddWithCarry, Bool.false_eq_true, ↓reduceIte]; bv_solve
  exact hgen _ (by simp [BitVec.lt_def]; pm_omega)

private theorem mul_104_bv_ir {n : Nat} (h : 104 * n < 2 ^ 64) :
    BitVec.ofNat 64 n * BitVec.zeroExtend 64 0x68#32 = BitVec.ofNat 64 (104 * n) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [show (BitVec.zeroExtend 64 0x68#32 : BitVec 64).toNat = 104 from rfl, Nat.mod_eq_of_lt (by pm_omega), Nat.mul_comm, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by pm_omega)]

private theorem alloc_u8_pure_ir (pf sf : Nat → Nat) {n pa sa : Nat}
    (hpos : 1 ≤ n) (hmax : n ≤ MAX_MALLOC_REQ) (hpa : pf n ≤ pa) (hsa : sf n ≤ sa) :
    1 ≤ (BitVec.ofNat 64 n).toNat ∧ (BitVec.ofNat 64 n).toNat ≤ MAX_MALLOC_REQ ∧
      (BitVec.zeroExtend 64 1#32 : BitVec 64).toNat ≤ 16 ∧
      (BitVec.zeroExtend 64 1#32 : BitVec 64).toNat ≤ (BitVec.ofNat 64 n).toNat ∧
      pf (BitVec.ofNat 64 n).toNat ≤ pa ∧ sf (BitVec.ofNat 64 n).toNat ≤ sa := by
  have hlt := max_malloc_req_lt_pow63
  rw [ofNat64_toNat (by pm_omega)]; exact ⟨hpos, hmax, by decide, by change 1 ≤ _; pm_omega, hpa, hsa⟩

private theorem optPpk_to_bytes (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (ppk : ProtoPendingPreKeyData) :
    OptPendingPreKeyOwn block ptr dq (some ppk) ⊢ ∃ₛ padOpt : List (BitVec 8), ∃ₛ padEnd : List (BitVec 8),
      ⌜ptr.toNat + 48 ≤ 2 ^ 64 ∧ padEnd.length = 4 ∧ (match ppk.preKeyId with | none => padOpt.length = 4 | some _ => padOpt.length = 0)⌝ ∗
      RustVecU8Own block ptr dq ppk.baseKey ∗ ptsTo (ptr + 24#64) dq (preKeyIdBytes ppk.preKeyId padOpt) ∗ ptsToU64 (ptr + 32#64) dq ppk.timestamp ∗ ptsToU32 (ptr + 40#64) dq ppk.signedPreKeyId ∗ ptsTo (ptr + 44#64) dq padEnd := by
  dsimp only [OptPendingPreKeyOwn]; refine sepExists_elim fun padEnd => pure_sepConj_elim_left fun ⟨h1, h2⟩ => ?_
  cases ppk.preKeyId with
  | none =>
    dsimp only; simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
    refine sepExists_elim fun padId => Entails.trans (by sep_perm : _ ⊢ ⌜padId.length = 4⌝ ∗ (ptsToU32 (ptr + 24#64) dq 0#32 ∗ ptsTo (ptr + 28#64) dq padId) ∗ RustVecU8Own block ptr dq ppk.baseKey ∗ ptsToU64 (ptr + 32#64) dq ppk.timestamp ∗ ptsToU32 (ptr + 40#64) dq ppk.signedPreKeyId ∗ ptsTo (ptr + 44#64) dq padEnd)
      (pure_sepConj_elim_left fun h4 => ?_)
    have h := optPreKeyId_eq_ptsTo (ptr + 24#64) dq none padId h4; dsimp only at h; rw [show (ptr + 24#64) + 4#64 = ptr + 28#64 by fast_bv] at h
    refine Entails.trans ?_ (sepExists_intro (fun po => ∃ₛ pe, _) padId); refine Entails.trans ?_ (sepExists_intro _ padEnd); rw [pure_eq_emp ⟨h1, h2, h4⟩, emp_sepConj, h]; sep_perm
  | some id =>
    dsimp only; have h := optPreKeyId_eq_ptsTo (ptr + 24#64) dq (some id) [] rfl; dsimp only at h; rw [show (ptr + 24#64) + 4#64 = ptr + 28#64 by fast_bv] at h
    refine Entails.trans ?_ (sepExists_intro (fun po => ∃ₛ pe, _) []); refine Entails.trans ?_ (sepExists_intro _ padEnd); rw [pure_eq_emp ⟨h1, h2, rfl⟩, emp_sepConj]; sep_rw [Entails.of_eq h]; sep_perm

private theorem optPpk_of_bytes (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (ppk : ProtoPendingPreKeyData)
    (padOpt padEnd : List (BitVec 8)) (h1 : ptr.toNat + 48 ≤ 2 ^ 64) (h2 : padEnd.length = 4) (h3 : match ppk.preKeyId with | none => padOpt.length = 4 | some _ => padOpt.length = 0) :
    (RustVecU8Own block ptr dq ppk.baseKey ∗ ptsTo (ptr + 24#64) dq (preKeyIdBytes ppk.preKeyId padOpt) ∗ ptsToU64 (ptr + 32#64) dq ppk.timestamp ∗ ptsToU32 (ptr + 40#64) dq ppk.signedPreKeyId ∗ ptsTo (ptr + 44#64) dq padEnd) ⊢
    OptPendingPreKeyOwn block ptr dq (some ppk) := by
  dsimp only [OptPendingPreKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ padEnd); rw [pure_eq_emp ⟨h1, h2⟩, emp_sepConj]
  revert h3; cases ppk.preKeyId <;> intro h3
  · dsimp only at h3 ⊢; have h := (optPreKeyId_eq_ptsTo (ptr + 24#64) dq none padOpt h3).symm; dsimp only at h; rw [h, show (ptr + 24#64) + 4#64 = ptr + 28#64 by fast_bv]
    have hid_pack : (ptsToU32 (ptr + 24#64) dq 0#32 ∗ ptsTo (ptr + 28#64) dq padOpt) ⊢ (∃ₛ padId : List (BitVec 8), ⌜padId.length = 4⌝ ∗ ptsToU32 (ptr + 24#64) dq 0#32 ∗ ptsTo (ptr + 28#64) dq padId) := by
      refine Entails.trans ?_ (sepExists_intro _ padOpt); rw [pure_eq_emp h3, emp_sepConj]; exact Entails.rfl
    sep_rw [hid_pack]; sep_perm
  · rename_i id; dsimp only at h3 ⊢; have h := (optPreKeyId_eq_ptsTo (ptr + 24#64) dq (some id) padOpt h3).symm; dsimp only at h; rw [h, show (ptr + 24#64) + 4#64 = ptr + 28#64 by fast_bv]; sep_perm

private def ClonedOptScParts (block : BitVec 64 → Nat → SepProp) (dstScPtr wSc0 : BitVec 64)
    (q70 q80 q90 qa0 qb0 qc0 : BitVec 128) : Option ProtoChainData → SepProp
  | none => ⌜wSc0 = vecNoneNicheWord⌝
  | some sc => ∃ₛ bsSc : List (BitVec 8),
      ⌜bsSc.length = 104 ∧ leBytes64 wSc0 = (bsSc.drop 0).take 8 ∧
        leBytes128 q70 = (bsSc.drop 8).take 16 ∧ leBytes128 q80 = (bsSc.drop 24).take 16 ∧
        leBytes128 q90 = (bsSc.drop 40).take 16 ∧ leBytes128 qa0 = (bsSc.drop 56).take 16 ∧
        leBytes128 qb0 = (bsSc.drop 72).take 16 ∧ leBytes128 qc0 = (bsSc.drop 88).take 16⌝ ∗
      (ptsTo dstScPtr .full bsSc -∗ ProtoChainOwn block dstScPtr .full sc)

private def ClonedOptPpkParts (block : BitVec 64 → Nat → SepProp) (wCap wBuf wTs : BitVec 64)
    (wOpt0 wOpt1 wSpk : BitVec 32) : Option ProtoPendingPreKeyData → SepProp
  | none => ⌜wCap = vecNoneNicheWord⌝
  | some ppk => ⌜wCap = BitVec.ofNat 64 ppk.baseKey.length ∧ wTs = ppk.timestamp ∧ wSpk = ppk.signedPreKeyId⌝ ∗
      ClonedVecParts block wBuf ppk.baseKey ∗
      ∃ₛ padOpt : List (BitVec 8), ⌜(match ppk.preKeyId with | none => padOpt.length = 4 | some _ => padOpt.length = 0) ∧
        leBytes32 wOpt0 ++ leBytes32 wOpt1 = preKeyIdBytes ppk.preKeyId padOpt⌝

private def ClonedOptPkbParts (block : BitVec 64 → Nat → SepProp) (wCap wBuf : BitVec 64)
    (wId : BitVec 32) : Option ProtoPendingKyberData → SepProp
  | none => ⌜wCap = vecNoneNicheWord⌝
  | some pkb => ⌜wCap = BitVec.ofNat 64 pkb.ciphertext.length ∧ wId = pkb.preKeyId⌝ ∗ ClonedVecParts block wBuf pkb.ciphertext

private theorem pack_clonedOptScParts (block : BitVec 64 → Nat → SepProp) (dst wSc0 : BitVec 64)
    (q70 q80 q90 qa0 qb0 qc0 : BitVec 128) (opt : Option ProtoChainData) (hdst : dst.toNat + 104 ≤ 2 ^ 64) :
    (ptsToU64 dst .full wSc0 ∗ ptsTo (dst + 8#64) .full (leBytes128 q70) ∗ ptsTo (dst + 24#64) .full (leBytes128 q80) ∗
      ptsTo (dst + 40#64) .full (leBytes128 q90) ∗ ptsTo (dst + 56#64) .full (leBytes128 qa0) ∗
      ptsTo (dst + 72#64) .full (leBytes128 qb0) ∗ ptsTo (dst + 88#64) .full (leBytes128 qc0) ∗
      ClonedOptScParts block dst wSc0 q70 q80 q90 qa0 qb0 qc0 opt) ⊢
    OptProtoChainOwn block dst .full opt := by
  cases opt with
  | none =>
    dsimp only [ClonedOptScParts, OptProtoChainOwn]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜wSc0 = vecNoneNicheWord⌝ ∗ _) (pure_sepConj_elim_left fun hw => ?_)
    subst hw
    let tail := leBytes128 q70 ++ leBytes128 q80 ++ leBytes128 q90 ++ leBytes128 qa0 ++ leBytes128 qb0 ++ leBytes128 qc0
    have hjoin : (ptsTo (dst + 8#64) .full (leBytes128 q70) ∗ ptsTo (dst + 24#64) .full (leBytes128 q80) ∗
        ptsTo (dst + 40#64) .full (leBytes128 q90) ∗ ptsTo (dst + 56#64) .full (leBytes128 qa0) ∗
        ptsTo (dst + 72#64) .full (leBytes128 qb0) ∗ ptsTo (dst + 88#64) .full (leBytes128 qc0)) = ptsTo (dst + 8#64) .full tail := by
      dsimp only [tail]; repeat (rw [ptsTo_append (by simp)]; simp only [List.length_append, AtomSep.Pure.leBytes128_length, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc])
    refine Entails.trans ?_ (sepExists_intro (fun tail => ⌜dst.toNat + 104 ≤ 2 ^ 64 ∧ tail.length = 96⌝ ∗ ptsToU64 dst .full vecNoneNicheWord ∗ ptsTo (dst + 8#64) .full tail) tail)
    rw [pure_eq_emp (P := dst.toNat + 104 ≤ 2 ^ 64 ∧ tail.length = 96) ⟨hdst, by simp [tail]⟩, emp_sepConj, ← hjoin]; sep_perm
  | some sc =>
    dsimp only [ClonedOptScParts, OptProtoChainOwn]
    simp only [AtomSep.sepExists_sepConj_right]
    refine sepExists_elim fun bsSc => Entails.trans (by sep_perm : _ ⊢ ⌜bsSc.length = 104 ∧ leBytes64 wSc0 = (bsSc.drop 0).take 8 ∧ leBytes128 q70 = (bsSc.drop 8).take 16 ∧ leBytes128 q80 = (bsSc.drop 24).take 16 ∧ leBytes128 q90 = (bsSc.drop 40).take 16 ∧ leBytes128 qa0 = (bsSc.drop 56).take 16 ∧ leBytes128 qb0 = (bsSc.drop 72).take 16 ∧ leBytes128 qc0 = (bsSc.drop 88).take 16⌝ ∗ (ptsToU64 dst .full wSc0 ∗ ptsTo (dst + 8#64) .full (leBytes128 q70) ∗ ptsTo (dst + 24#64) .full (leBytes128 q80) ∗ ptsTo (dst + 40#64) .full (leBytes128 q90) ∗ ptsTo (dst + 56#64) .full (leBytes128 qa0) ∗ ptsTo (dst + 72#64) .full (leBytes128 qb0) ∗ ptsTo (dst + 88#64) .full (leBytes128 qc0) ∗ (ptsTo dst .full bsSc -∗ ProtoChainOwn block dst .full sc))) (pure_sepConj_elim_left fun ⟨hlen, h0, h8, h24, h40, h56, h72, h88⟩ => ?_)
    have hbs : leBytes64 wSc0 ++ leBytes128 q70 ++ leBytes128 q80 ++ leBytes128 q90 ++ leBytes128 qa0 ++ leBytes128 qb0 ++ leBytes128 qc0 = bsSc := by
      rw [h0, h8, h24, h40, h56, h72, h88]
      repeat (rw [SessionClone2.drop_take_merge]; simp only [Nat.reduceAdd])
      rw [List.drop_zero]; exact List.take_of_length_le (by pm_omega)
    have hjoin : (ptsToU64 dst .full wSc0 ∗ ptsTo (dst + 8#64) .full (leBytes128 q70) ∗ ptsTo (dst + 24#64) .full (leBytes128 q80) ∗
        ptsTo (dst + 40#64) .full (leBytes128 q90) ∗ ptsTo (dst + 56#64) .full (leBytes128 qa0) ∗
        ptsTo (dst + 72#64) .full (leBytes128 qb0) ∗ ptsTo (dst + 88#64) .full (leBytes128 qc0)) = ptsTo dst .full bsSc := by
      rw [← hbs]; dsimp only [ptsToU64]
      repeat (rw [ptsTo_append (by simp)]; simp only [List.length_append, AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes128_length, Nat.reduceAdd, sepConj_assoc])
    refine Entails.trans (by rw [← hjoin]; sep_perm : _ ⊢ ptsTo dst .full bsSc ∗ (ptsTo dst .full bsSc -∗ ProtoChainOwn block dst .full sc)) (AtomSep.sepImp_mp_symm _ _)

private theorem pack_clonedOptPpkParts (block : BitVec 64 → Nat → SepProp) (dst wCap wBuf wTs : BitVec 64)
    (wOpt0 wOpt1 wSpk : BitVec 32) (padEnd : List (BitVec 8)) (opt : Option ProtoPendingPreKeyData)
    (hdst : dst.toNat + 48 ≤ 2 ^ 64) (hpad : padEnd.length = 4) :
    (ptsToU64 dst .full wCap ∗ ptsToU64 (dst + 8#64) .full wBuf ∗ ptsToU64 (dst + 16#64) .full wCap ∗
      ptsToU32 (dst + 24#64) .full wOpt0 ∗ ptsToU32 (dst + 28#64) .full wOpt1 ∗
      ptsToU64 (dst + 32#64) .full wTs ∗ ptsToU32 (dst + 40#64) .full wSpk ∗ ptsTo (dst + 44#64) .full padEnd ∗
      ClonedOptPpkParts block wCap wBuf wTs wOpt0 wOpt1 wSpk opt) ⊢
    OptPendingPreKeyOwn block dst .full opt := by
  cases opt with
  | none =>
    dsimp only [ClonedOptPpkParts, OptPendingPreKeyOwn]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜wCap = vecNoneNicheWord⌝ ∗ _) (pure_sepConj_elim_left fun hw => ?_)
    subst hw
    let tail := leBytes64 wBuf ++ leBytes64 vecNoneNicheWord ++ leBytes32 wOpt0 ++ leBytes32 wOpt1 ++ leBytes64 wTs ++ leBytes32 wSpk ++ padEnd
    have hjoin : (ptsToU64 (dst + 8#64) .full wBuf ∗ ptsToU64 (dst + 16#64) .full vecNoneNicheWord ∗
        ptsToU32 (dst + 24#64) .full wOpt0 ∗ ptsToU32 (dst + 28#64) .full wOpt1 ∗
        ptsToU64 (dst + 32#64) .full wTs ∗ ptsToU32 (dst + 40#64) .full wSpk ∗ ptsTo (dst + 44#64) .full padEnd) = ptsTo (dst + 8#64) .full tail := by
      dsimp only [tail, ptsToU64, ptsToU32]
      repeat (rw [ptsTo_append (by simp [hpad])]; simp only [List.length_append, AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes32_length, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc])
    refine Entails.trans ?_ (sepExists_intro (fun tail => ⌜dst.toNat + 48 ≤ 2 ^ 64 ∧ tail.length = 40⌝ ∗ ptsToU64 dst .full vecNoneNicheWord ∗ ptsTo (dst + 8#64) .full tail) tail)
    rw [pure_eq_emp (P := dst.toNat + 48 ≤ 2 ^ 64 ∧ tail.length = 40) ⟨hdst, by simp [tail, hpad]⟩, emp_sepConj, ← hjoin]; sep_perm
  | some ppk =>
    dsimp only [ClonedOptPpkParts]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜wCap = BitVec.ofNat 64 ppk.baseKey.length ∧ wTs = ppk.timestamp ∧ wSpk = ppk.signedPreKeyId⌝ ∗ _) (pure_sepConj_elim_left fun ⟨hwC, hwT, hwS⟩ => ?_)
    subst hwC hwT hwS
    simp only [AtomSep.sepExists_sepConj_right]
    refine sepExists_elim fun padOpt => Entails.trans (by sep_perm : _ ⊢ ⌜(match ppk.preKeyId with | none => padOpt.length = 4 | some _ => padOpt.length = 0) ∧ leBytes32 wOpt0 ++ leBytes32 wOpt1 = preKeyIdBytes ppk.preKeyId padOpt⌝ ∗ (ptsToU64 dst .full (BitVec.ofNat 64 ppk.baseKey.length) ∗ ptsToU64 (dst + 8#64) .full wBuf ∗ ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 ppk.baseKey.length) ∗ ptsToU32 (dst + 24#64) .full wOpt0 ∗ ptsToU32 (dst + 28#64) .full wOpt1 ∗ ptsToU64 (dst + 32#64) .full ppk.timestamp ∗ ptsToU32 (dst + 40#64) .full ppk.signedPreKeyId ∗ ptsTo (dst + 44#64) .full padEnd ∗ ClonedVecParts block wBuf ppk.baseKey ∗ ⌜True ∧ True ∧ True⌝)) (pure_sepConj_elim_left fun ⟨hpo, hbytes⟩ => ?_)
    have hopt : (ptsToU32 (dst + 24#64) .full wOpt0 ∗ ptsToU32 (dst + 28#64) .full wOpt1) = ptsTo (dst + 24#64) .full (preKeyIdBytes ppk.preKeyId padOpt) := by
      rw [← hbytes]; dsimp only [ptsToU32]; rw [ptsTo_append (by simp)]; simp only [AtomSep.Pure.leBytes32_length, BitVec.add_assoc, BitVec.reduceAdd]
    have hv := pack_clonedVecParts (block := block) (hdrPtr := dst) (outBuf := wBuf) (bs := ppk.baseKey) (by pm_omega)
    refine Entails.trans ?_ (optPpk_of_bytes block dst .full ppk padOpt padEnd hdst hpad hpo)
    rw [← hopt]; sep_rw [hv]; sep_perm

private theorem pack_clonedOptPkbParts (block : BitVec 64 → Nat → SepProp) (dst wCap wBuf : BitVec 64)
    (wId : BitVec 32) (padEnd : List (BitVec 8)) (opt : Option ProtoPendingKyberData)
    (hdst : dst.toNat + 32 ≤ 2 ^ 64) (hpad : padEnd.length = 4) :
    (ptsToU64 dst .full wCap ∗ ptsToU64 (dst + 8#64) .full wBuf ∗ ptsToU64 (dst + 16#64) .full wCap ∗
      ptsToU32 (dst + 24#64) .full wId ∗ ptsTo (dst + 28#64) .full padEnd ∗
      ClonedOptPkbParts block wCap wBuf wId opt) ⊢
    OptPendingKyberOwn block dst .full opt := by
  cases opt with
  | none =>
    dsimp only [ClonedOptPkbParts, OptPendingKyberOwn]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜wCap = vecNoneNicheWord⌝ ∗ _) (pure_sepConj_elim_left fun hw => ?_)
    subst hw
    let tail := leBytes64 wBuf ++ leBytes64 vecNoneNicheWord ++ leBytes32 wId ++ padEnd
    have hjoin : (ptsToU64 (dst + 8#64) .full wBuf ∗ ptsToU64 (dst + 16#64) .full vecNoneNicheWord ∗
        ptsToU32 (dst + 24#64) .full wId ∗ ptsTo (dst + 28#64) .full padEnd) = ptsTo (dst + 8#64) .full tail := by
      dsimp only [tail, ptsToU64, ptsToU32]
      repeat (rw [ptsTo_append (by simp [hpad])]; simp only [List.length_append, AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes32_length, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc])
    refine Entails.trans ?_ (sepExists_intro (fun tail => ⌜dst.toNat + 32 ≤ 2 ^ 64 ∧ tail.length = 24⌝ ∗ ptsToU64 dst .full vecNoneNicheWord ∗ ptsTo (dst + 8#64) .full tail) tail)
    rw [pure_eq_emp (P := dst.toNat + 32 ≤ 2 ^ 64 ∧ tail.length = 24) ⟨hdst, by simp [tail, hpad]⟩, emp_sepConj, ← hjoin]; sep_perm
  | some pkb =>
    dsimp only [ClonedOptPkbParts, OptPendingKyberOwn]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜wCap = BitVec.ofNat 64 pkb.ciphertext.length ∧ wId = pkb.preKeyId⌝ ∗ _) (pure_sepConj_elim_left fun ⟨hwC, hwI⟩ => ?_)
    subst hwC hwI
    refine Entails.trans ?_ (sepExists_intro (fun pad => ⌜dst.toNat + 32 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗ RustVecU8Own block dst .full pkb.ciphertext ∗ ptsToU32 (dst + 24#64) .full pkb.preKeyId ∗ ptsTo (dst + 28#64) .full pad) padEnd)
    rw [pure_eq_emp (P := dst.toNat + 32 ≤ 2 ^ 64 ∧ padEnd.length = 4) ⟨hdst, hpad⟩, emp_sepConj]
    have hv := pack_clonedVecParts (block := block) (hdrPtr := dst) (outBuf := wBuf) (bs := pkb.ciphertext) (by pm_omega); sep_rw [hv]; sep_perm

private theorem split_uninit_ab0 (a : BitVec 64) :
    ptsToUninit a 328 = (ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 8 ∗ ptsToUninit (a + 16#64) 8 ∗
      ptsToUninit (a + 24#64) 4 ∗ ptsToUninit (a + 28#64) 4 ∗ ptsToUninit (a + 32#64) 8 ∗
      ptsToUninit (a + 40#64) 8 ∗ ptsToUninit (a + 48#64) 4 ∗ ptsToUninit (a + 52#64) 4 ∗
      ptsToUninit (a + 56#64) 8 ∗ ptsToUninit (a + 64#64) 8 ∗ ptsToUninit (a + 72#64) 8 ∗
      ptsToUninit (a + 80#64) 16 ∗ ptsToUninit (a + 96#64) 4 ∗ ptsToUninit (a + 100#64) 4 ∗
      ptsToUninit (a + 104#64) 32 ∗ ptsToUninit (a + 136#64) 32 ∗ ptsToUninit (a + 168#64) 32 ∗
      ptsToUninit (a + 200#64) 8 ∗ ptsToUninit (a + 208#64) 104 ∗ ptsToUninit (a + 312#64) 16) := by
  have h1 : ∀ (p : BitVec 64) (m n : Nat), m + n ≤ 2 ^ 64 → ptsToUninit p (m + n) = ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n := fun p m n h => ptsToUninit_add (addr := p) (m := m) (n := n) h
  rw [show (328 : Nat) = 8 + 320 from rfl, h1 _ _ _ (by decide), show (320 : Nat) = 8 + 312 from rfl, h1 _ _ _ (by decide), show (312 : Nat) = 8 + 304 from rfl, h1 _ _ _ (by decide),
    show (304 : Nat) = 4 + 300 from rfl, h1 _ _ _ (by decide), show (300 : Nat) = 4 + 296 from rfl, h1 _ _ _ (by decide), show (296 : Nat) = 8 + 288 from rfl, h1 _ _ _ (by decide),
    show (288 : Nat) = 8 + 280 from rfl, h1 _ _ _ (by decide), show (280 : Nat) = 4 + 276 from rfl, h1 _ _ _ (by decide), show (276 : Nat) = 4 + 272 from rfl, h1 _ _ _ (by decide),
    show (272 : Nat) = 8 + 264 from rfl, h1 _ _ _ (by decide), show (264 : Nat) = 8 + 256 from rfl, h1 _ _ _ (by decide), show (256 : Nat) = 8 + 248 from rfl, h1 _ _ _ (by decide),
    show (248 : Nat) = 16 + 232 from rfl, h1 _ _ _ (by decide), show (232 : Nat) = 4 + 228 from rfl, h1 _ _ _ (by decide), show (228 : Nat) = 4 + 224 from rfl, h1 _ _ _ (by decide),
    show (224 : Nat) = 32 + 192 from rfl, h1 _ _ _ (by decide), show (192 : Nat) = 32 + 160 from rfl, h1 _ _ _ (by decide), show (160 : Nat) = 32 + 128 from rfl, h1 _ _ _ (by decide),
    show (128 : Nat) = 8 + 120 from rfl, h1 _ _ _ (by decide), show (120 : Nat) = 104 + 16 from rfl, h1 _ _ _ (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem split_uninit_sret344 (p : BitVec 64) :
    ptsToUninit p 344 = (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16 ∗
      ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 16 ∗ ptsToUninit (p + 80#64) 16 ∗
      ptsToUninit (p + 96#64) 16 ∗ ptsToUninit (p + 112#64) 16 ∗ ptsToUninit (p + 128#64) 16 ∗
      ptsToUninit (p + 144#64) 8 ∗ ptsToUninit (p + 152#64) 16 ∗ ptsToUninit (p + 168#64) 16 ∗
      ptsToUninit (p + 184#64) 16 ∗ ptsToUninit (p + 200#64) 16 ∗ ptsToUninit (p + 216#64) 16 ∗
      ptsToUninit (p + 232#64) 16 ∗ ptsToUninit (p + 248#64) 16 ∗ ptsToUninit (p + 264#64) 8 ∗
      ptsToUninit (p + 272#64) 4 ∗ ptsToUninit (p + 276#64) 4 ∗ ptsToUninit (p + 280#64) 8 ∗
      ptsToUninit (p + 288#64) 4 ∗ ptsToUninit (p + 292#64) 4 ∗ ptsToUninit (p + 296#64) 16 ∗
      ptsToUninit (p + 312#64) 8 ∗ ptsToUninit (p + 320#64) 4 ∗ ptsToUninit (p + 324#64) 4 ∗
      ptsToUninit (p + 328#64) 4 ∗ ptsToUninit (p + 332#64) 4 ∗ ptsToUninit (p + 336#64) 8) := by
  have step : ∀ (a : BitVec 64) (m n : Nat), m + n ≤ 2 ^ 64 → ptsToUninit a (m + n) = ptsToUninit a m ∗ ptsToUninit (a + BitVec.ofNat 64 m) n := fun a m n h => ptsToUninit_add (addr := a) (m := m) (n := n) h
  have s1 := step p 16 328 (by decide); have s2 := step (p + 16#64) 16 312 (by decide); have s3 := step (p + 32#64) 16 296 (by decide)
  have s4 := step (p + 48#64) 16 280 (by decide); have s5 := step (p + 64#64) 16 264 (by decide); have s6 := step (p + 80#64) 16 248 (by decide)
  have s7 := step (p + 96#64) 16 232 (by decide); have s8 := step (p + 112#64) 16 216 (by decide); have s9 := step (p + 128#64) 16 200 (by decide)
  have s10 := step (p + 144#64) 8 192 (by decide); have s11 := step (p + 152#64) 16 176 (by decide); have s12 := step (p + 168#64) 16 160 (by decide)
  have s13 := step (p + 184#64) 16 144 (by decide); have s14 := step (p + 200#64) 16 128 (by decide); have s15 := step (p + 216#64) 16 112 (by decide)
  have s16 := step (p + 232#64) 16 96 (by decide); have s17 := step (p + 248#64) 16 80 (by decide); have s18 := step (p + 264#64) 8 72 (by decide)
  have s19 := step (p + 272#64) 4 68 (by decide); have s20 := step (p + 276#64) 4 64 (by decide); have s21 := step (p + 280#64) 8 56 (by decide)
  have s22 := step (p + 288#64) 4 52 (by decide); have s23 := step (p + 292#64) 4 48 (by decide); have s24 := step (p + 296#64) 16 32 (by decide)
  have s25 := step (p + 312#64) 8 24 (by decide); have s26 := step (p + 320#64) 4 20 (by decide); have s27 := step (p + 324#64) 4 16 (by decide)
  have s28 := step (p + 328#64) 4 12 (by decide); have s29 := step (p + 332#64) 4 8 (by decide)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 s25 s26 s27 s28 s29
  rw [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29]

private theorem split_uninit_104_b15 (p : BitVec 64) :
    ptsToUninit p 104 = (ptsToUninit p 32 ∗ ptsToUninit (p + 32#64) 16 ∗ ptsToUninit (p + 48#64) 32 ∗
      ptsToUninit (p + 80#64) 16 ∗ ptsToUninit (p + 96#64) 8) := by
  have h1 : ∀ (a : BitVec 64) (m n : Nat), m + n ≤ 2 ^ 64 → ptsToUninit a (m + n) = ptsToUninit a m ∗ ptsToUninit (a + BitVec.ofNat 64 m) n := fun a m n h => ptsToUninit_add (addr := a) (m := m) (n := n) h
  rw [show (104 : Nat) = 32 + 72 from rfl, h1 _ _ _ (by decide), show (72 : Nat) = 16 + 56 from rfl, h1 _ _ _ (by decide), show (56 : Nat) = 32 + 24 from rfl, h1 _ _ _ (by decide), show (24 : Nat) = 16 + 8 from rfl, h1 _ _ _ (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem split_104_b11 (a : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 104) :
    ptsTo a .full bs = (ptsTo a .full (AtomSep.Pure.readSlice bs 0 8) ∗
      ptsTo (a + 8#64) .full (AtomSep.Pure.readSlice bs 8 16) ∗ ptsTo (a + 24#64) .full (AtomSep.Pure.readSlice bs 24 16) ∗
      ptsTo (a + 40#64) .full (AtomSep.Pure.readSlice bs 40 16) ∗ ptsTo (a + 56#64) .full (AtomSep.Pure.readSlice bs 56 16) ∗
      ptsTo (a + 72#64) .full (AtomSep.Pure.readSlice bs 72 16) ∗ ptsTo (a + 88#64) .full (AtomSep.Pure.readSlice bs 88 16)) := by
  have hcat : AtomSep.Pure.readSlice bs 0 8 ++ AtomSep.Pure.readSlice bs 8 16 ++ AtomSep.Pure.readSlice bs 24 16 ++
      AtomSep.Pure.readSlice bs 40 16 ++ AtomSep.Pure.readSlice bs 56 16 ++ AtomSep.Pure.readSlice bs 72 16 ++
      AtomSep.Pure.readSlice bs 88 16 = bs := by
    simp only [AtomSep.Pure.readSlice]
    repeat (rw [SessionClone2.drop_take_merge]; simp only [Nat.reduceAdd])
    rw [List.drop_zero]; exact List.take_of_length_le (by pm_omega)
  have hl : ∀ off k, off + k ≤ 104 → (AtomSep.Pure.readSlice bs off k).length = k := fun off k hk => by simp [AtomSep.Pure.readSlice, h]; pm_omega
  conv_lhs => rw [← hcat]
  repeat (rw [ptsTo_append (by simp [hl 0 8 (by decide), hl 8 16 (by decide), hl 24 16 (by decide), hl 40 16 (by decide), hl 56 16 (by decide), hl 72 16 (by decide), hl 88 16 (by decide)])]; simp only [List.length_append, hl 0 8 (by decide), hl 8 16 (by decide), hl 24 16 (by decide), hl 40 16 (by decide), hl 56 16 (by decide), hl 72 16 (by decide), Nat.reduceAdd, sepConj_assoc])

private theorem split_104_b15 (a : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 104) :
    ptsTo a .full bs = (ptsTo a .full (AtomSep.Pure.readSlice bs 0 16) ∗
      ptsTo (a + 16#64) .full (AtomSep.Pure.readSlice bs 16 16) ∗ ptsTo (a + 32#64) .full (AtomSep.Pure.readSlice bs 32 16) ∗
      ptsTo (a + 48#64) .full (AtomSep.Pure.readSlice bs 48 16) ∗ ptsTo (a + 64#64) .full (AtomSep.Pure.readSlice bs 64 16) ∗
      ptsTo (a + 80#64) .full (AtomSep.Pure.readSlice bs 80 16) ∗ ptsTo (a + 96#64) .full (AtomSep.Pure.readSlice bs 96 8)) := by
  have hcat : AtomSep.Pure.readSlice bs 0 16 ++ AtomSep.Pure.readSlice bs 16 16 ++ AtomSep.Pure.readSlice bs 32 16 ++
      AtomSep.Pure.readSlice bs 48 16 ++ AtomSep.Pure.readSlice bs 64 16 ++ AtomSep.Pure.readSlice bs 80 16 ++
      AtomSep.Pure.readSlice bs 96 8 = bs := by
    simp only [AtomSep.Pure.readSlice]
    repeat (rw [SessionClone2.drop_take_merge]; simp only [Nat.reduceAdd])
    rw [List.drop_zero]; exact List.take_of_length_le (by pm_omega)
  have hl : ∀ off k, off + k ≤ 104 → (AtomSep.Pure.readSlice bs off k).length = k := fun off k hk => by simp [AtomSep.Pure.readSlice, h]; pm_omega
  conv_lhs => rw [← hcat]
  repeat (rw [ptsTo_append (by simp [hl 0 16 (by decide), hl 16 16 (by decide), hl 32 16 (by decide), hl 48 16 (by decide), hl 64 16 (by decide), hl 80 16 (by decide), hl 96 8 (by decide)])]; simp only [List.length_append, hl 0 16 (by decide), hl 16 16 (by decide), hl 32 16 (by decide), hl 48 16 (by decide), hl 64 16 (by decide), hl 80 16 (by decide), Nat.reduceAdd, sepConj_assoc])

private theorem d64_preserve_step (v : BitVec 128) (u : BitVec 64) :
    (((v.truncate 64).zeroExtend 128 &&& 0x0000000000000000ffffffffffffffff#128) ||| (u.zeroExtend 128 <<< 64)).truncate 64 = v.truncate 64 := by
  bv_solve

/-! ## 2. Main VDec Proof (`session_structure_clone_gen_ok`) & Top-Level Contracts -/
set_option maxHeartbeats 2400000 in
theorem session_structure_clone_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {chainStack : Nat}
    (m : MallocngIface onExit pl) (srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (physAvail slotsAvail : Nat)
    (ssPhys ssSlots : ProtoSessionData → Nat)
    (chainHeap : Nat → Nat → SepProp) (rcBufPhys rcBufSlots : Nat → Nat) (chPhys chSlots : ProtoChainData → Nat)
    (chPhys0 chSlots0 pa5 sa5 : Nat)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionSerializeCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrcAlloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (unifiedRdlAllocSpec chainHeap m.Block MAX_MALLOC_REQ rcBufPhys rcBufSlots pa sa m.mallocStackNeed))
    (hchain : ∀ (sretPtr srcPtr : BitVec 64) (ch : ProtoChainData) (pa sa : Nat),
      AbiCallOk onExit (pl.atomAddr protoChainCloneAtom.id) ctx
        (protoChainCloneCostSpec chainHeap m.Block srcBlock chPhys chSlots sretPtr srcPtr dq ch pa sa m.mallocStackNeed chainStack))
    (hpre_le_p : vecU8ClonePhysCost sd.localIdentityPublic + vecU8ClonePhysCost sd.remoteIdentityPublic + vecU8ClonePhysCost sd.rootKey ≤ ssPhys sd)
    (hpre_le_s : vecU8CloneSlotsCost sd.localIdentityPublic + vecU8CloneSlotsCost sd.remoteIdentityPublic + vecU8CloneSlotsCost sd.rootKey ≤ ssSlots sd)
    (hch_le_p : ssPhys sd ≤ physAvail → optChainCost chPhys sd.senderChain + vecChainCost rcBufPhys chPhys sd.receiverChains ≤ chPhys0)
    (hch_le_s : ssSlots sd ≤ slotsAvail → optChainCost chSlots sd.senderChain + vecChainCost rcBufSlots chSlots sd.receiverChains ≤ chSlots0)
    (hpa5_le : ssPhys sd ≤ physAvail → optPendingPreKeyClonePhysCost sd.pendingPreKey + optPendingKyberClonePhysCost sd.pendingKyberPreKey + vecU8ClonePhysCost sd.aliceBaseKey + vecU8ClonePhysCost sd.pqRatchetState ≤ pa5)
    (hsa5_le : ssSlots sd ≤ slotsAvail → optPendingPreKeyCloneSlotsCost sd.pendingPreKey + optPendingKyberCloneSlotsCost sd.pendingKyberPreKey + vecU8CloneSlotsCost sd.aliceBaseKey + vecU8CloneSlotsCost sd.pqRatchetState ≤ sa5)
    (hpa5_cost : ssPhys sd ≤ physAvail → pa5 - optPendingPreKeyClonePhysCost sd.pendingPreKey - optPendingKyberClonePhysCost sd.pendingKyberPreKey - vecU8ClonePhysCost sd.aliceBaseKey - vecU8ClonePhysCost sd.pqRatchetState = physAvail - ssPhys sd)
    (hsa5_cost : ssSlots sd ≤ slotsAvail → sa5 - optPendingPreKeyCloneSlotsCost sd.pendingPreKey - optPendingKyberCloneSlotsCost sd.pendingKyberPreKey - vecU8CloneSlotsCost sd.aliceBaseKey - vecU8CloneSlotsCost sd.pqRatchetState = slotsAvail - ssSlots sd)
    (henter : ssPhys sd ≤ physAvail → ssSlots sd ≤ slotsAvail →
      m.Heap (physAvail - vecU8ClonePhysCost sd.localIdentityPublic - vecU8ClonePhysCost sd.remoteIdentityPublic - vecU8ClonePhysCost sd.rootKey)
             (slotsAvail - vecU8CloneSlotsCost sd.localIdentityPublic - vecU8CloneSlotsCost sd.remoteIdentityPublic - vecU8CloneSlotsCost sd.rootKey) ⊢
        chainHeap chPhys0 chSlots0)
    (hexit : ssPhys sd ≤ physAvail → ssSlots sd ≤ slotsAvail →
      chainHeap (chPhys0 - optChainCost chPhys sd.senderChain - vecChainCost rcBufPhys chPhys sd.receiverChains)
                (chSlots0 - optChainCost chSlots sd.senderChain - vecChainCost rcBufSlots chSlots sd.receiverChains) ⊢
        m.Heap pa5 sa5)
    (hcs_ge : 208 ≤ chainStack := by decide) :
    AbiCallOk onExit (pl.atomAddr sessionStructureCloneAtom.id) ctx (sessionStructureCloneCostSpec m.Heap m.Block srcBlock ssPhys ssSlots sretPtr srcPtr dq sd physAvail slotsAvail m.mallocStackNeed chainStack) := by
  have hcode : ctx ⊢ CodeAtomLoaded sessionStructureCloneAtom pl := Entails.trans hctx (by unfold ProtocolSessionSerializeCoreCtx; sep_cancel)
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have hlt63 := max_malloc_req_lt_pow63
  let spec0 := sessionStructureCloneCostSpec m.Heap m.Block srcBlock ssPhys ssSlots sretPtr srcPtr dq sd physAvail slotsAvail m.mallocStackNeed chainStack
  let mcs := chainStack + m.mallocStackNeed
  let callees : VDec.IR.CalleeEnv := calleeEnvOfList pl protoSessionStructCloneMachCFG.symSigs
    [ fun s => (∃ pa sa, s = abiCallSpec 2 1 (unifiedRdlAllocSpec m.Heap m.Block MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost pa sa m.mallocStackNeed)) ∨
        (∃ pa sa, s = abiCallSpec 2 1 (unifiedRdlAllocSpec chainHeap m.Block MAX_MALLOC_REQ rcBufPhys rcBufSlots pa sa m.mallocStackNeed))
    , fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec
    , fun s => ∃ bs, s = abiCallSpec 3 1 (memcpyUninitSpec dq bs)
    , fun s => ∃ sretP srcP ch pa sa, s = abiCallSpec 2 1 (protoChainCloneCostSpec chainHeap m.Block srcBlock chPhys chSlots sretP srcP dq ch pa sa m.mallocStackNeed chainStack) ]
  refine VDec.Lift.liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds
    sessionStructureCloneAtom protoSessionStructCloneMachCFG
    protoSessionStructCloneHints protoSessionStructCloneIR
    callees spec0 2 1 mcs hcode
    protoSessionStructClone_decompiled protoSessionStructClone_all64
    rfl rfl rfl (hstack := by dsimp [spec0, sessionStructureCloneCostSpec, protoSessionStructCloneHints, mcs]; pm_omega) ⟨fun _ => rfl, fun _ _ => rfl⟩
    (VDec.Lift.calleeAbiEnv_ofList fun i _ h => match i with
      | 0 => by
          cases h; exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers sessionStructureCloneAtom.id r.offset) fun _ hdisj => by
            rcases hdisj with ⟨pa, sa, hs⟩ | ⟨pa, sa, hs⟩
            · exact ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [unifiedRdlAllocSpec, mcs]; pm_omega, rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm⟩
            · exact ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [unifiedRdlAllocSpec, mcs]; pm_omega, hrcAlloc pa sa⟩
      | 1 => by
          cases h; exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers sessionStructureCloneAtom.id r.offset)
            fun _ hs => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [rustNoAllocShimSpec, mcs]; pm_omega, hshim⟩
      | 2 => by
          cases h; exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers sessionStructureCloneAtom.id r.offset)
            fun _ ⟨bs, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [memcpyUninitSpec, mcs]; pm_omega, memcpy_in_rt dq bs hpl hrt⟩
      | 3 => by
          cases h; exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hpl.no_veneers sessionStructureCloneAtom.id r.offset)
            fun _ ⟨sretP, srcP, ch, pa, sa, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [protoChainCloneCostSpec, mcs]; pm_omega, hchain sretP srcP ch pa sa⟩
      | _ + 4 => by cases h)
    ?_ (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp [mcs]; pm_omega))
  intro ab args hab
  have ⟨_, hab0_bnd⟩ := hab 0 328 rfl
  have hUSER : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hab0_328 : (ab 0).toNat + 328 ≤ 2 ^ 64 := by pm_omega
  rcases hpack : VDec.Lift.packArgsAux {} 0 2 args with _ | rb0
  · change VDec.IR.IRReaches _ _ _ _ _ _ (Option.elim (VDec.Lift.packArgsAux {} 0 2 args) ⌜False⌝ _ ∗ _) _
    rw [hpack]; dsimp only [Option.elim]; ir_pure_left h; exact h.elim
  rcases args with _ | ⟨v0, r0⟩; · simp [VDec.Lift.packArgsAux] at hpack
  cases v0 <;> try simp [VDec.Lift.packArgsAux] at hpack
  rcases r0 with _ | ⟨v1, r1⟩; · simp [VDec.Lift.packArgsAux] at hpack
  cases v1 <;> try simp [VDec.Lift.packArgsAux] at hpack
  rcases r1 with _ | _ <;> try simp [VDec.Lift.packArgsAux] at hpack
  rename_i x0Val x1Val
  change VDec.IR.IRReaches _ _ _ _ _ _ (spec0.pre { x0 := x0Val, x1 := x1Val } ∗ ptsToUninit (ab 0) 328 ∗ emp) _
  let post : List VDec.IR.Val → SepProp := fun rv =>
    (abiCallSpec 2 1 spec0).post [.i64 x0Val, .i64 x1Val] rv ∗ VDec.IR.allocasUninit ab protoSessionStructCloneIR.allocas 0
  let tPost : List VDec.IR.Val → SepProp := VDec.Lift.abiCallPost spec0 [.i64 x0Val, .i64 x1Val] 1
  change VDec.IR.IRReaches protoSessionStructCloneIR callees ab post 0 [.i64 x0Val, .i64 x1Val] _ tPost
  dsimp only [spec0, sessionStructureCloneCostSpec]
  ir_pure_left ⟨hx0, hx1, hsret344, ⟨hlocMax, hremMax, hrootMax, hscBnd, hchs104Max, hchsAll, hppkMax, hpkbMax, haliceMax, hpqMax⟩, hpa0, hsa0⟩
  subst x0Val x1Val
  have hpa5_le' := hpa5_le hpa0; have hsa5_le' := hsa5_le hsa0
  have hpa5_cost' := hpa5_cost hpa0; have hsa5_cost' := hsa5_cost hsa0
  have hch_le_p' := hch_le_p hpa0; have hch_le_s' := hch_le_s hsa0
  let pa1 := physAvail - vecU8ClonePhysCost sd.localIdentityPublic; let sa1 := slotsAvail - vecU8CloneSlotsCost sd.localIdentityPublic
  let pa2 := pa1 - vecU8ClonePhysCost sd.remoteIdentityPublic; let sa2 := sa1 - vecU8CloneSlotsCost sd.remoteIdentityPublic
  let pa3 := pa2 - vecU8ClonePhysCost sd.rootKey; let sa3 := sa2 - vecU8CloneSlotsCost sd.rootKey
  let chPhys1 := chPhys0 - optChainCost chPhys sd.senderChain; let chSlots1 := chSlots0 - optChainCost chSlots sd.senderChain
  let chPhys2 := chPhys1 - vecChainCost rcBufPhys chPhys sd.receiverChains; let chSlots2 := chSlots1 - vecChainCost rcBufSlots chSlots sd.receiverChains
  let pa6 := pa5 - optPendingPreKeyClonePhysCost sd.pendingPreKey; let sa6 := sa5 - optPendingPreKeyCloneSlotsCost sd.pendingPreKey
  let pa7 := pa6 - optPendingKyberClonePhysCost sd.pendingKyberPreKey; let sa7 := sa6 - optPendingKyberCloneSlotsCost sd.pendingKyberPreKey
  let pa8 := pa7 - vecU8ClonePhysCost sd.aliceBaseKey; let sa8 := sa7 - vecU8CloneSlotsCost sd.aliceBaseKey
  let paEnd := physAvail - ssPhys sd; let saEnd := slotsAvail - ssSlots sd
  dsimp only [SessionStructureOwn, RustVecU8Own, VecProtoChainOwn]
  ir_pure_left hsrc344
  ir_exists cL; ir_exists bL; ir_pure_left ⟨hsL24, hleL, hcL63, hneL, hbndL⟩
  ir_exists cR; ir_exists bR; ir_pure_left ⟨hsR24, hleR, hcR63, hneR, hbndR⟩
  ir_exists cRt; ir_exists bRt; ir_pure_left ⟨hsRt24, hleRt, hcRt63, hneRt, hbndRt⟩
  ir_exists cChs; ir_exists bChs; ir_pure_left ⟨hsChs24, hleChs, hcChs63, h104Chs, hneChs, halChs, hbndChs⟩
  ir_exists cA; ir_exists bA; ir_pure_left ⟨hsA24, hleA, hcA63, hneA, hbndA⟩
  ir_exists cP; ir_exists bP; ir_pure_left ⟨hsP24, hleP, hcP63, hneP, hbndP⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hreg_eq : ∀ (p : BitVec 64) (d : Dfrac),
      (ptsToU32 (p + 336#64) d sd.remoteRegistrationId ∗ ptsToU32 (p + 340#64) d sd.localRegistrationId) =
      ptsTo (p + 336#64) d (leBytes32 sd.remoteRegistrationId ++ leBytes32 sd.localRegistrationId) := fun p d => by
    dsimp only [ptsToU32]; rw [ptsTo_append (by simp)]; simp [BitVec.add_assoc]
  ir_sep_apply (Entails.of_eq (hreg_eq srcPtr dq))
  let SrcEarly : SepProp :=
    ptsToU64 srcPtr dq (BitVec.ofNat 64 cL) ∗ ptsToU64 (srcPtr + 8#64) dq bL ∗ ptsToU64 (srcPtr + 16#64) dq (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
      (if cL = 0 then emp else ptsTo bL dq sd.localIdentityPublic ∗ if dq = .full then ptsToUninit (bL + BitVec.ofNat 64 sd.localIdentityPublic.length) (cL - sd.localIdentityPublic.length) ∗ srcBlock bL cL else emp) ∗
    ptsToU64 (srcPtr + 24#64) dq (BitVec.ofNat 64 cR) ∗ ptsToU64 (srcPtr + 32#64) dq bR ∗ ptsToU64 (srcPtr + 40#64) dq (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
      (if cR = 0 then emp else ptsTo bR dq sd.remoteIdentityPublic ∗ if dq = .full then ptsToUninit (bR + BitVec.ofNat 64 sd.remoteIdentityPublic.length) (cR - sd.remoteIdentityPublic.length) ∗ srcBlock bR cR else emp) ∗
    ptsToU64 (srcPtr + 48#64) dq (BitVec.ofNat 64 cRt) ∗ ptsToU64 (srcPtr + 56#64) dq bRt ∗ ptsToU64 (srcPtr + 64#64) dq (BitVec.ofNat 64 sd.rootKey.length) ∗
      (if cRt = 0 then emp else ptsTo bRt dq sd.rootKey ∗ if dq = .full then ptsToUninit (bRt + BitVec.ofNat 64 sd.rootKey.length) (cRt - sd.rootKey.length) ∗ srcBlock bRt cRt else emp) ∗
    ptsToU32 (srcPtr + 328#64) dq sd.sessionVersion ∗ ptsToU32 (srcPtr + 332#64) dq sd.previousCounter
  let SrcMid : SepProp :=
    ptsToU64 (srcPtr + 72#64) dq (BitVec.ofNat 64 cChs) ∗ ptsToU64 (srcPtr + 80#64) dq bChs ∗ ptsToU64 (srcPtr + 88#64) dq (BitVec.ofNat 64 sd.receiverChains.length) ∗
      (if cChs = 0 then emp else ProtoChainSliceOwn srcBlock bChs dq sd.receiverChains ∗ if dq = .full then ptsToUninit (bChs + BitVec.ofNat 64 (104 * sd.receiverChains.length)) (104 * (cChs - sd.receiverChains.length)) ∗ srcBlock bChs (104 * cChs) else emp) ∗
    OptProtoChainOwn srcBlock (srcPtr + 144#64) dq sd.senderChain
  let SrcLate : SepProp :=
    ptsToU64 (srcPtr + 96#64) dq (BitVec.ofNat 64 cA) ∗ ptsToU64 (srcPtr + 104#64) dq bA ∗ ptsToU64 (srcPtr + 112#64) dq (BitVec.ofNat 64 sd.aliceBaseKey.length) ∗
      (if cA = 0 then emp else ptsTo bA dq sd.aliceBaseKey ∗ if dq = .full then ptsToUninit (bA + BitVec.ofNat 64 sd.aliceBaseKey.length) (cA - sd.aliceBaseKey.length) ∗ srcBlock bA cA else emp) ∗
    ptsToU64 (srcPtr + 120#64) dq (BitVec.ofNat 64 cP) ∗ ptsToU64 (srcPtr + 128#64) dq bP ∗ ptsToU64 (srcPtr + 136#64) dq (BitVec.ofNat 64 sd.pqRatchetState.length) ∗
      (if cP = 0 then emp else ptsTo bP dq sd.pqRatchetState ∗ if dq = .full then ptsToUninit (bP + BitVec.ofNat 64 sd.pqRatchetState.length) (cP - sd.pqRatchetState.length) ∗ srcBlock bP cP else emp) ∗
    OptPendingPreKeyOwn srcBlock (srcPtr + 248#64) dq sd.pendingPreKey ∗ OptPendingKyberOwn srcBlock (srcPtr + 296#64) dq sd.pendingKyberPreKey ∗
    ptsTo (srcPtr + 336#64) dq (leBytes32 sd.remoteRegistrationId ++ leBytes32 sd.localRegistrationId)
  have hpackSrc : (SrcEarly ∗ SrcMid ∗ SrcLate) ⊢ SessionStructureOwn srcBlock srcPtr dq sd := by
    dsimp only [SessionStructureOwn, SrcEarly, SrcMid, SrcLate]; rw [pure_eq_emp hsrc344, emp_sepConj]
    have pL := pack_rustVecU8Src (block := srcBlock) (ptr := srcPtr) (bufPtr := bL) (dq := dq) (cap := cL) (bs := sd.localIdentityPublic) ⟨hsL24, hleL, hcL63, hneL, hbndL⟩
    have pR := pack_rustVecU8Src (block := srcBlock) (ptr := srcPtr + 24#64) (bufPtr := bR) (dq := dq) (cap := cR) (bs := sd.remoteIdentityPublic) ⟨hsR24, hleR, hcR63, hneR, hbndR⟩
    have pRt := pack_rustVecU8Src (block := srcBlock) (ptr := srcPtr + 48#64) (bufPtr := bRt) (dq := dq) (cap := cRt) (bs := sd.rootKey) ⟨hsRt24, hleRt, hcRt63, hneRt, hbndRt⟩
    have pA := pack_rustVecU8Src (block := srcBlock) (ptr := srcPtr + 96#64) (bufPtr := bA) (dq := dq) (cap := cA) (bs := sd.aliceBaseKey) ⟨hsA24, hleA, hcA63, hneA, hbndA⟩
    have pP := pack_rustVecU8Src (block := srcBlock) (ptr := srcPtr + 120#64) (bufPtr := bP) (dq := dq) (cap := cP) (bs := sd.pqRatchetState) ⟨hsP24, hleP, hcP63, hneP, hbndP⟩
    have pChs : (ptsToU64 (srcPtr + 72#64) dq (BitVec.ofNat 64 cChs) ∗ ptsToU64 (srcPtr + 80#64) dq bChs ∗ ptsToU64 (srcPtr + 88#64) dq (BitVec.ofNat 64 sd.receiverChains.length) ∗
        (if cChs = 0 then emp else ProtoChainSliceOwn srcBlock bChs dq sd.receiverChains ∗ if dq = .full then ptsToUninit (bChs + BitVec.ofNat 64 (104 * sd.receiverChains.length)) (104 * (cChs - sd.receiverChains.length)) ∗ srcBlock bChs (104 * cChs) else emp)) ⊢
        VecProtoChainOwn srcBlock (srcPtr + 72#64) dq sd.receiverChains := by
      dsimp only [VecProtoChainOwn]; refine Entails.trans ?_ (sepExists_intro _ cChs); refine Entails.trans ?_ (sepExists_intro _ bChs)
      rw [pure_eq_emp ⟨hsChs24, hleChs, hcChs63, h104Chs, hneChs, halChs, hbndChs⟩, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at pL pR pRt pA pP
    rw [← hreg_eq srcPtr dq]; sep_rw [pL, pR, pRt, pA, pP, pChs]; sep_perm
  -- Fixed scratch unused slots of `ab 0`
  let AbUnused : SepProp := ptsToUninit (ab 0 + 48#64) 4 ∗ ptsToUninit (ab 0 + 96#64) 4 ∗ ptsToUninit (ab 0 + 200#64) 8 ∗ ptsToUninit (ab 0 + 208#64) 104 ∗ ptsToUninit (ab 0 + 312#64) 16
  let AbEarly (oLoc oRem oRoot : BitVec 64) : SepProp :=
    ptsToU32 (ab 0 + 52#64) .full sd.previousCounter ∗ ptsToU64 (ab 0 + 56#64) .full oRoot ∗ ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
    ptsToU64 (ab 0 + 72#64) .full oRem ∗ ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
    ptsToU64 (ab 0 + 88#64) .full oLoc ∗ ptsToU32 (ab 0 + 100#64) .full sd.sessionVersion
  let AbSc (wSc0 : BitVec 64) (q70 q80 q90 qa0 qb0 qc0 : BitVec 128) : SepProp :=
    ptsToU64 (ab 0 + 40#64) .full wSc0 ∗ ptsTo (ab 0 + 104#64) .full (leBytes128 q70) ∗ ptsTo (ab 0 + 120#64) .full (leBytes128 q80) ∗
    ptsTo (ab 0 + 136#64) .full (leBytes128 q90) ∗ ptsTo (ab 0 + 152#64) .full (leBytes128 qa0) ∗
    ptsTo (ab 0 + 168#64) .full (leBytes128 qb0) ∗ ptsTo (ab 0 + 184#64) .full (leBytes128 qc0)
  let AbPpk (wPpkTs wPpkBuf : BitVec 64) (wPpkSpk : BitVec 32) : SepProp :=
    ptsToU64 (ab 0 + 8#64) .full wPpkTs ∗ ptsToU64 (ab 0 + 16#64) .full wPpkBuf ∗ ptsToU32 (ab 0 + 28#64) .full wPpkSpk
  let AbPkb (wKbCap wKbBuf : BitVec 64) (wKbId : BitVec 32) : SepProp :=
    ptsToU64 (ab 0) .full wKbBuf ∗ ptsToU32 (ab 0 + 24#64) .full wKbId ∗ ptsToU64 (ab 0 + 32#64) .full wKbCap
  let ClonedEarly (oLoc oRem oRoot oChs wSc0 : BitVec 64) (q70 q80 q90 qa0 qb0 qc0 : BitVec 128) : SepProp :=
    ClonedVecParts m.Block oLoc sd.localIdentityPublic ∗ ClonedVecParts m.Block oRem sd.remoteIdentityPublic ∗
    ClonedVecParts m.Block oRoot sd.rootKey ∗ ClonedVecChainParts m.Block oChs sd.receiverChains ∗
    ClonedOptScParts m.Block (sretPtr + 144#64) wSc0 q70 q80 q90 qa0 qb0 qc0 sd.senderChain
  let regWord : BitVec 64 := word64OfBytesLE (leBytes32 sd.remoteRegistrationId ++ leBytes32 sd.localRegistrationId) 0
  -- Stage 7 (B37 → B38 → B39 → ret): write all 344B to sretPtr and return
  have hblk37 : ∀ oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs wKbCap wKbBuf oA oP wOpt0 wOpt1 x0e
      (wPpkSpk wKbId : BitVec 32) (q70 q80 q90 qa0 qb0 qc0 : BitVec 128) (v8 : BitVec 128),
      v8.truncate 64 = regWord →
      VDec.IR.IRReaches protoSessionStructCloneIR callees ab post 37
        [.i64 (BitVec.ofNat 64 sd.localIdentityPublic.length), .i64 sretPtr, .i64 oChs, .i64 (BitVec.ofNat 64 sd.receiverChains.length),
         .i64 wPpkCap, .i64 wOpt0, .i64 wOpt1, .v128 v8, .i64 (BitVec.ofNat 64 sd.aliceBaseKey.length), .i64 oA,
         .i64 (BitVec.ofNat 64 sd.pqRatchetState.length), .i64 oP, .i64 x0e]
        (ptsToUninit sretPtr 344 ∗ AbUnused ∗ AbEarly oLoc oRem oRoot ∗ AbSc wSc0 q70 q80 q90 qa0 qb0 qc0 ∗
         AbPpk wPpkTs wPpkBuf wPpkSpk ∗ AbPkb wKbCap wKbBuf wKbId ∗
         ClonedEarly oLoc oRem oRoot oChs wSc0 q70 q80 q90 qa0 qb0 qc0 ∗
         ClonedOptPpkParts m.Block wPpkCap wPpkBuf wPpkTs (wOpt0.truncate 32) (wOpt1.truncate 32) wPpkSpk sd.pendingPreKey ∗
         ClonedOptPkbParts m.Block wKbCap wKbBuf wKbId sd.pendingKyberPreKey ∗
         ClonedVecParts m.Block oA sd.aliceBaseKey ∗ ClonedVecParts m.Block oP sd.pqRatchetState ∗
         SrcEarly ∗ SrcMid ∗ SrcLate ∗ m.Heap paEnd saEnd) (tailPost := tPost) := by
    intro oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs wKbCap wKbBuf oA oP wOpt0 wOpt1 x0e wPpkSpk wKbId q70 q80 q90 qa0 qb0 qc0 v8 hv8
    ir_sep_apply (Entails.of_eq (split_uninit_sret344 sretPtr))
    dsimp only [AbEarly, AbSc, AbPpk, AbPkb]
    ir_enter; ir_steps; ir_enter; ir_steps; ir_enter; repeat ir_step_mem
    ir_materialize_uninit (sretPtr + 292#64) ppkPad4 hppkPad4
    ir_materialize_uninit (sretPtr + 324#64) kbPad4 hkbPad4
    ir_sep_rw [forget_u64 (ab 0) wKbBuf, forget_u64 (ab 0 + 8#64) wPpkTs, forget_u64 (ab 0 + 16#64) wPpkBuf,
      forget_u32 (ab 0 + 24#64) wKbId, forget_u32 (ab 0 + 28#64) wPpkSpk, forget_u64 (ab 0 + 32#64) wKbCap,
      forget_u64 (ab 0 + 40#64) wSc0, forget_u32 (ab 0 + 52#64) sd.previousCounter, forget_u64 (ab 0 + 56#64) oRoot,
      forget_u64 (ab 0 + 64#64) (BitVec.ofNat 64 sd.rootKey.length), forget_u64 (ab 0 + 72#64) oRem,
      forget_u64 (ab 0 + 80#64) (BitVec.ofNat 64 sd.remoteIdentityPublic.length), forget_u64 (ab 0 + 88#64) oLoc,
      forget_u32 (ab 0 + 100#64) sd.sessionVersion, forget_16 (ab 0 + 104#64) q70, forget_16 (ab 0 + 120#64) q80,
      forget_16 (ab 0 + 136#64) q90, forget_16 (ab 0 + 152#64) qa0, forget_16 (ab 0 + 168#64) qb0, forget_16 (ab 0 + 184#64) qc0]
    have hrejoin80 : (ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 88#64) 8) ⊢ ptsToUninit (ab 0 + 80#64) 16 :=
      Entails.of_eq (by rw [show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add (by decide)]; simp [BitVec.add_assoc])
    have hrejoin104 : (ptsToUninit (ab 0 + 104#64) 16 ∗ ptsToUninit (ab 0 + 120#64) 16) ⊢ ptsToUninit (ab 0 + 104#64) 32 :=
      Entails.of_eq (by rw [show (32 : Nat) = 16 + 16 from rfl, ptsToUninit_add (by decide)]; simp [BitVec.add_assoc])
    have hrejoin136 : (ptsToUninit (ab 0 + 136#64) 16 ∗ ptsToUninit (ab 0 + 152#64) 16) ⊢ ptsToUninit (ab 0 + 136#64) 32 :=
      Entails.of_eq (by rw [show (32 : Nat) = 16 + 16 from rfl, ptsToUninit_add (by decide)]; simp [BitVec.add_assoc])
    have hrejoin168 : (ptsToUninit (ab 0 + 168#64) 16 ∗ ptsToUninit (ab 0 + 184#64) 16) ⊢ ptsToUninit (ab 0 + 168#64) 32 :=
      Entails.of_eq (by rw [show (32 : Nat) = 16 + 16 from rfl, ptsToUninit_add (by decide)]; simp [BitVec.add_assoc])
    ir_sep_apply hrejoin80; ir_sep_apply hrejoin104; ir_sep_apply hrejoin136; ir_sep_apply hrejoin168
    ir_steps
    dsimp only [post, abiCallSpec, VDec.Lift.abiCallPost, VDec.IR.allocasUninit, spec0, sessionStructureCloneCostSpec, protoSessionStructCloneIR, ClonedEarly, AbUnused, paEnd, saEnd]
    rw [hv8]
    have hreg : leBytes64 regWord = leBytes32 sd.remoteRegistrationId ++ leBytes32 sd.localRegistrationId := by
      dsimp only [regWord]; rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp), List.drop_zero, List.take_of_length_le (by simp)]
    rw [hreg]
    have hL := pack_clonedVecParts (block := m.Block) (hdrPtr := sretPtr) (outBuf := oLoc) (bs := sd.localIdentityPublic) (by pm_omega)
    have hR := pack_clonedVecParts (block := m.Block) (hdrPtr := sretPtr + 24#64) (outBuf := oRem) (bs := sd.remoteIdentityPublic) (by fast_bv)
    have hRt := pack_clonedVecParts (block := m.Block) (hdrPtr := sretPtr + 48#64) (outBuf := oRoot) (bs := sd.rootKey) (by fast_bv)
    have hChs := pack_clonedVecChainParts (block := m.Block) (hdrPtr := sretPtr + 72#64) (outBuf := oChs) (chs := sd.receiverChains) (by fast_bv)
    have hA := pack_clonedVecParts (block := m.Block) (hdrPtr := sretPtr + 96#64) (outBuf := oA) (bs := sd.aliceBaseKey) (by fast_bv)
    have hP := pack_clonedVecParts (block := m.Block) (hdrPtr := sretPtr + 120#64) (outBuf := oP) (bs := sd.pqRatchetState) (by fast_bv)
    have hSc := pack_clonedOptScParts m.Block (sretPtr + 144#64) wSc0 q70 q80 q90 qa0 qb0 qc0 sd.senderChain (by fast_bv)
    have hPpk := pack_clonedOptPpkParts m.Block (sretPtr + 248#64) wPpkCap wPpkBuf wPpkTs (wOpt0.truncate 32) (wOpt1.truncate 32) wPpkSpk ppkPad4 sd.pendingPreKey (by fast_bv) hppkPad4
    have hPkb := pack_clonedOptPkbParts m.Block (sretPtr + 296#64) wKbCap wKbBuf wKbId kbPad4 sd.pendingKyberPreKey (by fast_bv) hkbPad4
    have hpackDst : (RustVecU8Own m.Block sretPtr .full sd.localIdentityPublic ∗ RustVecU8Own m.Block (sretPtr + 24#64) .full sd.remoteIdentityPublic ∗ RustVecU8Own m.Block (sretPtr + 48#64) .full sd.rootKey ∗ VecProtoChainOwn m.Block (sretPtr + 72#64) .full sd.receiverChains ∗ RustVecU8Own m.Block (sretPtr + 96#64) .full sd.aliceBaseKey ∗ RustVecU8Own m.Block (sretPtr + 120#64) .full sd.pqRatchetState ∗ OptProtoChainOwn m.Block (sretPtr + 144#64) .full sd.senderChain ∗ OptPendingPreKeyOwn m.Block (sretPtr + 248#64) .full sd.pendingPreKey ∗ OptPendingKyberOwn m.Block (sretPtr + 296#64) .full sd.pendingKyberPreKey ∗ ptsToU32 (sretPtr + 328#64) .full sd.sessionVersion ∗ ptsToU32 (sretPtr + 332#64) .full sd.previousCounter ∗ ptsTo (sretPtr + 336#64) .full (leBytes32 sd.remoteRegistrationId ++ leBytes32 sd.localRegistrationId)) ⊢ SessionStructureOwn m.Block sretPtr .full sd := by
      dsimp only [SessionStructureOwn]; rw [pure_eq_emp hsret344, emp_sepConj, ← hreg_eq sretPtr .full]; sep_perm
    simp only [BitVec.add_assoc, BitVec.reduceAdd, AtomSep.Pure.word128OfBytesLE_leBytes128] at hL hR hRt hChs hA hP hSc hPpk hPkb ⊢
    rw [split_uninit_ab0 (ab 0)]
    sep_rw [hpackSrc, hL, hR, hRt, hChs, hA, hP, hSc, hPpk, hPkb, hpackDst]; sep_perm
  -- Stage 6 (B32/B36): clone pqRatchetState
  have hblk_pq : ∀ oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs wKbCap wKbBuf oA wOpt0 wOpt1 x0p
      (wPpkSpk wKbId : BitVec 32) (q70 q80 q90 qa0 qb0 qc0 v8 : BitVec 128),
      v8.truncate 64 = regWord →
      VDec.IR.IRReaches protoSessionStructCloneIR callees ab post (if sd.pqRatchetState.length = 0 then 36 else 32)
        (if sd.pqRatchetState.length = 0
         then [.i64 (BitVec.ofNat 64 sd.localIdentityPublic.length), .i64 sretPtr, .i64 oChs, .i64 (BitVec.ofNat 64 sd.receiverChains.length),
               .i64 wPpkCap, .i64 wOpt0, .i64 wOpt1, .v128 v8, .i64 (BitVec.ofNat 64 sd.aliceBaseKey.length), .i64 oA, .i64 (BitVec.ofNat 64 sd.pqRatchetState.length), .i64 x0p]
         else [.i64 oA, .i64 wOpt0, .i64 wPpkCap, .i64 (BitVec.ofNat 64 sd.receiverChains.length), .i64 wOpt1, .i64 srcPtr,
               .i64 (BitVec.ofNat 64 sd.pqRatchetState.length), .i64 (BitVec.ofNat 64 sd.localIdentityPublic.length), .i64 sretPtr, .i64 oChs, .v128 v8, .i64 (BitVec.ofNat 64 sd.aliceBaseKey.length)])
        (ptsToUninit sretPtr 344 ∗ AbUnused ∗ AbEarly oLoc oRem oRoot ∗ AbSc wSc0 q70 q80 q90 qa0 qb0 qc0 ∗
         AbPpk wPpkTs wPpkBuf wPpkSpk ∗ AbPkb wKbCap wKbBuf wKbId ∗
         ClonedEarly oLoc oRem oRoot oChs wSc0 q70 q80 q90 qa0 qb0 qc0 ∗
         ClonedOptPpkParts m.Block wPpkCap wPpkBuf wPpkTs (wOpt0.truncate 32) (wOpt1.truncate 32) wPpkSpk sd.pendingPreKey ∗
         ClonedOptPkbParts m.Block wKbCap wKbBuf wKbId sd.pendingKyberPreKey ∗
         ClonedVecParts m.Block oA sd.aliceBaseKey ∗ SrcEarly ∗ SrcMid ∗ SrcLate ∗ m.Heap pa8 sa8) (tailPost := tPost) := by
    intro oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs wKbCap wKbBuf oA wOpt0 wOpt1 x0p wPpkSpk wKbId q70 q80 q90 qa0 qb0 qc0 v8 hv8
    by_cases hp0 : sd.pqRatchetState.length = 0
    · simp only [hp0, ↓reduceIte]; have hpnil : sd.pqRatchetState = [] := List.eq_nil_of_length_eq_zero hp0
      have hpE : paEnd = pa8 := by rw [show vecU8ClonePhysCost sd.pqRatchetState = 0 by simp [vecU8ClonePhysCost, hp0]] at hpa5_cost'; dsimp only [pa8, pa7, pa6, paEnd]; pm_omega
      have hsE : saEnd = sa8 := by rw [show vecU8CloneSlotsCost sd.pqRatchetState = 0 by simp [vecU8CloneSlotsCost, hp0]] at hsa5_cost'; dsimp only [sa8, sa7, sa6, saEnd]; pm_omega
      have hce : emp ⊢ ClonedVecParts m.Block 1#64 sd.pqRatchetState := hpnil ▸ clonedVecParts_empty m.Block
      ir_enter; rw [show (BitVec.zeroExtend 64 1#32 : BitVec 64) = 1#64 from rfl]
      have hk := hblk37 oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs wKbCap wKbBuf oA 1#64 wOpt0 wOpt1 x0p wPpkSpk wKbId q70 q80 q90 qa0 qb0 qc0 v8 hv8
      simp only [hp0] at hk; refine hk.conseq ?_; rw [hpE, hsE, ← emp_sepConj (m.Heap pa8 sa8)]; sep_rw [hce]; sep_perm
    · simp only [hp0, ↓reduceIte]; have hcP_ne : cP ≠ 0 := by pm_omega
      dsimp only [SrcLate]; simp only [hcP_ne, ↓reduceIte]
      ir_enter; ir_steps; ir_call (abiCallSpec 0 0 rustNoAllocShimSpec)
      · ir_steps; ir_call (abiCallSpec 2 1 (unifiedRdlAllocSpec m.Heap m.Block MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost pa8 sa8 m.mallocStackNeed))
        · let oP := r0; ir_pure_left ⟨hopNe, _, _, hopBnd⟩; ir_steps; ir_branch hoom; · exfalso; simp only [beq_iff_eq] at hoom; exact hopNe hoom
          ir_enter; ir_call (abiCallSpec 3 1 (memcpyUninitSpec dq sd.pqRatchetState))
          · ir_pure_left _; rw [ofNat64_toNat (by pm_omega)] at hopBnd ⊢; ir_steps
            have hpE : paEnd = pa8 - mallocPhysCost sd.pqRatchetState.length := by rw [show vecU8ClonePhysCost sd.pqRatchetState = mallocPhysCost sd.pqRatchetState.length by simp [vecU8ClonePhysCost, hp0]] at hpa5_cost'; dsimp only [pa8, pa7, pa6, paEnd]; pm_omega
            have hsE : saEnd = sa8 - mallocSlotsCost sd.pqRatchetState.length := by rw [show vecU8CloneSlotsCost sd.pqRatchetState = mallocSlotsCost sd.pqRatchetState.length by simp [vecU8CloneSlotsCost, hp0]] at hsa5_cost'; dsimp only [sa8, sa7, sa6, saEnd]; pm_omega
            have hcp := clonedVecParts_nonempty (block := m.Block) (outBuf := oP) hp0 (by pm_omega) hopNe hopBnd
            have hk := fun v (hv : v.truncate 64 = regWord) => hblk37 oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs wKbCap wKbBuf oA oP
              (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 wOpt0))))
              (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 wOpt1))))
              r0 wPpkSpk wKbId q70 q80 q90 qa0 qb0 qc0 v hv
            refine (hk _ ?_).conseq ?_
            · rw [d64_preserve_step]; exact hv8
            dsimp only [SrcLate]; simp only [ze64_trunc32, hcP_ne, ↓reduceIte, hpE, hsE]; sep_rw [hcp]; sep_perm
          · exact ⟨sd.pqRatchetState, rfl⟩
          · rw [ofNat64_toNat (by pm_omega)] at hopBnd; exact memcpy_u8_pure hpqMax hopBnd (by pm_omega)
        · exact Or.inl ⟨pa8, sa8, rfl⟩
        · exact alloc_u8_pure_ir mallocPhysCost mallocSlotsCost (by pm_omega) hpqMax (by rw [show vecU8ClonePhysCost sd.pqRatchetState = mallocPhysCost sd.pqRatchetState.length by simp [vecU8ClonePhysCost, hp0]] at hpa5_le'; dsimp only [pa8, pa7, pa6]; pm_omega) (by rw [show vecU8CloneSlotsCost sd.pqRatchetState = mallocSlotsCost sd.pqRatchetState.length by simp [vecU8CloneSlotsCost, hp0]] at hsa5_le'; dsimp only [sa8, sa7, sa6]; pm_omega)
      · exact rfl
  -- Stage 5 (B30/B35): clone aliceBaseKey
  have hblk_alice : ∀ oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs wKbCap wKbBuf wOpt0 wOpt1 x0a
      (wPpkSpk wKbId : BitVec 32) (q70 q80 q90 qa0 qb0 qc0 v8 : BitVec 128),
      v8.truncate 64 = regWord →
      VDec.IR.IRReaches protoSessionStructCloneIR callees ab post (if sd.aliceBaseKey.length = 0 then 35 else 30)
        (if sd.aliceBaseKey.length = 0
         then [.i64 srcPtr, .i64 wOpt0, .i64 wPpkCap, .i64 (BitVec.ofNat 64 sd.receiverChains.length), .i64 wOpt1,
               .i64 (BitVec.ofNat 64 sd.localIdentityPublic.length), .i64 sretPtr, .i64 oChs, .v128 v8, .i64 (BitVec.ofNat 64 sd.aliceBaseKey.length), .i64 x0a]
         else [.i64 srcPtr, .i64 (BitVec.ofNat 64 sd.aliceBaseKey.length), .i64 wOpt0, .i64 wPpkCap, .i64 (BitVec.ofNat 64 sd.receiverChains.length),
               .i64 wOpt1, .i64 (BitVec.ofNat 64 sd.localIdentityPublic.length), .i64 sretPtr, .i64 oChs, .v128 v8])
        (ptsToUninit sretPtr 344 ∗ AbUnused ∗ AbEarly oLoc oRem oRoot ∗ AbSc wSc0 q70 q80 q90 qa0 qb0 qc0 ∗
         AbPpk wPpkTs wPpkBuf wPpkSpk ∗ AbPkb wKbCap wKbBuf wKbId ∗
         ClonedEarly oLoc oRem oRoot oChs wSc0 q70 q80 q90 qa0 qb0 qc0 ∗
         ClonedOptPpkParts m.Block wPpkCap wPpkBuf wPpkTs (wOpt0.truncate 32) (wOpt1.truncate 32) wPpkSpk sd.pendingPreKey ∗
         ClonedOptPkbParts m.Block wKbCap wKbBuf wKbId sd.pendingKyberPreKey ∗
         SrcEarly ∗ SrcMid ∗ SrcLate ∗ m.Heap pa7 sa7) (tailPost := tPost) := by
    intro oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs wKbCap wKbBuf wOpt0 wOpt1 x0a wPpkSpk wKbId q70 q80 q90 qa0 qb0 qc0 v8 hv8
    by_cases ha0 : sd.aliceBaseKey.length = 0
    · simp only [ha0, ↓reduceIte]; have hanil : sd.aliceBaseKey = [] := List.eq_nil_of_length_eq_zero ha0
      have hp8 : pa8 = pa7 := by simp [pa8, vecU8ClonePhysCost, ha0]
      have hs8 : sa8 = sa7 := by simp [sa8, vecU8CloneSlotsCost, ha0]
      have hce : emp ⊢ ClonedVecParts m.Block 1#64 sd.aliceBaseKey := hanil ▸ clonedVecParts_empty m.Block
      dsimp only [SrcLate]; ir_enter; ir_steps; rw [show (BitVec.zeroExtend 64 1#32 : BitVec 64) = 1#64 from rfl]
      by_cases hp0 : sd.pqRatchetState.length = 0
      · ir_branch hbr; · exfalso; simp [hp0] at hbr
        have hk := hblk_pq oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs wKbCap wKbBuf 1#64 wOpt0 wOpt1 x0a wPpkSpk wKbId q70 q80 q90 qa0 qb0 qc0 v8 hv8
        simp only [hp0, ha0, ↓reduceIte] at hk ⊢; refine hk.conseq ?_; dsimp only [SrcLate]; rw [hp8, hs8, ← emp_sepConj (m.Heap pa7 sa7)]; simp only [ha0, hp0]; sep_rw [hce]; sep_perm
      · ir_branch hbr; swap; · exfalso; simp only [bne_eq_false_iff_eq] at hbr; exact hp0 ((ofNat64_eq_zero_iff (by pm_omega)).mp (beq_iff_eq.mpr hbr))
        have hk := hblk_pq oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs wKbCap wKbBuf 1#64 wOpt0 wOpt1 x0a wPpkSpk wKbId q70 q80 q90 qa0 qb0 qc0 v8 hv8
        simp only [hp0, ha0, ↓reduceIte] at hk ⊢; refine hk.conseq ?_; dsimp only [SrcLate]; rw [hp8, hs8, ← emp_sepConj (m.Heap pa7 sa7)]; simp only [ha0]; sep_rw [hce]; sep_perm
    · simp only [ha0, ↓reduceIte]; have hcA_ne : cA ≠ 0 := by pm_omega
      dsimp only [SrcLate]; simp only [hcA_ne, ↓reduceIte]
      ir_enter; ir_steps; ir_call (abiCallSpec 0 0 rustNoAllocShimSpec)
      · ir_steps; ir_call (abiCallSpec 2 1 (unifiedRdlAllocSpec m.Heap m.Block MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost pa7 sa7 m.mallocStackNeed))
        · let oA := r0; ir_pure_left ⟨hoaNe, _, _, hoaBnd⟩; ir_steps; ir_branch hoom; · exfalso; simp only [beq_iff_eq] at hoom; exact hoaNe hoom
          ir_enter; ir_call (abiCallSpec 3 1 (memcpyUninitSpec dq sd.aliceBaseKey))
          · ir_pure_left _; rw [ofNat64_toNat (by pm_omega)] at hoaBnd ⊢; ir_steps
            have hp8 : pa8 = pa7 - mallocPhysCost sd.aliceBaseKey.length := by simp [pa8, vecU8ClonePhysCost, ha0]
            have hs8 : sa8 = sa7 - mallocSlotsCost sd.aliceBaseKey.length := by simp [sa8, vecU8CloneSlotsCost, ha0]
            have hcp := clonedVecParts_nonempty (block := m.Block) (outBuf := oA) ha0 (by pm_omega) hoaNe hoaBnd
            by_cases hp0 : sd.pqRatchetState.length = 0
            · ir_branch hbr; swap; · exfalso; simp [hp0] at hbr
              have hk := fun v (hv : v.truncate 64 = regWord) => hblk_pq oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs wKbCap wKbBuf oA wOpt0 wOpt1 r0 wPpkSpk wKbId q70 q80 q90 qa0 qb0 qc0 v hv
              simp only [hp0, ↓reduceIte] at hk ⊢
              refine (hk _ (by repeat rw [d64_preserve_step]; exact hv8)).conseq ?_; dsimp only [SrcLate]; simp only [hcA_ne, hp0, ↓reduceIte, hp8, hs8]; sep_rw [hcp]; sep_perm
            · ir_branch hbr; · exfalso; exact hp0 ((ofNat64_eq_zero_iff (by pm_omega)).mp hbr)
              have hk := fun v (hv : v.truncate 64 = regWord) => hblk_pq oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs wKbCap wKbBuf oA wOpt0 wOpt1 r0 wPpkSpk wKbId q70 q80 q90 qa0 qb0 qc0 v hv
              simp only [hp0, ↓reduceIte] at hk
              refine (hk _ (by repeat rw [d64_preserve_step]; exact hv8)).conseq ?_; dsimp only [SrcLate]; simp only [hcA_ne, ↓reduceIte, hp8, hs8]; sep_rw [hcp]; sep_perm
          · exact ⟨sd.aliceBaseKey, rfl⟩
          · rw [ofNat64_toNat (by pm_omega)] at hoaBnd; exact memcpy_u8_pure haliceMax hoaBnd (by pm_omega)
        · exact Or.inl ⟨pa7, sa7, rfl⟩
        · exact alloc_u8_pure_ir mallocPhysCost mallocSlotsCost (by pm_omega) haliceMax (by rw [show vecU8ClonePhysCost sd.aliceBaseKey = mallocPhysCost sd.aliceBaseKey.length by simp [vecU8ClonePhysCost, ha0]] at hpa5_le'; dsimp only [pa7, pa6]; pm_omega) (by rw [show vecU8CloneSlotsCost sd.aliceBaseKey = mallocSlotsCost sd.aliceBaseKey.length by simp [vecU8CloneSlotsCost, ha0]] at hsa5_le'; dsimp only [sa7, sa6]; pm_omega)
      · exact rfl
  -- Stage 4 (B23/B27): clone pendingKyberPreKey
  have hblk_pkb : ∀ oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs wOpt0 wOpt1 x0k
      (wPpkSpk : BitVec 32) (q70 q80 q90 qa0 qb0 qc0 : BitVec 128),
      VDec.IR.IRReaches protoSessionStructCloneIR callees ab post (match sd.pendingKyberPreKey with | none => 23 | some _ => 27)
        (match sd.pendingKyberPreKey with
         | none => [.i64 vecNoneNicheWord, .i64 srcPtr, .i64 wOpt0, .i64 wPpkCap, .i64 (BitVec.ofNat 64 sd.receiverChains.length), .i64 wOpt1, .i64 (BitVec.ofNat 64 sd.localIdentityPublic.length), .i64 sretPtr, .i64 oChs, .i64 x0k]
         | some _ => [.i64 srcPtr, .i64 wOpt0, .i64 wPpkCap, .i64 (BitVec.ofNat 64 sd.receiverChains.length), .i64 wOpt1, .i64 (BitVec.ofNat 64 sd.localIdentityPublic.length), .i64 sretPtr, .i64 oChs, .i64 x0k])
        (ptsToUninit sretPtr 344 ∗ AbUnused ∗ AbEarly oLoc oRem oRoot ∗ AbSc wSc0 q70 q80 q90 qa0 qb0 qc0 ∗
         AbPpk wPpkTs wPpkBuf wPpkSpk ∗ ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 24#64) 4 ∗ ptsToUninit (ab 0 + 32#64) 8 ∗
         ClonedEarly oLoc oRem oRoot oChs wSc0 q70 q80 q90 qa0 qb0 qc0 ∗
         ClonedOptPpkParts m.Block wPpkCap wPpkBuf wPpkTs (wOpt0.truncate 32) (wOpt1.truncate 32) wPpkSpk sd.pendingPreKey ∗
         SrcEarly ∗ SrcMid ∗ SrcLate ∗ m.Heap pa6 sa6) (tailPost := tPost) := by
    intro oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs wOpt0 wOpt1 x0k wPpkSpk q70 q80 q90 qa0 qb0 qc0
    have hreg_tr : ((regWord).zeroExtend 128).truncate 64 = regWord := by bv_solve
    cases hkb : sd.pendingKyberPreKey with
    | none =>
      have hp7 : pa7 = pa6 := by simp [pa7, optPendingKyberClonePhysCost, hkb]
      have hs7 : sa7 = sa6 := by simp [sa7, optPendingKyberCloneSlotsCost, hkb]
      ir_materialize_uninit (ab 0) bKbBuf hbKbBuf; let iKbBuf := word64OfBytesLE bKbBuf 0; rw [ptsTo_eq_u64 _ _ hbKbBuf]
      ir_materialize_uninit (ab 0 + 24#64) bKbId hbKbId; let iKbId := word32OfBytesLE bKbId 0; rw [ptsTo_eq_u32 _ _ hbKbId]
      have hkb_n : emp ⊢ ClonedOptPkbParts m.Block vecNoneNicheWord iKbBuf iKbId sd.pendingKyberPreKey := by
        rw [hkb]; dsimp only [ClonedOptPkbParts]; rw [pure_eq_emp rfl]; exact Entails.rfl
      dsimp only [SrcLate]; ir_enter; ir_steps
      by_cases ha0 : sd.aliceBaseKey.length = 0
      · ir_branch hbr; · exfalso; simp [ha0] at hbr
        ir_enter
        have hk := hblk_alice oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs vecNoneNicheWord iKbBuf wOpt0 wOpt1 x0k wPpkSpk iKbId q70 q80 q90 qa0 qb0 qc0 _ hreg_tr
        simp only [ha0, ↓reduceIte] at hk ⊢; refine hk.conseq ?_; dsimp only [AbPkb, SrcLate]; rw [hp7, hs7, ← emp_sepConj (m.Heap pa6 sa6)]; simp only [ha0]; sep_rw [hkb_n]; sep_perm
      · ir_branch hbr; swap; · exfalso; simp only [bne_eq_false_iff_eq] at hbr; exact ha0 ((ofNat64_eq_zero_iff (by pm_omega)).mp (beq_iff_eq.mpr hbr))
        have hk := hblk_alice oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs vecNoneNicheWord iKbBuf wOpt0 wOpt1 x0k wPpkSpk iKbId q70 q80 q90 qa0 qb0 qc0 _ hreg_tr
        simp only [ha0, ↓reduceIte] at hk ⊢; refine hk.conseq ?_; dsimp only [AbPkb, SrcLate]; rw [hp7, hs7, ← emp_sepConj (m.Heap pa6 sa6)]; sep_rw [hkb_n]; sep_perm
    | some pkb =>
      have hpkbMax' : pkb.ciphertext.length ≤ MAX_MALLOC_REQ := by simpa [hkb] using hpkbMax
      dsimp only [SrcLate]; rw [hkb]; dsimp only [OptPendingKyberOwn, RustVecU8Own]
      ir_exists kbPad; ir_pure_left ⟨hsKb32, hkbPad⟩; ir_exists cKb; ir_exists bKb; ir_pure_left ⟨hsKb24, hleKb, hcKb63, hneKb, hbndKb⟩
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hpackKb : (ptsToU64 (srcPtr + 296#64) dq (BitVec.ofNat 64 cKb) ∗ ptsToU64 (srcPtr + 304#64) dq bKb ∗ ptsToU64 (srcPtr + 312#64) dq (BitVec.ofNat 64 pkb.ciphertext.length) ∗ (if cKb = 0 then emp else ptsTo bKb dq pkb.ciphertext ∗ if dq = .full then ptsToUninit (bKb + BitVec.ofNat 64 pkb.ciphertext.length) (cKb - pkb.ciphertext.length) ∗ srcBlock bKb cKb else emp) ∗ ptsToU32 (srcPtr + 320#64) dq pkb.preKeyId ∗ ptsTo (srcPtr + 324#64) dq kbPad) ⊢ OptPendingKyberOwn srcBlock (srcPtr + 296#64) dq (some pkb) := by
        dsimp only [OptPendingKyberOwn]; refine Entails.trans ?_ (sepExists_intro _ kbPad); rw [pure_eq_emp ⟨hsKb32, hkbPad⟩, emp_sepConj]
        have pk := pack_rustVecU8Src (block := srcBlock) (ptr := srcPtr + 296#64) (bufPtr := bKb) (dq := dq) (cap := cKb) (bs := pkb.ciphertext) ⟨hsKb24, hleKb, hcKb63, hneKb, hbndKb⟩
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at pk; sep_rw [pk]; sep_perm
      ir_enter; ir_steps
      by_cases hkb0 : pkb.ciphertext.length = 0
      · ir_branch hbr; swap; · exfalso; simp [hkb0] at hbr
        have hkbnil : pkb.ciphertext = [] := List.eq_nil_of_length_eq_zero hkb0
        have hp7 : pa7 = pa6 := by simp [pa7, optPendingKyberClonePhysCost, vecU8ClonePhysCost, hkb, hkb0]
        have hs7 : sa7 = sa6 := by simp [sa7, optPendingKyberCloneSlotsCost, vecU8CloneSlotsCost, hkb, hkb0]
        have hkb_e : emp ⊢ ClonedOptPkbParts m.Block 0#64 1#64 pkb.preKeyId sd.pendingKyberPreKey := by
          rw [hkb]; dsimp only [ClonedOptPkbParts]; rw [pure_eq_emp ⟨by simp [hkb0], rfl⟩, emp_sepConj, hkbnil]; exact clonedVecParts_empty m.Block
        ir_enter; ir_steps; rw [show (BitVec.zeroExtend 64 1#32 : BitVec 64) = 1#64 from rfl]
        by_cases ha0 : sd.aliceBaseKey.length = 0
        · ir_branch hbr2; · exfalso; simp [ha0] at hbr2
          have hk := hblk_alice oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs 0#64 1#64 wOpt0 wOpt1 x0k wPpkSpk pkb.preKeyId q70 q80 q90 qa0 qb0 qc0 _ hreg_tr
          simp only [ha0, ↓reduceIte] at hk ⊢; refine hk.conseq ?_; dsimp only [AbPkb, SrcLate]; rw [hkb, hp7, hs7, ← emp_sepConj (m.Heap pa6 sa6)]; simp only [ha0]; sep_rw [hpackKb, hkb_e]; simp only [hkb]; sep_perm
        · ir_branch hbr2; swap; · exfalso; simp only [bne_eq_false_iff_eq] at hbr2; exact ha0 ((ofNat64_eq_zero_iff (by pm_omega)).mp (beq_iff_eq.mpr hbr2))
          have hk := hblk_alice oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs 0#64 1#64 wOpt0 wOpt1 x0k wPpkSpk pkb.preKeyId q70 q80 q90 qa0 qb0 qc0 _ hreg_tr
          simp only [ha0, ↓reduceIte] at hk ⊢; refine hk.conseq ?_; dsimp only [AbPkb, SrcLate]; rw [hkb, hp7, hs7, ← emp_sepConj (m.Heap pa6 sa6)]; sep_rw [hpackKb, hkb_e]; simp only [hkb]; sep_perm
      · ir_branch hbr; · exfalso; exact hkb0 ((ofNat64_eq_zero_iff (by pm_omega)).mp hbr)
        have hcKb_ne : cKb ≠ 0 := by pm_omega
        simp only [hcKb_ne, ↓reduceIte] at hpackKb ⊢
        ir_enter; ir_steps; ir_call (abiCallSpec 0 0 rustNoAllocShimSpec)
        · ir_steps; ir_call (abiCallSpec 2 1 (unifiedRdlAllocSpec m.Heap m.Block MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost pa6 sa6 m.mallocStackNeed))
          · let oKb := r0; ir_pure_left ⟨hokbNe, _, _, hokbBnd⟩; ir_steps; ir_branch hoom; · exfalso; simp only [beq_iff_eq] at hoom; exact hokbNe hoom
            ir_enter; ir_steps; ir_call (abiCallSpec 3 1 (memcpyUninitSpec dq pkb.ciphertext))
            · ir_pure_left _; rw [ofNat64_toNat (by pm_omega)] at hokbBnd ⊢; ir_steps
              have hp7 : pa7 = pa6 - mallocPhysCost pkb.ciphertext.length := by simp [pa7, optPendingKyberClonePhysCost, vecU8ClonePhysCost, hkb, hkb0]
              have hs7 : sa7 = sa6 - mallocSlotsCost pkb.ciphertext.length := by simp [sa7, optPendingKyberCloneSlotsCost, vecU8CloneSlotsCost, hkb, hkb0]
              have hkb_p : (ptsTo oKb .full pkb.ciphertext ∗ m.Block oKb pkb.ciphertext.length) ⊢ ClonedOptPkbParts m.Block (BitVec.ofNat 64 pkb.ciphertext.length) oKb pkb.preKeyId sd.pendingKyberPreKey := by
                rw [hkb]; dsimp only [ClonedOptPkbParts]; rw [pure_eq_emp ⟨rfl, rfl⟩, emp_sepConj]; exact clonedVecParts_nonempty hkb0 (by pm_omega) hokbNe hokbBnd
              by_cases ha0 : sd.aliceBaseKey.length = 0
              · ir_branch hbr2; swap; · exfalso; simp [ha0] at hbr2
                have hk := hblk_alice oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs (BitVec.ofNat 64 pkb.ciphertext.length) oKb wOpt0 wOpt1 r0 wPpkSpk pkb.preKeyId q70 q80 q90 qa0 qb0 qc0 _ hreg_tr
                simp only [ha0, ↓reduceIte] at hk ⊢; refine hk.conseq ?_; dsimp only [AbPkb, SrcLate]; simp only [hkb, ha0, hp7, hs7]; sep_rw [hpackKb, hkb_p]; simp only [hkb]; sep_perm
              · ir_branch hbr2; · exfalso; exact ha0 ((ofNat64_eq_zero_iff (by pm_omega)).mp hbr2)
                have hk := hblk_alice oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs (BitVec.ofNat 64 pkb.ciphertext.length) oKb wOpt0 wOpt1 r0 wPpkSpk pkb.preKeyId q70 q80 q90 qa0 qb0 qc0 _ hreg_tr
                simp only [ha0, ↓reduceIte] at hk; refine hk.conseq ?_; dsimp only [AbPkb, SrcLate]; simp only [hkb, hp7, hs7]; sep_rw [hpackKb, hkb_p]; simp only [hkb]; sep_perm
            · exact ⟨pkb.ciphertext, rfl⟩
            · rw [ofNat64_toNat (by pm_omega)] at hokbBnd; exact memcpy_u8_pure hpkbMax' hokbBnd (by pm_omega)
          · exact Or.inl ⟨pa6, sa6, rfl⟩
          · exact alloc_u8_pure_ir mallocPhysCost mallocSlotsCost (by pm_omega) hpkbMax' (by rw [show optPendingKyberClonePhysCost sd.pendingKyberPreKey = mallocPhysCost pkb.ciphertext.length by simp [optPendingKyberClonePhysCost, vecU8ClonePhysCost, hkb, hkb0]] at hpa5_le'; dsimp only [pa6]; pm_omega) (by rw [show optPendingKyberCloneSlotsCost sd.pendingKyberPreKey = mallocSlotsCost pkb.ciphertext.length by simp [optPendingKyberCloneSlotsCost, vecU8CloneSlotsCost, hkb, hkb0]] at hsa5_le'; dsimp only [sa6]; pm_omega)
        · exact rfl
  -- Helper: check pendingKyberPreKey niche (shared by B22 and B26)
  have hcheck_kb_niche : ∀ oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs wOpt0 wOpt1 x0b (wPpkSpk : BitVec 32) (q70 q80 q90 qa0 qb0 qc0 : BitVec 128) (isB26 : Bool),
      VDec.IR.IRReaches protoSessionStructCloneIR callees ab post (if isB26 then 26 else 22)
        (if isB26
         then [.i64 srcPtr, .i64 wOpt0, .i64 wPpkCap, .i64 (BitVec.ofNat 64 sd.receiverChains.length), .i64 wOpt1, .i64 (BitVec.ofNat 64 sd.localIdentityPublic.length), .i64 sretPtr, .i64 oChs, .i64 x0b]
         else [.i64 srcPtr, .i64 wOpt0, .i64 (BitVec.ofNat 64 sd.receiverChains.length), .i64 wOpt1, .i64 (BitVec.ofNat 64 sd.localIdentityPublic.length), .i64 sretPtr, .i64 oChs, .i64 x0b])
        (ptsToUninit sretPtr 344 ∗ AbUnused ∗ AbEarly oLoc oRem oRoot ∗ AbSc wSc0 q70 q80 q90 qa0 qb0 qc0 ∗
         (if isB26 then ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToU64 (ab 0 + 16#64) .full wPpkBuf ∗ ptsToU32 (ab 0 + 28#64) .full wPpkSpk else AbPpk wPpkTs wPpkBuf wPpkSpk) ∗
         ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 24#64) 4 ∗ ptsToUninit (ab 0 + 32#64) 8 ∗
         ClonedEarly oLoc oRem oRoot oChs wSc0 q70 q80 q90 qa0 qb0 qc0 ∗
         (if isB26 then (∃ₛ padOpt padEnd : List (BitVec 8), ⌜(match sd.pendingPreKey with | none => False | some ppk => wPpkCap = BitVec.ofNat 64 ppk.baseKey.length ∧ wPpkSpk = ppk.signedPreKeyId ∧ (srcPtr + 248#64).toNat + 48 ≤ 2 ^ 64 ∧ padEnd.length = 4 ∧ (match ppk.preKeyId with | none => padOpt.length = 4 | some _ => padOpt.length = 0) ∧ leBytes32 (wOpt0.truncate 32) ++ leBytes32 (wOpt1.truncate 32) = preKeyIdBytes ppk.preKeyId padOpt)⌝ ∗
           match sd.pendingPreKey with | none => emp | some ppk => ClonedVecParts m.Block wPpkBuf ppk.baseKey ∗ RustVecU8Own srcBlock (srcPtr + 248#64) dq ppk.baseKey ∗ ptsTo ((srcPtr + 248#64) + 24#64) dq (preKeyIdBytes ppk.preKeyId padOpt) ∗ ptsToU64 ((srcPtr + 248#64) + 32#64) dq ppk.timestamp ∗ ptsToU32 ((srcPtr + 248#64) + 40#64) dq ppk.signedPreKeyId ∗ ptsTo ((srcPtr + 248#64) + 44#64) dq padEnd)
          else ClonedOptPpkParts m.Block vecNoneNicheWord wPpkBuf wPpkTs (wOpt0.truncate 32) (wOpt1.truncate 32) wPpkSpk sd.pendingPreKey ∗ OptPendingPreKeyOwn srcBlock (srcPtr + 248#64) dq sd.pendingPreKey) ∗
         SrcEarly ∗ SrcMid ∗
         ptsToU64 (srcPtr + 96#64) dq (BitVec.ofNat 64 cA) ∗ ptsToU64 (srcPtr + 104#64) dq bA ∗ ptsToU64 (srcPtr + 112#64) dq (BitVec.ofNat 64 sd.aliceBaseKey.length) ∗ (if cA = 0 then emp else ptsTo bA dq sd.aliceBaseKey ∗ if dq = .full then ptsToUninit (bA + BitVec.ofNat 64 sd.aliceBaseKey.length) (cA - sd.aliceBaseKey.length) ∗ srcBlock bA cA else emp) ∗
         ptsToU64 (srcPtr + 120#64) dq (BitVec.ofNat 64 cP) ∗ ptsToU64 (srcPtr + 128#64) dq bP ∗ ptsToU64 (srcPtr + 136#64) dq (BitVec.ofNat 64 sd.pqRatchetState.length) ∗ (if cP = 0 then emp else ptsTo bP dq sd.pqRatchetState ∗ if dq = .full then ptsToUninit (bP + BitVec.ofNat 64 sd.pqRatchetState.length) (cP - sd.pqRatchetState.length) ∗ srcBlock bP cP else emp) ∗
         OptPendingKyberOwn srcBlock (srcPtr + 296#64) dq sd.pendingKyberPreKey ∗ ptsTo (srcPtr + 336#64) dq (leBytes32 sd.remoteRegistrationId ++ leBytes32 sd.localRegistrationId) ∗ m.Heap pa6 sa6) (tailPost := tPost) := by
    intro oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs wOpt0 wOpt1 x0b wPpkSpk q70 q80 q90 qa0 qb0 qc0 isB26
    cases isB26
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hkb : sd.pendingKyberPreKey with
      | none =>
        dsimp only [OptPendingKyberOwn]; ir_exists kbTail; ir_pure_left ⟨hsKb32, hkbTail⟩; ir_enter; ir_steps; ir_branch hbr; · exfalso; revert hbr; decide
        have hpk : (ptsToU64 (srcPtr + 296#64) dq vecNoneNicheWord ∗ ptsTo (srcPtr + 296#64 + 8#64) dq kbTail) ⊢ OptPendingKyberOwn srcBlock (srcPtr + 296#64) dq none := by
          dsimp only [OptPendingKyberOwn]; refine Entails.trans ?_ (sepExists_intro _ kbTail); rw [pure_eq_emp ⟨hsKb32, hkbTail⟩, emp_sepConj]; sep_perm
        have hk := hblk_pkb oLoc oRem oRoot oChs wSc0 vecNoneNicheWord wPpkBuf wPpkTs wOpt0 wOpt1 x0b wPpkSpk q70 q80 q90 qa0 qb0 qc0
        simp only [hkb] at hk; refine hk.conseq ?_; dsimp only [SrcLate]; rw [hkb]; sep_rw [hpk]; sep_perm
      | some pkb =>
        dsimp only [OptPendingKyberOwn, RustVecU8Own]; ir_exists kbPad; ir_pure_left ⟨hsKb32, hkbPad⟩; ir_exists cKb; ir_exists bKb; ir_pure_left ⟨hsKb24, hleKb, hcKb63, hneKb, hbndKb⟩
        ir_enter; ir_steps; ir_branch hbr; swap; · exfalso; rw [addPState_eq_zero_of_lt63 hcKb63] at hbr; exact Bool.noConfusion hbr
        have hpk : (ptsToU64 (srcPtr + 296#64) dq (BitVec.ofNat 64 cKb) ∗ ptsToU64 ((srcPtr + 296#64) + 8#64) dq bKb ∗ ptsToU64 ((srcPtr + 296#64) + 16#64) dq (BitVec.ofNat 64 pkb.ciphertext.length) ∗ (if cKb = 0 then emp else ptsTo bKb dq pkb.ciphertext ∗ if dq = .full then ptsToUninit (bKb + BitVec.ofNat 64 pkb.ciphertext.length) (cKb - pkb.ciphertext.length) ∗ srcBlock bKb cKb else emp) ∗ ptsToU32 ((srcPtr + 296#64) + 24#64) dq pkb.preKeyId ∗ ptsTo ((srcPtr + 296#64) + 28#64) dq kbPad) ⊢ OptPendingKyberOwn srcBlock (srcPtr + 296#64) dq (some pkb) := by
          dsimp only [OptPendingKyberOwn]; refine Entails.trans ?_ (sepExists_intro _ kbPad); rw [pure_eq_emp ⟨hsKb32, hkbPad⟩, emp_sepConj]
          sep_rw [pack_rustVecU8Src (block := srcBlock) (ptr := srcPtr + 296#64) (bufPtr := bKb) (dq := dq) (cap := cKb) (bs := pkb.ciphertext) ⟨hsKb24, hleKb, hcKb63, hneKb, hbndKb⟩]; sep_perm
        have hk := hblk_pkb oLoc oRem oRoot oChs wSc0 vecNoneNicheWord wPpkBuf wPpkTs wOpt0 wOpt1 x0b wPpkSpk q70 q80 q90 qa0 qb0 qc0
        simp only [hkb] at hk; refine hk.conseq ?_; dsimp only [SrcLate]; rw [hkb]; sep_rw [hpk]; sep_perm
    · simp only [↓reduceIte, AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
      ir_exists padOpt; ir_exists padEnd; ir_pure_left hppk_inv
      cases hppk : sd.pendingPreKey with
      | none => rw [hppk] at hppk_inv; exact hppk_inv.elim
      | some ppk =>
        rw [hppk] at hppk_inv; obtain ⟨hwC, hwS, hsPk48, hpadEnd, hpadOpt, hbytes⟩ := hppk_inv
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        have hpackPpkSrc : (RustVecU8Own srcBlock (srcPtr + 248#64) dq ppk.baseKey ∗ ptsTo (srcPtr + 272#64) dq (preKeyIdBytes ppk.preKeyId padOpt) ∗ ptsToU64 (srcPtr + 280#64) dq ppk.timestamp ∗ ptsToU32 (srcPtr + 288#64) dq ppk.signedPreKeyId ∗ ptsTo (srcPtr + 292#64) dq padEnd) ⊢ OptPendingPreKeyOwn srcBlock (srcPtr + 248#64) dq (some ppk) := by
          have h := optPpk_of_bytes srcBlock (srcPtr + 248#64) dq ppk padOpt padEnd hsPk48 hpadEnd hpadOpt
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
        have hppk_cl : ClonedVecParts m.Block wPpkBuf ppk.baseKey ⊢ ClonedOptPpkParts m.Block wPpkCap wPpkBuf ppk.timestamp (wOpt0.truncate 32) (wOpt1.truncate 32) wPpkSpk sd.pendingPreKey := by
          rw [hppk]; dsimp only [ClonedOptPpkParts]; rw [pure_eq_emp ⟨hwC, rfl, hwS⟩, emp_sepConj]
          refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl (sepExists_intro _ padOpt)); rw [pure_eq_emp ⟨hpadOpt, hbytes⟩, sepConj_emp]; exact Entails.rfl
        cases hkb : sd.pendingKyberPreKey with
        | none =>
          dsimp only [OptPendingKyberOwn]; ir_exists kbTail; ir_pure_left ⟨hsKb32, hkbTail⟩; ir_enter; ir_steps; ir_branch hbr; swap; · exfalso; revert hbr; decide
          have hpk : (ptsToU64 (srcPtr + 296#64) dq vecNoneNicheWord ∗ ptsTo (srcPtr + 296#64 + 8#64) dq kbTail) ⊢ OptPendingKyberOwn srcBlock (srcPtr + 296#64) dq none := by
            dsimp only [OptPendingKyberOwn]; refine Entails.trans ?_ (sepExists_intro _ kbTail); rw [pure_eq_emp ⟨hsKb32, hkbTail⟩, emp_sepConj]; sep_perm
          have hk := hblk_pkb oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf ppk.timestamp wOpt0 wOpt1 x0b wPpkSpk q70 q80 q90 qa0 qb0 qc0
          simp only [hkb] at hk; refine hk.conseq ?_; dsimp only [AbPpk, SrcLate]; rw [hppk, hkb]; sep_rw [hpackPpkSrc, hpk, hppk_cl]; simp only [hppk]; sep_perm
        | some pkb =>
          dsimp only [OptPendingKyberOwn]; ir_exists kbPad; ir_pure_left ⟨hsKb32, hkbPad⟩
          have hunf_kb : RustVecU8Own srcBlock (srcPtr + 296#64) dq pkb.ciphertext = (∃ₛ cap bufPtr, ⌜(srcPtr + 296#64).toNat + 24 ≤ 2 ^ 64 ∧ pkb.ciphertext.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗ ptsToU64 (srcPtr + 296#64) dq (BitVec.ofNat 64 cap) ∗ ptsToU64 ((srcPtr + 296#64) + 8#64) dq bufPtr ∗ ptsToU64 ((srcPtr + 296#64) + 16#64) dq (BitVec.ofNat 64 pkb.ciphertext.length) ∗ if cap = 0 then emp else ptsTo bufPtr dq pkb.ciphertext ∗ if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 pkb.ciphertext.length) (cap - pkb.ciphertext.length) ∗ srcBlock bufPtr cap else emp) := rfl
          ir_sep_apply (Entails.of_eq hunf_kb); ir_exists cKb; ir_exists bKb; ir_pure_left ⟨hsKb24, hleKb, hcKb63, hneKb, hbndKb⟩
          ir_enter; ir_steps; ir_branch hbr; · exfalso; rw [addPState_eq_zero_of_lt63 hcKb63] at hbr; exact Bool.noConfusion hbr
          have hpk : (ptsToU64 (srcPtr + 296#64) dq (BitVec.ofNat 64 cKb) ∗ ptsToU64 ((srcPtr + 296#64) + 8#64) dq bKb ∗ ptsToU64 ((srcPtr + 296#64) + 16#64) dq (BitVec.ofNat 64 pkb.ciphertext.length) ∗ (if cKb = 0 then emp else ptsTo bKb dq pkb.ciphertext ∗ if dq = .full then ptsToUninit (bKb + BitVec.ofNat 64 pkb.ciphertext.length) (cKb - pkb.ciphertext.length) ∗ srcBlock bKb cKb else emp) ∗ ptsToU32 ((srcPtr + 296#64) + 24#64) dq pkb.preKeyId ∗ ptsTo ((srcPtr + 296#64) + 28#64) dq kbPad) ⊢ OptPendingKyberOwn srcBlock (srcPtr + 296#64) dq (some pkb) := by
            dsimp only [OptPendingKyberOwn]; refine Entails.trans ?_ (sepExists_intro _ kbPad); rw [pure_eq_emp ⟨hsKb32, hkbPad⟩, emp_sepConj]
            sep_rw [pack_rustVecU8Src (block := srcBlock) (ptr := srcPtr + 296#64) (bufPtr := bKb) (dq := dq) (cap := cKb) (bs := pkb.ciphertext) ⟨hsKb24, hleKb, hcKb63, hneKb, hbndKb⟩]; sep_perm
          have hk := hblk_pkb oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf ppk.timestamp wOpt0 wOpt1 x0b wPpkSpk q70 q80 q90 qa0 qb0 qc0
          simp only [hkb] at hk; refine hk.conseq ?_; dsimp only [AbPpk, SrcLate]; rw [hppk, hkb]; sep_rw [hpackPpkSrc, hpk, hppk_cl]; simp only [hppk]; sep_perm
  -- Stage 3 (B16/B21): check pendingPreKey niche & clone pendingPreKey
  have hblk_ppk : ∀ oLoc oRem oRoot oChs wSc0 wOpt0 wOpt1 x0p (q70 q80 q90 qa0 qb0 qc0 : BitVec 128) (isB21 : Bool),
      (isB21 = true → oChs = 8#64) →
      VDec.IR.IRReaches protoSessionStructCloneIR callees ab post (if isB21 then 21 else 16)
        (if isB21
         then [.i64 srcPtr, .i64 wOpt0, .i64 (BitVec.ofNat 64 sd.receiverChains.length), .i64 wOpt1, .i64 (BitVec.ofNat 64 sd.localIdentityPublic.length), .i64 sretPtr, .i64 x0p]
         else [.i64 srcPtr, .i64 wOpt0, .i64 (BitVec.ofNat 64 sd.receiverChains.length), .i64 wOpt1, .i64 (BitVec.ofNat 64 sd.localIdentityPublic.length), .i64 sretPtr, .i64 oChs, .i64 x0p])
        (ptsToUninit sretPtr 344 ∗ AbUnused ∗ AbEarly oLoc oRem oRoot ∗ AbSc wSc0 q70 q80 q90 qa0 qb0 qc0 ∗
         ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 4 ∗ ptsToUninit (ab 0 + 28#64) 4 ∗ ptsToUninit (ab 0 + 32#64) 8 ∗
         ClonedEarly oLoc oRem oRoot oChs wSc0 q70 q80 q90 qa0 qb0 qc0 ∗ SrcEarly ∗ SrcMid ∗ SrcLate ∗ m.Heap pa5 sa5) (tailPost := tPost) := by
    intro oLoc oRem oRoot oChs wSc0 wOpt0 wOpt1 x0p q70 q80 q90 qa0 qb0 qc0 isB21 hoChs8
    -- Helper for B17 (pendingPreKey = some ppk)
    have hblk17 : ∀ ppk, sd.pendingPreKey = some ppk →
        VDec.IR.IRReaches protoSessionStructCloneIR callees ab post 17
          [.i64 srcPtr, .i64 (BitVec.ofNat 64 sd.receiverChains.length), .i64 (BitVec.ofNat 64 sd.localIdentityPublic.length), .i64 sretPtr, .i64 oChs, .i64 x0p]
          (ptsToUninit sretPtr 344 ∗ AbUnused ∗ AbEarly oLoc oRem oRoot ∗ AbSc wSc0 q70 q80 q90 qa0 qb0 qc0 ∗
           ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 4 ∗ ptsToUninit (ab 0 + 28#64) 4 ∗ ptsToUninit (ab 0 + 32#64) 8 ∗
           ClonedEarly oLoc oRem oRoot oChs wSc0 q70 q80 q90 qa0 qb0 qc0 ∗ SrcEarly ∗ SrcMid ∗ SrcLate ∗ m.Heap pa5 sa5) (tailPost := tPost) := by
      intro ppk hppk
      have hppkMax' : ppk.baseKey.length ≤ MAX_MALLOC_REQ := by simpa [hppk] using hppkMax
      dsimp only [SrcLate]; rw [hppk]; ir_sep_apply (optPpk_to_bytes srcBlock (srcPtr + 248#64) dq ppk)
      ir_exists padOpt; ir_exists padEnd; ir_pure_left ⟨hsPk48, hpadEnd, hpadOpt⟩
      dsimp only [RustVecU8Own]; ir_exists cPk; ir_exists bPk; ir_pure_left ⟨hsPk24, hlePk, hcPk63, hnePk, hbndPk⟩
      have hpreKey8 : (preKeyIdBytes ppk.preKeyId padOpt).length = 8 := by cases hpkid : ppk.preKeyId <;> simp [hpkid] at hpadOpt <;> simp [preKeyIdBytes, hpadOpt]
      have hsplit_id : ptsTo ((srcPtr + 248#64) + 24#64) dq (preKeyIdBytes ppk.preKeyId padOpt) =
          (ptsTo ((srcPtr + 248#64) + 24#64) dq ((preKeyIdBytes ppk.preKeyId padOpt).take 4) ∗ ptsTo ((srcPtr + 248#64) + 28#64) dq ((preKeyIdBytes ppk.preKeyId padOpt).drop 4)) := by
        have h := ptsTo_append (addr := (srcPtr + 248#64) + 24#64) (dq := dq) (bs1 := (preKeyIdBytes ppk.preKeyId padOpt).take 4) (bs2 := (preKeyIdBytes ppk.preKeyId padOpt).drop 4) (by simp [hpreKey8])
        rw [List.take_append_drop] at h; simpa [show ((preKeyIdBytes ppk.preKeyId padOpt).take 4).length = 4 by simp [hpreKey8], BitVec.add_assoc] using h
      ir_sep_apply (Entails.of_eq hsplit_id); simp only [BitVec.add_assoc]
      let w0 := word32OfBytesLE ((preKeyIdBytes ppk.preKeyId padOpt).take 4) 0
      let w1 := word32OfBytesLE ((preKeyIdBytes ppk.preKeyId padOpt).drop 4) 0
      have hbytes : leBytes32 w0 ++ leBytes32 w1 = preKeyIdBytes ppk.preKeyId padOpt := by
        have h1 : leBytes32 w0 = (preKeyIdBytes ppk.preKeyId padOpt).take 4 := by
          dsimp only [w0]; rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [hpreKey8]), List.drop_zero, List.take_take, Nat.min_self]
        have h2 : leBytes32 w1 = (preKeyIdBytes ppk.preKeyId padOpt).drop 4 := by
          dsimp only [w1]; rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [hpreKey8]), List.drop_zero, List.take_of_length_le (by simp [hpreKey8])]
        rw [h1, h2, List.take_append_drop]
      have hpackVpk : (ptsToU64 (srcPtr + 248#64) dq (BitVec.ofNat 64 cPk) ∗ ptsToU64 (srcPtr + 256#64) dq bPk ∗ ptsToU64 (srcPtr + 264#64) dq (BitVec.ofNat 64 ppk.baseKey.length) ∗ (if cPk = 0 then emp else ptsTo bPk dq ppk.baseKey ∗ if dq = .full then ptsToUninit (bPk + BitVec.ofNat 64 ppk.baseKey.length) (cPk - ppk.baseKey.length) ∗ srcBlock bPk cPk else emp)) ⊢ RustVecU8Own srcBlock (srcPtr + 248#64) dq ppk.baseKey := by
        have pk := pack_rustVecU8Src (block := srcBlock) (ptr := srcPtr + 248#64) (bufPtr := bPk) (dq := dq) (cap := cPk) (bs := ppk.baseKey) ⟨hsPk24, hlePk, hcPk63, hnePk, hbndPk⟩
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at pk; exact pk
      have hjoin_id : (ptsTo (srcPtr + (248#64 + 24#64)) dq ((preKeyIdBytes ppk.preKeyId padOpt).take 4) ∗ ptsTo (srcPtr + (248#64 + 28#64)) dq ((preKeyIdBytes ppk.preKeyId padOpt).drop 4)) = ptsTo ((srcPtr + 248#64) + 24#64) dq (preKeyIdBytes ppk.preKeyId padOpt) := by
        rw [hsplit_id]; simp only [BitVec.add_assoc]
      ir_enter; ir_steps
      by_cases hpk0 : ppk.baseKey.length = 0
      · ir_branch hbr; swap; · exfalso; simp [hpk0] at hbr
        have hpknil : ppk.baseKey = [] := List.eq_nil_of_length_eq_zero hpk0
        have hp6 : pa6 = pa5 := by simp [pa6, optPendingPreKeyClonePhysCost, vecU8ClonePhysCost, hppk, hpk0]
        have hs6 : sa6 = sa5 := by simp [sa6, optPendingPreKeyCloneSlotsCost, vecU8CloneSlotsCost, hppk, hpk0]
        have hce : emp ⊢ ClonedVecParts m.Block 1#64 ppk.baseKey := hpknil ▸ clonedVecParts_empty m.Block
        ir_enter; ir_steps; rw [show (BitVec.zeroExtend 64 1#32 : BitVec 64) = 1#64 from rfl]
        have hk := hcheck_kb_niche oLoc oRem oRoot oChs wSc0 (BitVec.ofNat 64 ppk.baseKey.length) 1#64 0#64 (BitVec.zeroExtend 64 w0) (BitVec.zeroExtend 64 w1) x0p ppk.signedPreKeyId q70 q80 q90 qa0 qb0 qc0 true
        simp only [↓reduceIte, hppk, ze64_trunc32, hpk0] at hk ⊢
        refine hk.conseq ?_; rw [hp6, hs6]
        have hpack_mid : (ClonedVecParts m.Block 1#64 ppk.baseKey ∗ RustVecU8Own srcBlock (srcPtr + 248#64) dq ppk.baseKey ∗ ptsTo ((srcPtr + 248#64) + 24#64) dq (preKeyIdBytes ppk.preKeyId padOpt) ∗ ptsToU64 ((srcPtr + 248#64) + 32#64) dq ppk.timestamp ∗ ptsToU32 ((srcPtr + 248#64) + 40#64) dq ppk.signedPreKeyId ∗ ptsTo ((srcPtr + 248#64) + 44#64) dq padEnd) ⊢
            (∃ₛ po pe : List (BitVec 8), ⌜0#64 = 0#64 ∧ ppk.signedPreKeyId = ppk.signedPreKeyId ∧ (srcPtr + 248#64).toNat + 48 ≤ 2 ^ 64 ∧ pe.length = 4 ∧ (match ppk.preKeyId with | none => po.length = 4 | some _ => po.length = 0) ∧ leBytes32 w0 ++ leBytes32 w1 = preKeyIdBytes ppk.preKeyId po⌝ ∗ ClonedVecParts m.Block 1#64 ppk.baseKey ∗ RustVecU8Own srcBlock (srcPtr + 248#64) dq ppk.baseKey ∗ ptsTo ((srcPtr + 248#64) + 24#64) dq (preKeyIdBytes ppk.preKeyId po) ∗ ptsToU64 ((srcPtr + 248#64) + 32#64) dq ppk.timestamp ∗ ptsToU32 ((srcPtr + 248#64) + 40#64) dq ppk.signedPreKeyId ∗ ptsTo ((srcPtr + 248#64) + 44#64) dq pe) := by
          refine Entails.trans ?_ (sepExists_intro _ padOpt); refine Entails.trans ?_ (sepExists_intro _ padEnd); rw [pure_eq_emp ⟨rfl, rfl, hsPk48, hpadEnd, hpadOpt, hbytes⟩, emp_sepConj]; exact Entails.rfl
        rw [← emp_sepConj (m.Heap pa5 sa5)]; simp only [BitVec.add_assoc, hpk0] at hpackVpk hpack_mid ⊢
        sep_rw [Entails.of_eq hjoin_id, hpackVpk, hce, hpack_mid]; sep_perm
      · ir_branch hbr; · exfalso; exact hpk0 ((ofNat64_eq_zero_iff (by pm_omega)).mp hbr)
        have hcPk_ne : cPk ≠ 0 := by pm_omega
        simp only [hcPk_ne, ↓reduceIte] at hpackVpk ⊢
        ir_enter; ir_steps; ir_call (abiCallSpec 0 0 rustNoAllocShimSpec)
        · ir_steps; ir_call (abiCallSpec 2 1 (unifiedRdlAllocSpec m.Heap m.Block MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost pa5 sa5 m.mallocStackNeed))
          · let oPk := r0; ir_pure_left ⟨hopkNe, _, _, hopkBnd⟩; ir_steps; ir_branch hoom; · exfalso; simp only [beq_iff_eq] at hoom; exact hopkNe hoom
            ir_enter; ir_steps; ir_call (abiCallSpec 3 1 (memcpyUninitSpec dq ppk.baseKey))
            · ir_pure_left _; rw [ofNat64_toNat (by pm_omega)] at hopkBnd ⊢; ir_steps
              have hp6 : pa6 = pa5 - mallocPhysCost ppk.baseKey.length := by simp [pa6, optPendingPreKeyClonePhysCost, vecU8ClonePhysCost, hppk, hpk0]
              have hs6 : sa6 = sa5 - mallocSlotsCost ppk.baseKey.length := by simp [sa6, optPendingPreKeyCloneSlotsCost, vecU8CloneSlotsCost, hppk, hpk0]
              have hcp := clonedVecParts_nonempty (block := m.Block) (outBuf := oPk) hpk0 (by pm_omega) hopkNe hopkBnd
              have hk := hcheck_kb_niche oLoc oRem oRoot oChs wSc0 (BitVec.ofNat 64 ppk.baseKey.length) oPk 0#64 (BitVec.zeroExtend 64 w0) (BitVec.zeroExtend 64 w1) r0 ppk.signedPreKeyId q70 q80 q90 qa0 qb0 qc0 true
              simp only [↓reduceIte, hppk, ze64_trunc32] at hk
              refine hk.conseq ?_; rw [hp6, hs6]
              have hpack_mid : (ClonedVecParts m.Block oPk ppk.baseKey ∗ RustVecU8Own srcBlock (srcPtr + 248#64) dq ppk.baseKey ∗ ptsTo ((srcPtr + 248#64) + 24#64) dq (preKeyIdBytes ppk.preKeyId padOpt) ∗ ptsToU64 ((srcPtr + 248#64) + 32#64) dq ppk.timestamp ∗ ptsToU32 ((srcPtr + 248#64) + 40#64) dq ppk.signedPreKeyId ∗ ptsTo ((srcPtr + 248#64) + 44#64) dq padEnd) ⊢
                  (∃ₛ po pe : List (BitVec 8), ⌜BitVec.ofNat 64 ppk.baseKey.length = BitVec.ofNat 64 ppk.baseKey.length ∧ ppk.signedPreKeyId = ppk.signedPreKeyId ∧ (srcPtr + 248#64).toNat + 48 ≤ 2 ^ 64 ∧ pe.length = 4 ∧ (match ppk.preKeyId with | none => po.length = 4 | some _ => po.length = 0) ∧ leBytes32 w0 ++ leBytes32 w1 = preKeyIdBytes ppk.preKeyId po⌝ ∗ ClonedVecParts m.Block oPk ppk.baseKey ∗ RustVecU8Own srcBlock (srcPtr + 248#64) dq ppk.baseKey ∗ ptsTo ((srcPtr + 248#64) + 24#64) dq (preKeyIdBytes ppk.preKeyId po) ∗ ptsToU64 ((srcPtr + 248#64) + 32#64) dq ppk.timestamp ∗ ptsToU32 ((srcPtr + 248#64) + 40#64) dq ppk.signedPreKeyId ∗ ptsTo ((srcPtr + 248#64) + 44#64) dq pe) := by
                refine Entails.trans ?_ (sepExists_intro _ padOpt); refine Entails.trans ?_ (sepExists_intro _ padEnd); rw [pure_eq_emp ⟨rfl, rfl, hsPk48, hpadEnd, hpadOpt, hbytes⟩, emp_sepConj]; exact Entails.rfl
              simp only [BitVec.add_assoc] at hpackVpk hpack_mid ⊢; sep_rw [Entails.of_eq hjoin_id, hpackVpk, hcp, hpack_mid]; sep_perm
            · exact ⟨ppk.baseKey, rfl⟩
            · rw [ofNat64_toNat (by pm_omega)] at hopkBnd; exact memcpy_u8_pure hppkMax' hopkBnd (by pm_omega)
          · exact Or.inl ⟨pa5, sa5, rfl⟩
          · exact alloc_u8_pure_ir mallocPhysCost mallocSlotsCost (by pm_omega) hppkMax' (by rw [show optPendingPreKeyClonePhysCost sd.pendingPreKey = mallocPhysCost ppk.baseKey.length by simp [optPendingPreKeyClonePhysCost, vecU8ClonePhysCost, hppk, hpk0]] at hpa5_le'; pm_omega) (by rw [show optPendingPreKeyCloneSlotsCost sd.pendingPreKey = mallocSlotsCost ppk.baseKey.length by simp [optPendingPreKeyCloneSlotsCost, vecU8CloneSlotsCost, hppk, hpk0]] at hsa5_le'; pm_omega)
        · exact rfl
    -- Dispatch B21 vs B16 on pendingPreKey niche
    cases hppk : sd.pendingPreKey with
    | none =>
      have hp6 : pa6 = pa5 := by simp [pa6, optPendingPreKeyClonePhysCost, hppk]
      have hs6 : sa6 = sa5 := by simp [sa6, optPendingPreKeyCloneSlotsCost, hppk]
      ir_materialize_uninit (ab 0 + 8#64) bPpkTs hbPpkTs; let iPpkTs := word64OfBytesLE bPpkTs 0; rw [ptsTo_eq_u64 _ _ hbPpkTs]
      ir_materialize_uninit (ab 0 + 16#64) bPpkBuf hbPpkBuf; let iPpkBuf := word64OfBytesLE bPpkBuf 0; rw [ptsTo_eq_u64 _ _ hbPpkBuf]
      ir_materialize_uninit (ab 0 + 28#64) bPpkSpk hbPpkSpk; let iPpkSpk := word32OfBytesLE bPpkSpk 0; rw [ptsTo_eq_u32 _ _ hbPpkSpk]
      have hppk_n : emp ⊢ ClonedOptPpkParts m.Block vecNoneNicheWord iPpkBuf iPpkTs (wOpt0.truncate 32) (wOpt1.truncate 32) iPpkSpk sd.pendingPreKey := by
        rw [hppk]; dsimp only [ClonedOptPpkParts]; rw [pure_eq_emp rfl]; exact Entails.rfl
      dsimp only [SrcLate]; rw [hppk]; dsimp only [OptPendingPreKeyOwn]
      ir_exists pkTail; ir_pure_left ⟨hsPk48, hpkTail⟩
      have hpackN : (ptsToU64 (srcPtr + 248#64) dq vecNoneNicheWord ∗ ptsTo ((srcPtr + 248#64) + 8#64) dq pkTail) ⊢ OptPendingPreKeyOwn srcBlock (srcPtr + 248#64) dq none := by
        dsimp only [OptPendingPreKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ pkTail); rw [pure_eq_emp ⟨hsPk48, hpkTail⟩, emp_sepConj]; sep_perm
      cases isB21
      · simp only [Bool.false_eq_true, ↓reduceIte]; ir_enter; ir_steps; ir_branch hbr; swap; · exfalso; revert hbr; decide
        have hk := hcheck_kb_niche oLoc oRem oRoot oChs wSc0 vecNoneNicheWord iPpkBuf iPpkTs wOpt0 wOpt1 x0p iPpkSpk q70 q80 q90 qa0 qb0 qc0 false
        simp only [Bool.false_eq_true, ↓reduceIte] at hk; refine hk.conseq ?_; dsimp only [AbPpk]; rw [hppk, hp6, hs6, ← emp_sepConj (m.Heap pa5 sa5)]; sep_rw [hpackN, hppk_n]; simp only [hppk]; sep_perm
      · simp only [↓reduceIte]; have h8 := hoChs8 rfl; subst h8; ir_enter; ir_steps; ir_branch hbr; · exfalso; revert hbr; decide
        rw [show (BitVec.zeroExtend 64 8#32 : BitVec 64) = 8#64 from rfl]
        have hk := hcheck_kb_niche oLoc oRem oRoot 8#64 wSc0 vecNoneNicheWord iPpkBuf iPpkTs wOpt0 wOpt1 x0p iPpkSpk q70 q80 q90 qa0 qb0 qc0 false
        simp only [Bool.false_eq_true, ↓reduceIte] at hk; refine hk.conseq ?_; dsimp only [AbPpk]; rw [hppk, hp6, hs6, ← emp_sepConj (m.Heap pa5 sa5)]; sep_rw [hpackN, hppk_n]; simp only [hppk]; sep_perm
    | some ppk =>
      dsimp only [SrcLate]; rw [hppk]; ir_sep_apply (optPpk_to_bytes srcBlock (srcPtr + 248#64) dq ppk)
      ir_exists padOpt; ir_exists padEnd; ir_pure_left ⟨hsPk48, hpadEnd, hpadOpt⟩
      dsimp only [RustVecU8Own]; ir_exists cPk; ir_exists bPk; ir_pure_left ⟨hsPk24, hlePk, hcPk63, hnePk, hbndPk⟩
      have hpackPpk : (ptsToU64 (srcPtr + 248#64) dq (BitVec.ofNat 64 cPk) ∗ ptsToU64 ((srcPtr + 248#64) + 8#64) dq bPk ∗ ptsToU64 ((srcPtr + 248#64) + 16#64) dq (BitVec.ofNat 64 ppk.baseKey.length) ∗ (if cPk = 0 then emp else ptsTo bPk dq ppk.baseKey ∗ if dq = .full then ptsToUninit (bPk + BitVec.ofNat 64 ppk.baseKey.length) (cPk - ppk.baseKey.length) ∗ srcBlock bPk cPk else emp) ∗ ptsTo ((srcPtr + 248#64) + 24#64) dq (preKeyIdBytes ppk.preKeyId padOpt) ∗ ptsToU64 ((srcPtr + 248#64) + 32#64) dq ppk.timestamp ∗ ptsToU32 ((srcPtr + 248#64) + 40#64) dq ppk.signedPreKeyId ∗ ptsTo ((srcPtr + 248#64) + 44#64) dq padEnd) ⊢ OptPendingPreKeyOwn srcBlock (srcPtr + 248#64) dq (some ppk) := by
        have pk := pack_rustVecU8Src (block := srcBlock) (ptr := srcPtr + 248#64) (bufPtr := bPk) (dq := dq) (cap := cPk) (bs := ppk.baseKey) ⟨hsPk24, hlePk, hcPk63, hnePk, hbndPk⟩
        refine Entails.trans ?_ (optPpk_of_bytes srcBlock (srcPtr + 248#64) dq ppk padOpt padEnd hsPk48 hpadEnd hpadOpt); sep_rw [pk]; sep_perm
      cases isB21
      · simp only [Bool.false_eq_true, ↓reduceIte]; ir_enter; ir_steps; ir_branch hbr; · exfalso; rw [addPState_eq_zero_of_lt63 hcPk63] at hbr; exact Bool.noConfusion hbr
        refine (hblk17 ppk hppk).conseq ?_; dsimp only [SrcLate]; rw [hppk]; sep_rw [hpackPpk]; sep_perm
      · simp only [↓reduceIte]; have h8 := hoChs8 rfl; subst h8; ir_enter; ir_steps; ir_branch hbr; swap; · exfalso; rw [addPState_eq_zero_of_lt63 hcPk63] at hbr; exact Bool.noConfusion hbr
        rw [show (BitVec.zeroExtend 64 8#32 : BitVec 64) = 8#64 from rfl]
        refine (hblk17 ppk hppk).conseq ?_; dsimp only [SrcLate]; rw [hppk]; sep_rw [hpackPpk]; sep_perm
  -- Stage 2 (B12/B21): clone receiverChains
  have hblk_rc : ∀ oLoc oRem oRoot wSc0 wOpt0 wOpt1 x0r (q70 q80 q90 qa0 qb0 qc0 : BitVec 128),
      VDec.IR.IRReaches protoSessionStructCloneIR callees ab post (if sd.receiverChains.length = 0 then 21 else 12)
        (if sd.receiverChains.length = 0
         then [.i64 srcPtr, .i64 wOpt0, .i64 (BitVec.ofNat 64 sd.receiverChains.length), .i64 wOpt1, .i64 (BitVec.ofNat 64 sd.localIdentityPublic.length), .i64 sretPtr, .i64 x0r]
         else [.i64 srcPtr, .i64 (BitVec.ofNat 64 sd.receiverChains.length), .i64 (BitVec.ofNat 64 sd.localIdentityPublic.length), .i64 sretPtr])
        (ptsToUninit sretPtr 344 ∗ AbUnused ∗ AbEarly oLoc oRem oRoot ∗ AbSc wSc0 q70 q80 q90 qa0 qb0 qc0 ∗
         ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 4 ∗ ptsToUninit (ab 0 + 28#64) 4 ∗ ptsToUninit (ab 0 + 32#64) 8 ∗
         ClonedVecParts m.Block oLoc sd.localIdentityPublic ∗ ClonedVecParts m.Block oRem sd.remoteIdentityPublic ∗ ClonedVecParts m.Block oRoot sd.rootKey ∗
         ClonedOptScParts m.Block (sretPtr + 144#64) wSc0 q70 q80 q90 qa0 qb0 qc0 sd.senderChain ∗
         SrcEarly ∗ SrcMid ∗ SrcLate ∗ chainHeap chPhys1 chSlots1) (tailPost := tPost) := by
    intro oLoc oRem oRoot wSc0 wOpt0 wOpt1 x0r q70 q80 q90 qa0 qb0 qc0
    by_cases hrc0 : sd.receiverChains.length = 0
    · simp only [hrc0, ↓reduceIte]; have hrcnil : sd.receiverChains = [] := List.eq_nil_of_length_eq_zero hrc0
      have hp2 : chPhys2 = chPhys1 := by simp [chPhys2, vecChainCost, hrc0]
      have hs2 : chSlots2 = chSlots1 := by simp [chSlots2, vecChainCost, hrc0]
      have hce : emp ⊢ ClonedVecChainParts m.Block 8#64 sd.receiverChains := by
        rw [hrcnil]; dsimp only [ClonedVecChainParts]; rw [pure_eq_emp ⟨by decide, by decide, by decide, by decide, by decide⟩, emp_sepConj]; exact Entails.rfl
      have hk := hblk_ppk oLoc oRem oRoot 8#64 wSc0 wOpt0 wOpt1 x0r q70 q80 q90 qa0 qb0 qc0 true (fun _ => rfl)
      simp only [↓reduceIte, hrc0] at hk ⊢
      refine hk.conseq ?_; dsimp only [ClonedEarly]; rw [← emp_sepConj (chainHeap chPhys1 chSlots1), ← hp2, ← hs2]
      have hex := hexit hpa0 hsa0; sep_rw [hce, hex]; sep_perm
    · simp only [hrc0, ↓reduceIte]; have hcChs_ne : cChs ≠ 0 := by pm_omega
      dsimp only [SrcMid]; simp only [hcChs_ne, ↓reduceIte]
      ir_enter; ir_steps; ir_call (abiCallSpec 0 0 rustNoAllocShimSpec)
      · ir_steps; ir_call (abiCallSpec 2 1 (unifiedRdlAllocSpec chainHeap m.Block MAX_MALLOC_REQ rcBufPhys rcBufSlots chPhys1 chSlots1 m.mallocStackNeed))
        · let outRcBuf := r0; ir_pure_left ⟨horcNe, horcAl, _, horcBnd⟩; ir_steps
          ir_branch hoom; · exfalso; simp only [beq_iff_eq] at hoom; exact horcNe hoom
          rw [mul_104_bv_ir (by pm_omega), ofNat64_toNat (by pm_omega)] at horcBnd ⊢
          ir_enter; rw [mul_104_bv_ir (by pm_omega)]
          have hstep_off : ∀ (base : BitVec 64) (d : Nat), base + BitVec.ofNat 64 (104 * d) + 104#64 = base + BitVec.ofNat 64 (104 * (d + 1)) := by
            intro base d; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add, Nat.add_comm]
          have hloop : ∀ (rem : List ProtoChainData) (done paL saL : Nat) (x0L : BitVec 64) (Frame : SepProp),
              done + rem.length = sd.receiverChains.length →
              (∀ c ∈ rem, ProtoChainCloneBounded c) →
              chainSliceCost chPhys rem ≤ paL → chainSliceCost chSlots rem ≤ saL →
              paL - chainSliceCost chPhys rem = chPhys2 → saL - chainSliceCost chSlots rem = chSlots2 →
              (∀ w0e w1e x0e, VDec.IR.IRReaches protoSessionStructCloneIR callees ab post 16
                [.i64 srcPtr, .i64 w0e, .i64 (BitVec.ofNat 64 sd.receiverChains.length), .i64 w1e, .i64 (BitVec.ofNat 64 sd.localIdentityPublic.length), .i64 sretPtr, .i64 outRcBuf, .i64 x0e]
                (ptsToUninit (ab 0 + 208#64) 104 ∗ ProtoChainSliceOwn m.Block (outRcBuf + BitVec.ofNat 64 (104 * done)) .full rem ∗
                 ProtoChainSliceOwn srcBlock (bChs + BitVec.ofNat 64 (104 * done)) dq rem ∗ Frame ∗ chainHeap chPhys2 chSlots2) (tailPost := tPost)) →
              VDec.IR.IRReaches protoSessionStructCloneIR callees ab post 14
                [.i64 (BitVec.ofNat 64 (104 * sd.receiverChains.length)), .i64 (BitVec.ofNat 64 (104 * done)), .i64 srcPtr,
                 .i64 (BitVec.ofNat 64 rem.length), .i64 (bChs + BitVec.ofNat 64 (104 * done)), .i64 outRcBuf,
                 .i64 (BitVec.ofNat 64 sd.receiverChains.length), .i64 (bChs + BitVec.ofNat 64 (104 * done)),
                 .i64 (BitVec.ofNat 64 sd.localIdentityPublic.length), .i64 sretPtr, .i64 x0L]
                (ptsToUninit (ab 0 + 208#64) 104 ∗ ptsToUninit (outRcBuf + BitVec.ofNat 64 (104 * done)) (104 * rem.length) ∗
                 ProtoChainSliceOwn srcBlock (bChs + BitVec.ofNat 64 (104 * done)) dq rem ∗ Frame ∗ chainHeap paL saL) (tailPost := tPost) := by
            intro rem; induction rem with
            | nil =>
              intro done paL saL x0L Frame hsum _ _ _ hpF hsF hcont
              have heq_done : done = sd.receiverChains.length := by simp at hsum; pm_omega
              subst heq_done
              ir_enter; ir_branch hbr; swap; · exfalso; simp only [beq_self_eq_true] at hbr; exact Bool.noConfusion hbr
              have hp2 : paL = chPhys2 := by simp [chainSliceCost] at hpF; pm_omega
              have hs2 : saL = chSlots2 := by simp [chainSliceCost] at hsF; pm_omega
              refine (hcont 0#64 (bChs + BitVec.ofNat 64 (104 * sd.receiverChains.length)) x0L).conseq ?_
              dsimp only [ProtoChainSliceOwn]; rw [hp2, hs2]; simp only [List.length_nil, Nat.mul_zero, ptsToUninit_zero]; sep_perm
            | cons ch tl ih =>
              intro done paL saL x0L Frame hsum hall hpaL hsaL hpF hsF hcont
              have hchBnd : ProtoChainCloneBounded ch := hall ch (List.mem_cons_self ..)
              have htlBnd : ∀ c ∈ tl, ProtoChainCloneBounded c := fun c hc => hall c (List.mem_cons_of_mem _ hc)
              have hne_bytes : BitVec.ofNat 64 (104 * sd.receiverChains.length) ≠ BitVec.ofNat 64 (104 * done) := by
                intro heq; have h1 := congrArg BitVec.toNat heq
                rw [ofNat64_toNat (by pm_omega), ofNat64_toNat (by simp at hsum; pm_omega)] at h1; simp at hsum; pm_omega
              ir_enter; ir_branch hbr
              · exfalso; simp only [beq_iff_eq] at hbr; exact hne_bytes hbr
              let outElem := outRcBuf + BitVec.ofNat 64 (104 * done)
              let srcElem := bChs + BitVec.ofNat 64 (104 * done)
              have hout104 : outElem.toNat + 104 ≤ 2 ^ 64 := by
                dsimp only [outElem, outRcBuf] at *; simp only [List.length_cons] at hsum
                rw [BitVec.toNat_add, ofNat64_toNat (by pm_omega), Nat.mod_eq_of_lt (by pm_omega)]; pm_omega
              dsimp only [ProtoChainSliceOwn]
              have hsplit_out : ptsToUninit outElem (104 * (ch :: tl).length) = ptsToUninit outElem 104 ∗ ptsToUninit (outRcBuf + BitVec.ofNat 64 (104 * (done + 1))) (104 * tl.length) := by
                rw [show 104 * (ch :: tl).length = 104 + 104 * tl.length by simp [Nat.mul_add, Nat.add_comm], ptsToUninit_add (by simp at hsum; pm_omega), hstep_off outRcBuf done]
              rw [hsplit_out]; ir_sep_apply (Entails.of_eq (split_uninit_104_b15 outElem))
              ir_enter; ir_steps
              ir_call (abiCallSpec 2 1 (protoChainCloneCostSpec chainHeap m.Block srcBlock chPhys chSlots (ab 0 + 208#64) srcElem dq ch paL saL m.mallocStackNeed chainStack))
              · let x0_c := r0
                ir_sep_apply (reloc_protoChain m.Block .full ch (ab 0 + 208#64) outElem hout104)
                ir_exists bsCh; ir_pure_left hbsCh
                ir_sep_apply (Entails.of_eq (split_104_b15 (ab 0 + 208#64) bsCh hbsCh))
                simp only [BitVec.add_assoc]
                repeat ir_step_mem
                have hrejoin_ab : (ptsTo (ab 0 + 208#64) .full (AtomSep.Pure.readSlice bsCh 0 16) ∗ ptsTo (ab 0 + 224#64) .full (AtomSep.Pure.readSlice bsCh 16 16) ∗ ptsTo (ab 0 + 240#64) .full (AtomSep.Pure.readSlice bsCh 32 16) ∗ ptsTo (ab 0 + 256#64) .full (AtomSep.Pure.readSlice bsCh 48 16) ∗ ptsTo (ab 0 + 272#64) .full (AtomSep.Pure.readSlice bsCh 64 16) ∗ ptsTo (ab 0 + 288#64) .full (AtomSep.Pure.readSlice bsCh 80 16) ∗ ptsTo (ab 0 + 304#64) .full (AtomSep.Pure.readSlice bsCh 96 8)) ⊢ ptsTo (ab 0 + 208#64) .full bsCh := by
                  have h := split_104_b15 (ab 0 + 208#64) bsCh hbsCh; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; rw [← h]; sep_perm
                have hrejoin_out : (ptsTo outElem .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bsCh 0 16) 0)) ∗ ptsTo (outElem + 16#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bsCh 16 16) 0)) ∗ ptsTo (outElem + 32#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bsCh 32 16) 0)) ∗ ptsTo (outElem + 48#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bsCh 48 16) 0)) ∗ ptsTo (outElem + 64#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bsCh 64 16) 0)) ∗ ptsTo (outElem + 80#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bsCh 80 16) 0)) ∗ ptsTo (outElem + 96#64) .full (leBytes64 (word64OfBytesLE (AtomSep.Pure.readSlice bsCh 96 8) 0))) ⊢ ptsTo outElem .full bsCh := by
                  have h := split_104_b15 outElem bsCh hbsCh
                  rw [leBytes128_slice bsCh 0 (by pm_omega), leBytes128_slice bsCh 16 (by pm_omega), leBytes128_slice bsCh 32 (by pm_omega), leBytes128_slice bsCh 48 (by pm_omega), leBytes128_slice bsCh 64 (by pm_omega), leBytes128_slice bsCh 80 (by pm_omega), leBytes64_slice bsCh 96 (by pm_omega)]
                  dsimp only [AtomSep.Pure.readSlice] at h; rw [← h]; sep_perm
                ir_sep_apply hrejoin_ab; ir_sep_rw [forget_ptsTo (ab 0 + 208#64) bsCh 104 hbsCh]
                ir_sep_apply hrejoin_out
                ir_sep_apply (AtomSep.sepImp_mp_symm (ptsTo outElem .full bsCh) (ProtoChainOwn m.Block outElem .full ch))
                ir_steps
                have hlen_lt : (ch :: tl).length < 2 ^ 64 := by simp only [List.length_cons] at hsum ⊢; pm_omega
                have htl_lt : tl.length < 2 ^ 64 := by simp only [List.length_cons] at hsum ⊢; pm_omega
                have hsub1 : BitVec.ofNat 64 (ch :: tl).length - 1#64 = BitVec.ofNat 64 tl.length := by
                  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ofNat64_toNat hlen_lt]; simp), ofNat64_toNat hlen_lt, ofNat64_toNat htl_lt]; simp
                rw [hsub1]; cases htl : tl with
                | nil =>
                  subst htl; ir_branch hdone; · exfalso; revert hdone; decide
                  have hp2 : paL - chPhys ch = chPhys2 := by simp [chainSliceCost] at hpF; pm_omega
                  have hs2 : saL - chSlots ch = chSlots2 := by simp [chainSliceCost] at hsF; pm_omega
                  refine (hcont 0#64 (bChs + (BitVec.ofNat 64 (104 * done) + 104#64)) x0_c).conseq ?_
                  dsimp only [ProtoChainSliceOwn, outElem, srcElem]; rw [hp2, hs2]; simp only [List.length_nil, Nat.mul_zero, ptsToUninit_zero]; sep_perm
                | cons ch2 tl2 =>
                  ir_branch hdone; swap; · exfalso; simp only [bne_eq_false_iff_eq] at hdone; have h0 := congrArg BitVec.toNat hdone; rw [ofNat64_toNat (by rw [← htl]; exact htl_lt)] at h0; simp at h0
                  rw [← htl]; have hdone_add : BitVec.ofNat 64 (104 * done) + 104#64 = BitVec.ofNat 64 (104 * (done + 1)) := by apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add, Nat.add_comm]
                  rw [hdone_add]
                  refine (ih (done + 1) (paL - chPhys ch) (saL - chSlots ch) x0_c (ProtoChainOwn m.Block outElem .full ch ∗ ProtoChainOwn srcBlock srcElem dq ch ∗ Frame)
                    (by simp at hsum; pm_omega) htlBnd (by dsimp only [chainSliceCost] at hpaL; pm_omega) (by dsimp only [chainSliceCost] at hsaL; pm_omega)
                    (by dsimp only [chainSliceCost] at hpF; pm_omega) (by dsimp only [chainSliceCost] at hsF; pm_omega)
                    (fun w0e w1e x0e => (hcont w0e w1e x0e).conseq (by dsimp only [ProtoChainSliceOwn, outElem, srcElem]; rw [hstep_off outRcBuf, hstep_off bChs]; sep_perm))).conseq ?_
                  dsimp only [srcElem]; rw [show (OfNat.ofNat 104 : BitVec 64) = 104#64 from rfl, ← BitVec.add_assoc, hstep_off bChs]; sep_perm
              · exact ⟨ab 0 + 208#64, srcElem, ch, paL, saL, rfl⟩
              · exact ⟨rfl, rfl, by fast_bv, hchBnd, by dsimp only [chainSliceCost] at hpaL; pm_omega, by dsimp only [chainSliceCost] at hsaL; pm_omega⟩
          rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 (104 * 0) from rfl, show bChs = bChs + BitVec.ofNat 64 (104 * 0) by simp]
          have hcl_rc : (ProtoChainSliceOwn m.Block outRcBuf .full sd.receiverChains ∗ m.Block outRcBuf (104 * sd.receiverChains.length)) ⊢ ClonedVecChainParts m.Block outRcBuf sd.receiverChains := by
            dsimp only [ClonedVecChainParts]; rw [pure_eq_emp ⟨by pm_omega, by pm_omega, horcNe, by dsimp only [outRcBuf]; pm_omega, horcBnd⟩, emp_sepConj]; simp only [hrc0, ↓reduceIte]; sep_perm
          refine (hloop sd.receiverChains 0 (chPhys1 - rcBufPhys (104 * sd.receiverChains.length)) (chSlots1 - rcBufSlots (104 * sd.receiverChains.length)) outRcBuf
            (ptsToUninit sretPtr 344 ∗ ptsToUninit (ab 0 + 48#64) 4 ∗ ptsToUninit (ab 0 + 96#64) 4 ∗ ptsToUninit (ab 0 + 200#64) 8 ∗ ptsToUninit (ab 0 + 312#64) 16 ∗
             AbEarly oLoc oRem oRoot ∗ AbSc wSc0 q70 q80 q90 qa0 qb0 qc0 ∗
             ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 4 ∗ ptsToUninit (ab 0 + 28#64) 4 ∗ ptsToUninit (ab 0 + 32#64) 8 ∗
             ClonedVecParts m.Block oLoc sd.localIdentityPublic ∗ ClonedVecParts m.Block oRem sd.remoteIdentityPublic ∗ ClonedVecParts m.Block oRoot sd.rootKey ∗
             ClonedOptScParts m.Block (sretPtr + 144#64) wSc0 q70 q80 q90 qa0 qb0 qc0 sd.senderChain ∗ m.Block outRcBuf (104 * sd.receiverChains.length) ∗
             SrcEarly ∗ ptsToU64 (srcPtr + 72#64) dq (BitVec.ofNat 64 cChs) ∗ ptsToU64 (srcPtr + 80#64) dq bChs ∗ ptsToU64 (srcPtr + 88#64) dq (BitVec.ofNat 64 sd.receiverChains.length) ∗
             (if dq = .full then ptsToUninit (bChs + BitVec.ofNat 64 (104 * sd.receiverChains.length)) (104 * (cChs - sd.receiverChains.length)) ∗ srcBlock bChs (104 * cChs) else emp) ∗
             OptProtoChainOwn srcBlock (srcPtr + 144#64) dq sd.senderChain ∗ SrcLate)
            (Nat.zero_add _) hchsAll
            (by dsimp only [chPhys1, vecChainCost] at hch_le_p' ⊢; simp only [hrc0, ↓reduceIte] at hch_le_p' ⊢; pm_omega)
            (by dsimp only [chSlots1, vecChainCost] at hch_le_s' ⊢; simp only [hrc0, ↓reduceIte] at hch_le_s' ⊢; pm_omega)
            (by dsimp only [chPhys2, chPhys1, vecChainCost]; simp only [hrc0, ↓reduceIte]; pm_omega)
            (by dsimp only [chSlots2, chSlots1, vecChainCost]; simp only [hrc0, ↓reduceIte]; pm_omega)
            (fun w0e w1e x0e => (hblk_ppk oLoc oRem oRoot outRcBuf wSc0 w0e w1e x0e q70 q80 q90 qa0 qb0 qc0 false (by intro h; cases h)).conseq (by
              dsimp only [AbUnused, ClonedEarly, SrcMid]; simp only [hcChs_ne, ↓reduceIte, Nat.mul_zero, BitVec.add_zero]
              have hex := hexit hpa0 hsa0; sep_rw [hcl_rc, hex]; sep_perm))).conseq ?_
          dsimp only [AbUnused]; simp only [Nat.mul_zero, BitVec.add_zero]; sep_perm
        · exact Or.inr ⟨chPhys1, chSlots1, rfl⟩
        · rw [mul_104_bv_ir (by pm_omega), ofNat64_toNat (by pm_omega)]
          exact ⟨by pm_omega, hchs104Max, by decide, by change 8 ≤ _; pm_omega,
            by dsimp only [chPhys1, vecChainCost] at hch_le_p' ⊢; simp only [hrc0, ↓reduceIte] at hch_le_p' ⊢; pm_omega,
            by dsimp only [chSlots1, vecChainCost] at hch_le_s' ⊢; simp only [hrc0, ↓reduceIte] at hch_le_s' ⊢; pm_omega⟩
      · exact rfl
  -- Stage 1 (B10): store early fields + clone senderChain (B20 / B11)
  have hblk10 : ∀ oLoc oRem oRoot x0_10,
      VDec.IR.IRReaches protoSessionStructCloneIR callees ab post 10
        [.i64 srcPtr, .i64 (BitVec.zeroExtend 64 sd.sessionVersion), .i64 (BitVec.ofNat 64 sd.remoteIdentityPublic.length),
         .i64 oLoc, .i64 oRem, .i64 (BitVec.ofNat 64 sd.rootKey.length), .i64 (BitVec.ofNat 64 sd.localIdentityPublic.length), .i64 sretPtr, .i64 x0_10]
        (ptsToUninit sretPtr 344 ∗ AbUnused ∗ ptsToU64 (ab 0 + 56#64) .full oRoot ∗
         ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 4 ∗ ptsToUninit (ab 0 + 28#64) 4 ∗ ptsToUninit (ab 0 + 32#64) 8 ∗
         ptsToUninit (ab 0 + 40#64) 8 ∗ ptsToUninit (ab 0 + 52#64) 4 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 8 ∗ ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 100#64) 4 ∗
         ptsToUninit (ab 0 + 104#64) 32 ∗ ptsToUninit (ab 0 + 136#64) 32 ∗ ptsToUninit (ab 0 + 168#64) 32 ∗
         ClonedVecParts m.Block oLoc sd.localIdentityPublic ∗ ClonedVecParts m.Block oRem sd.remoteIdentityPublic ∗ ClonedVecParts m.Block oRoot sd.rootKey ∗
         SrcEarly ∗ SrcMid ∗ SrcLate ∗ m.Heap pa3 sa3) (tailPost := tPost) := by
    intro oLoc oRem oRoot x0_10
    ir_sep_apply (henter hpa0 hsa0)
    dsimp only [SrcEarly, SrcMid]
    cases hsc : sd.senderChain with
    | none =>
      dsimp only [OptProtoChainOwn]; ir_exists scTail; ir_pure_left ⟨hsSc104, hscTail⟩
      ir_enter; ir_steps; ir_branch hbr; swap; · exfalso; revert hbr; decide
      have hpackScN : (ptsToU64 (srcPtr + 144#64) dq vecNoneNicheWord ∗ ptsTo ((srcPtr + 144#64) + 8#64) dq scTail) ⊢ OptProtoChainOwn srcBlock (srcPtr + 144#64) dq none := by
        dsimp only [OptProtoChainOwn]; refine Entails.trans ?_ (sepExists_intro _ scTail); rw [pure_eq_emp ⟨hsSc104, hscTail⟩, emp_sepConj]; sep_perm
      have hp1 : chPhys1 = chPhys0 := by simp [chPhys1, optChainCost, hsc]
      have hs1 : chSlots1 = chSlots0 := by simp [chSlots1, optChainCost, hsc]
      have hsp32 : ∀ a : BitVec 64, ptsToUninit a 32 = ptsToUninit a 16 ∗ ptsToUninit (a + 16#64) 16 := fun a => by rw [show (32 : Nat) = 16 + 16 from rfl, ptsToUninit_add (by decide)]
      ir_sep_apply (Entails.of_eq (hsp32 (ab 0 + 104#64))); ir_sep_apply (Entails.of_eq (hsp32 (ab 0 + 136#64))); ir_sep_apply (Entails.of_eq (hsp32 (ab 0 + 168#64)))
      simp only [BitVec.add_assoc]
      ir_materialize_uninit (ab 0 + 104#64) bq70 hbq70; let q70 := word128OfBytesLE bq70 0; rw [ptsTo_eq_128 _ _ hbq70]
      ir_materialize_uninit (ab 0 + 120#64) bq80 hbq80; let q80 := word128OfBytesLE bq80 0; rw [ptsTo_eq_128 _ _ hbq80]
      ir_materialize_uninit (ab 0 + 136#64) bq90 hbq90; let q90 := word128OfBytesLE bq90 0; rw [ptsTo_eq_128 _ _ hbq90]
      ir_materialize_uninit (ab 0 + 152#64) bqa0 hbqa0; let qa0 := word128OfBytesLE bqa0 0; rw [ptsTo_eq_128 _ _ hbqa0]
      ir_materialize_uninit (ab 0 + 168#64) bqb0 hbqb0; let qb0 := word128OfBytesLE bqb0 0; rw [ptsTo_eq_128 _ _ hbqb0]
      ir_materialize_uninit (ab 0 + 184#64) bqc0 hbqc0; let qc0 := word128OfBytesLE bqc0 0; rw [ptsTo_eq_128 _ _ hbqc0]
      have hsc_n : emp ⊢ ClonedOptScParts m.Block (sretPtr + 144#64) vecNoneNicheWord q70 q80 q90 qa0 qb0 qc0 sd.senderChain := by
        rw [hsc]; dsimp only [ClonedOptScParts]; rw [pure_eq_emp rfl]; exact Entails.rfl
      ir_enter; ir_steps
      by_cases hrc0 : sd.receiverChains.length = 0
      · ir_branch hbr2; · exfalso; simp [hrc0] at hbr2
        have hk := hblk_rc oLoc oRem oRoot vecNoneNicheWord oLoc (BitVec.ofNat 64 sd.remoteIdentityPublic.length) x0_10 q70 q80 q90 qa0 qb0 qc0
        simp only [hrc0, ↓reduceIte] at hk ⊢; refine hk.conseq ?_; dsimp only [AbEarly, AbSc, SrcEarly, SrcMid]; rw [hsc, hp1, hs1, ← emp_sepConj (chainHeap chPhys0 chSlots0)]; simp only [hrc0, ze64_trunc32]; sep_rw [hpackScN, hsc_n]; simp only [hsc]; sep_perm
      · ir_branch hbr2; swap; · exfalso; simp only [bne_eq_false_iff_eq] at hbr2; exact hrc0 ((ofNat64_eq_zero_iff (by pm_omega)).mp (beq_iff_eq.mpr hbr2))
        have hk := hblk_rc oLoc oRem oRoot vecNoneNicheWord oLoc (BitVec.ofNat 64 sd.remoteIdentityPublic.length) x0_10 q70 q80 q90 qa0 qb0 qc0
        simp only [hrc0, ↓reduceIte] at hk; refine hk.conseq ?_; dsimp only [AbEarly, AbSc, SrcEarly, SrcMid]; rw [hsc, hp1, hs1, ← emp_sepConj (chainHeap chPhys0 chSlots0)]; simp only [ze64_trunc32]; sep_rw [hpackScN, hsc_n]; simp only [hsc]; sep_perm
    | some sc =>
      have hscBnd' : ProtoChainCloneBounded sc := by simpa [hsc] using hscBnd
      dsimp only [OptProtoChainOwn, ProtoChainOwn]
      ir_pure_left hsSc104
      have hunf_srk : RustVecU8Own srcBlock (srcPtr + 144#64) dq sc.senderRatchetKey = (∃ₛ cap bufPtr, ⌜(srcPtr + 144#64).toNat + 24 ≤ 2 ^ 64 ∧ sc.senderRatchetKey.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗ ptsToU64 (srcPtr + 144#64) dq (BitVec.ofNat 64 cap) ∗ ptsToU64 ((srcPtr + 144#64) + 8#64) dq bufPtr ∗ ptsToU64 ((srcPtr + 144#64) + 16#64) dq (BitVec.ofNat 64 sc.senderRatchetKey.length) ∗ if cap = 0 then emp else ptsTo bufPtr dq sc.senderRatchetKey ∗ if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 sc.senderRatchetKey.length) (cap - sc.senderRatchetKey.length) ∗ srcBlock bufPtr cap else emp) := rfl
      ir_sep_apply (Entails.of_eq hunf_srk)
      ir_exists cS1; ir_exists bS1; ir_pure_left ⟨hsS1_24, hleS1, hcS1_63, hneS1, hbndS1⟩
      have hpackScS : (ptsToU64 (srcPtr + 144#64) dq (BitVec.ofNat 64 cS1) ∗ ptsToU64 ((srcPtr + 144#64) + 8#64) dq bS1 ∗ ptsToU64 ((srcPtr + 144#64) + 16#64) dq (BitVec.ofNat 64 sc.senderRatchetKey.length) ∗ (if cS1 = 0 then emp else ptsTo bS1 dq sc.senderRatchetKey ∗ if dq = .full then ptsToUninit (bS1 + BitVec.ofNat 64 sc.senderRatchetKey.length) (cS1 - sc.senderRatchetKey.length) ∗ srcBlock bS1 cS1 else emp) ∗ RustVecU8Own srcBlock ((srcPtr + 144#64) + 24#64) dq sc.senderRatchetKeyPrivate ∗ VecProtoMessageKeyOwn srcBlock ((srcPtr + 144#64) + 48#64) dq sc.messageKeys ∗ OptProtoChainKeyOwn srcBlock ((srcPtr + 144#64) + 72#64) dq sc.chainKey) ⊢ ProtoChainOwn srcBlock (srcPtr + 144#64) dq sc := by
        dsimp only [ProtoChainOwn]; rw [pure_eq_emp hsSc104, emp_sepConj]
        sep_rw [pack_rustVecU8Src (block := srcBlock) (ptr := srcPtr + 144#64) (bufPtr := bS1) (dq := dq) (cap := cS1) (bs := sc.senderRatchetKey) ⟨hsS1_24, hleS1, hcS1_63, hneS1, hbndS1⟩]; sep_perm
      ir_enter; ir_steps; ir_branch hbr; · exfalso; rw [addPState_eq_zero_of_lt63 hcS1_63] at hbr; exact Bool.noConfusion hbr
      ir_sep_apply hpackScS; dsimp only [AbUnused]; ir_enter; ir_steps
      ir_call (abiCallSpec 2 1 (protoChainCloneCostSpec chainHeap m.Block srcBlock chPhys chSlots (ab 0 + 208#64) (srcPtr + 144#64) dq sc chPhys0 chSlots0 m.mallocStackNeed chainStack))
      · let x0_sc := r0
        ir_sep_apply (reloc_protoChain m.Block .full sc (ab 0 + 208#64) (sretPtr + 144#64) (by fast_bv))
        ir_exists bsSc; ir_pure_left hbsSc
        ir_sep_apply (Entails.of_eq (split_104_b11 (ab 0 + 208#64) bsSc hbsSc))
        simp only [BitVec.add_assoc]
        repeat ir_step_mem
        have hrejoin_ab : (ptsTo (ab 0 + 208#64) .full (AtomSep.Pure.readSlice bsSc 0 8) ∗ ptsTo (ab 0 + 216#64) .full (AtomSep.Pure.readSlice bsSc 8 16) ∗ ptsTo (ab 0 + 232#64) .full (AtomSep.Pure.readSlice bsSc 24 16) ∗ ptsTo (ab 0 + 248#64) .full (AtomSep.Pure.readSlice bsSc 40 16) ∗ ptsTo (ab 0 + 264#64) .full (AtomSep.Pure.readSlice bsSc 56 16) ∗ ptsTo (ab 0 + 280#64) .full (AtomSep.Pure.readSlice bsSc 72 16) ∗ ptsTo (ab 0 + 296#64) .full (AtomSep.Pure.readSlice bsSc 88 16)) ⊢ ptsTo (ab 0 + 208#64) .full bsSc := by
          have h := split_104_b11 (ab 0 + 208#64) bsSc hbsSc; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; rw [← h]; sep_perm
        ir_sep_apply hrejoin_ab; ir_sep_rw [forget_ptsTo (ab 0 + 208#64) bsSc 104 hbsSc]
        ir_steps
        let wSc0 := word64OfBytesLE (AtomSep.Pure.readSlice bsSc 0 8) 0
        let q70 := word128OfBytesLE (AtomSep.Pure.readSlice bsSc 8 16) 0
        let q80 := word128OfBytesLE (AtomSep.Pure.readSlice bsSc 24 16) 0
        let q90 := word128OfBytesLE (AtomSep.Pure.readSlice bsSc 40 16) 0
        let qa0 := word128OfBytesLE (AtomSep.Pure.readSlice bsSc 56 16) 0
        let qb0 := word128OfBytesLE (AtomSep.Pure.readSlice bsSc 72 16) 0
        let qc0 := word128OfBytesLE (AtomSep.Pure.readSlice bsSc 88 16) 0
        have hsc_p : (ptsTo (sretPtr + 144#64) .full bsSc -∗ ProtoChainOwn m.Block (sretPtr + 144#64) .full sc) ⊢ ClonedOptScParts m.Block (sretPtr + 144#64) wSc0 q70 q80 q90 qa0 qb0 qc0 sd.senderChain := by
          rw [hsc]; dsimp only [ClonedOptScParts]; refine Entails.trans ?_ (sepExists_intro _ bsSc)
          rw [pure_eq_emp ⟨hbsSc, leBytes64_slice bsSc 0 (by pm_omega), leBytes128_slice bsSc 8 (by pm_omega), leBytes128_slice bsSc 24 (by pm_omega), leBytes128_slice bsSc 40 (by pm_omega), leBytes128_slice bsSc 56 (by pm_omega), leBytes128_slice bsSc 72 (by pm_omega), leBytes128_slice bsSc 88 (by pm_omega)⟩, emp_sepConj]; exact Entails.rfl
        have hp1 : chPhys1 = chPhys0 - chPhys sc := by simp [chPhys1, optChainCost, hsc]
        have hs1 : chSlots1 = chSlots0 - chSlots sc := by simp [chSlots1, optChainCost, hsc]
        by_cases hrc0 : sd.receiverChains.length = 0
        · ir_branch hbr2; swap; · exfalso; simp [hrc0] at hbr2
          have hk := hblk_rc oLoc oRem oRoot wSc0 oLoc (BitVec.ofNat 64 sd.remoteIdentityPublic.length) x0_sc q70 q80 q90 qa0 qb0 qc0
          simp only [hrc0, ↓reduceIte] at hk ⊢; refine hk.conseq ?_; dsimp only [AbUnused, AbEarly, AbSc, SrcEarly, SrcMid]; simp only [hsc, OptProtoChainOwn, hrc0, hp1, hs1, ze64_trunc32]; sep_rw [hsc_p]; simp only [hsc]; sep_perm
        · ir_branch hbr2; · exfalso; exact hrc0 ((ofNat64_eq_zero_iff (by pm_omega)).mp hbr2)
          have hk := hblk_rc oLoc oRem oRoot wSc0 oLoc (BitVec.ofNat 64 sd.remoteIdentityPublic.length) x0_sc q70 q80 q90 qa0 qb0 qc0
          simp only [hrc0, ↓reduceIte] at hk; refine hk.conseq ?_; dsimp only [AbUnused, AbEarly, AbSc, SrcEarly, SrcMid]; simp only [hsc, OptProtoChainOwn, hp1, hs1, ze64_trunc32]; sep_rw [hsc_p]; simp only [hsc]; sep_perm
      · exact ⟨ab 0 + 208#64, srcPtr + 144#64, sc, chPhys0, chSlots0, rfl⟩
      · exact ⟨rfl, rfl, by fast_bv, hscBnd', by dsimp only [optChainCost] at hch_le_p'; simp only [hsc] at hch_le_p'; pm_omega, by dsimp only [optChainCost] at hch_le_s'; simp only [hsc] at hch_le_s'; pm_omega⟩
  -- Stage 0c (B9/B5): clone rootKey
  let AbRest0 : SepProp := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 4 ∗ ptsToUninit (ab 0 + 28#64) 4 ∗ ptsToUninit (ab 0 + 32#64) 8 ∗
    ptsToUninit (ab 0 + 40#64) 8 ∗ ptsToUninit (ab 0 + 52#64) 4 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 8 ∗ ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 100#64) 4 ∗
    ptsToUninit (ab 0 + 104#64) 32 ∗ ptsToUninit (ab 0 + 136#64) 32 ∗ ptsToUninit (ab 0 + 168#64) 32
  have hblk_root : ∀ oLoc oRem x0r,
      VDec.IR.IRReaches protoSessionStructCloneIR callees ab post (if sd.rootKey.length = 0 then 9 else 5)
        (if sd.rootKey.length = 0
         then [.i64 srcPtr, .i64 (BitVec.zeroExtend 64 sd.sessionVersion), .i64 (BitVec.ofNat 64 sd.remoteIdentityPublic.length), .i64 oLoc, .i64 oRem, .i64 (BitVec.ofNat 64 sd.rootKey.length), .i64 (BitVec.ofNat 64 sd.localIdentityPublic.length), .i64 sretPtr, .i64 x0r]
         else [.i64 srcPtr, .i64 (BitVec.ofNat 64 sd.rootKey.length), .i64 (BitVec.zeroExtend 64 sd.sessionVersion), .i64 (BitVec.ofNat 64 sd.remoteIdentityPublic.length), .i64 oLoc, .i64 oRem, .i64 (BitVec.ofNat 64 sd.localIdentityPublic.length), .i64 sretPtr])
        (ptsToUninit sretPtr 344 ∗ AbUnused ∗ AbRest0 ∗ ClonedVecParts m.Block oLoc sd.localIdentityPublic ∗ ClonedVecParts m.Block oRem sd.remoteIdentityPublic ∗ SrcEarly ∗ SrcMid ∗ SrcLate ∗ m.Heap pa2 sa2) (tailPost := tPost) := by
    intro oLoc oRem x0r; by_cases hrt0 : sd.rootKey.length = 0
    · simp only [hrt0, ↓reduceIte]; have hrtnil : sd.rootKey = [] := List.eq_nil_of_length_eq_zero hrt0
      have hp3 : pa3 = pa2 := by simp [pa3, vecU8ClonePhysCost, hrt0]
      have hs3 : sa3 = sa2 := by simp [sa3, vecU8CloneSlotsCost, hrt0]
      have hce : emp ⊢ ClonedVecParts m.Block 1#64 sd.rootKey := hrtnil ▸ clonedVecParts_empty m.Block
      dsimp only [AbRest0]; ir_enter; ir_steps; rw [show (BitVec.zeroExtend 64 1#32 : BitVec 64) = 1#64 from rfl]
      have hk := hblk10 oLoc oRem 1#64 x0r; simp only [hrt0] at hk
      refine hk.conseq ?_; rw [hp3, hs3, ← emp_sepConj (m.Heap pa2 sa2)]; sep_rw [hce]; sep_perm
    · simp only [hrt0, ↓reduceIte]; have hcRt_ne : cRt ≠ 0 := by pm_omega
      dsimp only [AbRest0, SrcEarly]; simp only [hcRt_ne, ↓reduceIte]
      ir_enter; ir_steps; ir_call (abiCallSpec 0 0 rustNoAllocShimSpec)
      · ir_steps; ir_call (abiCallSpec 2 1 (unifiedRdlAllocSpec m.Heap m.Block MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost pa2 sa2 m.mallocStackNeed))
        · let oRt := r0; ir_pure_left ⟨hortNe, _, _, hortBnd⟩; ir_steps; ir_branch hoom; · exfalso; simp only [beq_iff_eq] at hoom; exact hortNe hoom
          ir_enter; ir_steps; ir_call (abiCallSpec 3 1 (memcpyUninitSpec dq sd.rootKey))
          · ir_pure_left _; rw [ofNat64_toNat (by pm_omega)] at hortBnd ⊢; ir_steps
            have hp3 : pa3 = pa2 - mallocPhysCost sd.rootKey.length := by simp [pa3, vecU8ClonePhysCost, hrt0]
            have hs3 : sa3 = sa2 - mallocSlotsCost sd.rootKey.length := by simp [sa3, vecU8CloneSlotsCost, hrt0]
            have hcp := clonedVecParts_nonempty (block := m.Block) (outBuf := oRt) hrt0 (by pm_omega) hortNe hortBnd
            refine (hblk10 oLoc oRem oRt r0).conseq ?_; dsimp only [SrcEarly]; simp only [hcRt_ne, ↓reduceIte, hp3, hs3]; sep_rw [hcp]; sep_perm
          · exact ⟨sd.rootKey, rfl⟩
          · rw [ofNat64_toNat (by pm_omega)] at hortBnd; exact memcpy_u8_pure hrootMax hortBnd (by pm_omega)
        · exact Or.inl ⟨pa2, sa2, rfl⟩
        · exact alloc_u8_pure_ir mallocPhysCost mallocSlotsCost (by pm_omega) hrootMax (by rw [show vecU8ClonePhysCost sd.rootKey = mallocPhysCost sd.rootKey.length by simp [vecU8ClonePhysCost, hrt0]] at hpre_le_p; dsimp only [pa2, pa1]; pm_omega) (by rw [show vecU8CloneSlotsCost sd.rootKey = mallocSlotsCost sd.rootKey.length by simp [vecU8CloneSlotsCost, hrt0]] at hpre_le_s; dsimp only [sa2, sa1]; pm_omega)
      · exact rfl
  -- Stage 0b (B8/B3): clone remoteIdentityPublic
  have hblk_rem : ∀ oLoc x0m,
      VDec.IR.IRReaches protoSessionStructCloneIR callees ab post (if sd.remoteIdentityPublic.length = 0 then 8 else 3)
        (if sd.remoteIdentityPublic.length = 0
         then [.i64 srcPtr, .i64 (BitVec.ofNat 64 sd.localIdentityPublic.length), .i64 (BitVec.zeroExtend 64 sd.sessionVersion), .i64 (BitVec.ofNat 64 sd.remoteIdentityPublic.length), .i64 oLoc, .i64 sretPtr, .i64 x0m]
         else [.i64 srcPtr, .i64 (BitVec.ofNat 64 sd.remoteIdentityPublic.length), .i64 (BitVec.ofNat 64 sd.localIdentityPublic.length), .i64 (BitVec.zeroExtend 64 sd.sessionVersion), .i64 oLoc, .i64 sretPtr])
        (ptsToUninit sretPtr 344 ∗ AbUnused ∗ AbRest0 ∗ ClonedVecParts m.Block oLoc sd.localIdentityPublic ∗ SrcEarly ∗ SrcMid ∗ SrcLate ∗ m.Heap pa1 sa1) (tailPost := tPost) := by
    intro oLoc x0m; by_cases hr0 : sd.remoteIdentityPublic.length = 0
    · simp only [hr0, ↓reduceIte]; have hrnil : sd.remoteIdentityPublic = [] := List.eq_nil_of_length_eq_zero hr0
      have hp2 : pa2 = pa1 := by simp [pa2, vecU8ClonePhysCost, hr0]
      have hs2 : sa2 = sa1 := by simp [sa2, vecU8CloneSlotsCost, hr0]
      have hce : emp ⊢ ClonedVecParts m.Block 1#64 sd.remoteIdentityPublic := hrnil ▸ clonedVecParts_empty m.Block
      dsimp only [SrcEarly]; ir_enter; ir_steps; rw [show (BitVec.zeroExtend 64 1#32 : BitVec 64) = 1#64 from rfl]
      by_cases hrt0 : sd.rootKey.length = 0
      · ir_branch hbr; · exfalso; simp [hrt0] at hbr
        have hk := hblk_root oLoc 1#64 x0m; simp only [hrt0, hr0, ↓reduceIte] at hk ⊢
        refine hk.conseq ?_; dsimp only [SrcEarly]; rw [hp2, hs2, ← emp_sepConj (m.Heap pa1 sa1)]; simp only [hr0, hrt0]; sep_rw [hce]; sep_perm
      · ir_branch hbr; swap; · exfalso; simp only [bne_eq_false_iff_eq] at hbr; exact hrt0 ((ofNat64_eq_zero_iff (by pm_omega)).mp (beq_iff_eq.mpr hbr))
        have hk := hblk_root oLoc 1#64 x0m; simp only [hrt0, hr0, ↓reduceIte] at hk ⊢
        refine hk.conseq ?_; dsimp only [SrcEarly]; rw [hp2, hs2, ← emp_sepConj (m.Heap pa1 sa1)]; simp only [hr0]; sep_rw [hce]; sep_perm
    · simp only [hr0, ↓reduceIte]; have hcR_ne : cR ≠ 0 := by pm_omega
      dsimp only [SrcEarly]; simp only [hcR_ne, ↓reduceIte]
      ir_enter; ir_steps; ir_call (abiCallSpec 0 0 rustNoAllocShimSpec)
      · ir_steps; ir_call (abiCallSpec 2 1 (unifiedRdlAllocSpec m.Heap m.Block MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost pa1 sa1 m.mallocStackNeed))
        · let oRem := r0; ir_pure_left ⟨horNe, _, _, horBnd⟩; ir_steps; ir_branch hoom; · exfalso; simp only [beq_iff_eq] at hoom; exact horNe hoom
          ir_enter; ir_call (abiCallSpec 3 1 (memcpyUninitSpec dq sd.remoteIdentityPublic))
          · ir_pure_left _; rw [ofNat64_toNat (by pm_omega)] at horBnd ⊢; ir_steps
            have hp2 : pa2 = pa1 - mallocPhysCost sd.remoteIdentityPublic.length := by simp [pa2, vecU8ClonePhysCost, hr0]
            have hs2 : sa2 = sa1 - mallocSlotsCost sd.remoteIdentityPublic.length := by simp [sa2, vecU8CloneSlotsCost, hr0]
            have hcp := clonedVecParts_nonempty (block := m.Block) (outBuf := oRem) hr0 (by pm_omega) horNe horBnd
            by_cases hrt0 : sd.rootKey.length = 0
            · ir_branch hbr; swap; · exfalso; simp [hrt0] at hbr
              have hk := hblk_root oLoc oRem r0; simp only [hrt0, ↓reduceIte] at hk ⊢
              refine hk.conseq ?_; dsimp only [SrcEarly]; simp only [hcR_ne, hrt0, ↓reduceIte, hp2, hs2]; sep_rw [hcp]; sep_perm
            · ir_branch hbr; · exfalso; exact hrt0 ((ofNat64_eq_zero_iff (by pm_omega)).mp hbr)
              have hk := hblk_root oLoc oRem r0; simp only [hrt0, ↓reduceIte] at hk
              refine hk.conseq ?_; dsimp only [SrcEarly]; simp only [hcR_ne, ↓reduceIte, hp2, hs2]; sep_rw [hcp]; sep_perm
          · exact ⟨sd.remoteIdentityPublic, rfl⟩
          · rw [ofNat64_toNat (by pm_omega)] at horBnd; exact memcpy_u8_pure hremMax horBnd (by pm_omega)
        · exact Or.inl ⟨pa1, sa1, rfl⟩
        · exact alloc_u8_pure_ir mallocPhysCost mallocSlotsCost (by pm_omega) hremMax (by rw [show vecU8ClonePhysCost sd.remoteIdentityPublic = mallocPhysCost sd.remoteIdentityPublic.length by simp [vecU8ClonePhysCost, hr0]] at hpre_le_p; dsimp only [pa1]; pm_omega) (by rw [show vecU8CloneSlotsCost sd.remoteIdentityPublic = mallocSlotsCost sd.remoteIdentityPublic.length by simp [vecU8CloneSlotsCost, hr0]] at hpre_le_s; dsimp only [sa1]; pm_omega)
      · exact rfl
  -- Entry (B0): clone localIdentityPublic
  ir_sep_apply (Entails.of_eq (split_uninit_ab0 (ab 0)))
  ir_enter; ir_steps
  by_cases hl0 : sd.localIdentityPublic.length = 0
  · ir_branch hbr; swap; · exfalso; simp [hl0] at hbr
    have hlnil : sd.localIdentityPublic = [] := List.eq_nil_of_length_eq_zero hl0
    have hp1 : pa1 = physAvail := by simp [pa1, vecU8ClonePhysCost, hl0]
    have hs1 : sa1 = slotsAvail := by simp [sa1, vecU8CloneSlotsCost, hl0]
    have hce : emp ⊢ ClonedVecParts m.Block 1#64 sd.localIdentityPublic := hlnil ▸ clonedVecParts_empty m.Block
    ir_enter; ir_steps; rw [show (BitVec.zeroExtend 64 1#32 : BitVec 64) = 1#64 from rfl]
    by_cases hr0 : sd.remoteIdentityPublic.length = 0
    · ir_branch hbr2; · exfalso; simp [hr0] at hbr2
      have hk := hblk_rem 1#64 sretPtr; simp only [hr0, hl0, ↓reduceIte] at hk ⊢
      refine hk.conseq ?_; dsimp only [AbUnused, AbRest0, SrcEarly, SrcMid, SrcLate]; rw [hp1, hs1, ← emp_sepConj (m.Heap physAvail slotsAvail)]; simp only [hl0, hr0]; sep_rw [hce]; sep_perm
    · ir_branch hbr2; swap; · exfalso; simp only [bne_eq_false_iff_eq] at hbr2; exact hr0 ((ofNat64_eq_zero_iff (by pm_omega)).mp (beq_iff_eq.mpr hbr2))
      have hk := hblk_rem 1#64 sretPtr; simp only [hr0, hl0, ↓reduceIte] at hk ⊢
      refine hk.conseq ?_; dsimp only [AbUnused, AbRest0, SrcEarly, SrcMid, SrcLate]; rw [hp1, hs1, ← emp_sepConj (m.Heap physAvail slotsAvail)]; simp only [hl0]; sep_rw [hce]; sep_perm
  · ir_branch hbr; · exfalso; exact hl0 ((ofNat64_eq_zero_iff (by pm_omega)).mp hbr)
    have hcL_ne : cL ≠ 0 := by pm_omega
    simp only [hcL_ne, ↓reduceIte]
    ir_enter; ir_steps; ir_call (abiCallSpec 0 0 rustNoAllocShimSpec)
    · ir_steps; ir_call (abiCallSpec 2 1 (unifiedRdlAllocSpec m.Heap m.Block MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost physAvail slotsAvail m.mallocStackNeed))
      · let oLoc := r0; ir_pure_left ⟨holNe, _, _, holBnd⟩; ir_steps; ir_branch hoom; · exfalso; simp only [beq_iff_eq] at hoom; exact holNe hoom
        ir_enter; ir_call (abiCallSpec 3 1 (memcpyUninitSpec dq sd.localIdentityPublic))
        · ir_pure_left _; rw [ofNat64_toNat (by pm_omega)] at holBnd ⊢; ir_steps
          have hp1 : pa1 = physAvail - mallocPhysCost sd.localIdentityPublic.length := by simp [pa1, vecU8ClonePhysCost, hl0]
          have hs1 : sa1 = slotsAvail - mallocSlotsCost sd.localIdentityPublic.length := by simp [sa1, vecU8CloneSlotsCost, hl0]
          have hcp := clonedVecParts_nonempty (block := m.Block) (outBuf := oLoc) hl0 (by pm_omega) holNe holBnd
          by_cases hr0 : sd.remoteIdentityPublic.length = 0
          · ir_branch hbr2; swap; · exfalso; simp [hr0] at hbr2
            have hk := hblk_rem oLoc r0; simp only [hr0, ↓reduceIte] at hk ⊢
            refine hk.conseq ?_; dsimp only [AbUnused, AbRest0, SrcEarly, SrcMid, SrcLate]; simp only [hcL_ne, hr0, ↓reduceIte, hp1, hs1]; sep_rw [hcp]; sep_perm
          · ir_branch hbr2; · exfalso; exact hr0 ((ofNat64_eq_zero_iff (by pm_omega)).mp hbr2)
            have hk := hblk_rem oLoc r0; simp only [hr0, ↓reduceIte] at hk
            refine hk.conseq ?_; dsimp only [AbUnused, AbRest0, SrcEarly, SrcMid, SrcLate]; simp only [hcL_ne, ↓reduceIte, hp1, hs1]; sep_rw [hcp]; sep_perm
        · exact ⟨sd.localIdentityPublic, rfl⟩
        · rw [ofNat64_toNat (by pm_omega)] at holBnd; exact memcpy_u8_pure hlocMax holBnd (by pm_omega)
      · exact Or.inl ⟨physAvail, slotsAvail, rfl⟩
      · exact alloc_u8_pure_ir mallocPhysCost mallocSlotsCost (by pm_omega) hlocMax (by rw [show vecU8ClonePhysCost sd.localIdentityPublic = mallocPhysCost sd.localIdentityPublic.length by simp [vecU8ClonePhysCost, hl0]] at hpre_le_p; pm_omega) (by rw [show vecU8CloneSlotsCost sd.localIdentityPublic = mallocSlotsCost sd.localIdentityPublic.length by simp [vecU8CloneSlotsCost, hl0]] at hpre_le_s; pm_omega)
    · exact rfl

private theorem optChainCost_std_phys (opt : Option ProtoChainData) :
    optChainCost protoChainClonePhysCost opt = optChainClonePhysCost opt := by
  cases opt <;> rfl
private theorem optChainCost_std_slots (opt : Option ProtoChainData) :
    optChainCost protoChainCloneSlotsCost opt = optChainCloneSlotsCost opt := by
  cases opt <;> rfl
private theorem vecChainCost_std_phys (chs : List ProtoChainData) :
    vecChainCost mallocPhysCost protoChainClonePhysCost chs = vecChainClonePhysCost chs := by
  by_cases h0 : chs.length = 0 <;> simp [vecChainCost, vecChainClonePhysCost, chainSliceCost_std_phys, h0]
private theorem vecChainCost_std_slots (chs : List ProtoChainData) :
    vecChainCost mallocSlotsCost protoChainCloneSlotsCost chs = vecChainCloneSlotsCost chs := by
  by_cases h0 : chs.length = 0 <;> simp [vecChainCost, vecChainCloneSlotsCost, chainSliceCost_std_slots, h0]

theorem session_structure_clone_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionSerializeCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr sessionStructureCloneAtom.id) ctx (sessionStructureCloneSpec m.Heap m.Block srcBlock sretPtr srcPtr dq sd physAvail slotsAvail m.mallocStackNeed) := by
  let pa3 := physAvail - vecU8ClonePhysCost sd.localIdentityPublic - vecU8ClonePhysCost sd.remoteIdentityPublic - vecU8ClonePhysCost sd.rootKey
  let sa3 := slotsAvail - vecU8CloneSlotsCost sd.localIdentityPublic - vecU8CloneSlotsCost sd.remoteIdentityPublic - vecU8CloneSlotsCost sd.rootKey
  let pa5 := pa3 - optChainClonePhysCost sd.senderChain - vecChainClonePhysCost sd.receiverChains
  let sa5 := sa3 - optChainCloneSlotsCost sd.senderChain - vecChainCloneSlotsCost sd.receiverChains
  exact session_structure_clone_gen_ok m srcBlock sretPtr srcPtr dq sd physAvail slotsAvail
    sessionStructureClonePhysCost sessionStructureCloneSlotsCost
    m.Heap mallocPhysCost mallocSlotsCost protoChainClonePhysCost protoChainCloneSlotsCost
    pa3 sa3 pa5 sa5 hpl (Entails.trans hctx protocolSessionSerializeCtx_to_core) hrt hm
    (fun pa sa => rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm)
    (fun sret src ch pa sa => proto_chain_clone_atom_ok m srcBlock sret src dq ch pa sa hpl hctx hrt hm)
    (by dsimp only [sessionStructureClonePhysCost]; pm_omega)
    (by dsimp only [sessionStructureCloneSlotsCost]; pm_omega)
    (fun h => by rw [optChainCost_std_phys, vecChainCost_std_phys]; dsimp only [pa3, sessionStructureClonePhysCost] at h ⊢; pm_omega)
    (fun h => by rw [optChainCost_std_slots, vecChainCost_std_slots]; dsimp only [sa3, sessionStructureCloneSlotsCost] at h ⊢; pm_omega)
    (fun h => by dsimp only [pa5, pa3, sessionStructureClonePhysCost] at h ⊢; pm_omega)
    (fun h => by dsimp only [sa5, sa3, sessionStructureCloneSlotsCost] at h ⊢; pm_omega)
    (fun h => by dsimp only [pa5, pa3, sessionStructureClonePhysCost] at h ⊢; pm_omega)
    (fun h => by dsimp only [sa5, sa3, sessionStructureCloneSlotsCost] at h ⊢; pm_omega)
    (fun _ _ => Entails.rfl)
    (fun _ _ => by rw [optChainCost_std_phys, vecChainCost_std_phys, optChainCost_std_slots, vecChainCost_std_slots]; exact Entails.rfl)

theorem session_structure_clone_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {sym : String}
    (m : MallocngIface onExit pl) (srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (physAvail slotsAvail : Nat) (hsym : pl.symAddr sym = pl.atomAddr sessionStructureCloneAtom.id)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionSerializeCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr sym) ctx (sessionStructureCloneSpec m.Heap m.Block srcBlock sretPtr srcPtr dq sd physAvail slotsAvail m.mallocStackNeed) := by
  rw [hsym]; exact session_structure_clone_atom_ok m srcBlock sretPtr srcPtr dq sd physAvail slotsAvail hpl hctx hrt hm

end LibsignalBinary.Proofs.Protocol.SessionClone
