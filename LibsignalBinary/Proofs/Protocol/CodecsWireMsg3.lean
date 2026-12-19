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
public import VerifiedLibraries.MuslRust
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.SignalMsgComputeMacDecomp
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Proofs.Protocol.CryptoHmac

/-!
# `SignalMessage::compute_mac` Top-Level Proof (`Protocol.CodecsWireMsg3`)

Defines `computeMacSpec` and proves the `0-sorry` layout-generic `AbiCallOk` contract
`compute_mac_atom_ok` for `P036` (`SignalMessage::compute_mac`) via `ProofLib.VDec`.
-/

set_option autoImplicit false
set_option linter.unusedTactic false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg3

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk CodeAtomLoaded bupd_mono
  ptsTo ptsToU8 ptsToU64 ptsToUninit ptsTo_append ptsTo_uninit_of_full sepConj_assoc
  pure_sepConj_intro_left pure_sepConj_elim_left)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec
  freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost freePhysRefund)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpyUninitSpec_frameX16
  memcpyUninitSpec_frameX30 memsetUninitSpec memsetUninitSpec_frameX16 memsetUninitSpec_frameX30)
open CryptoGames.HMAC (ShaState sha256IV toBEBytes chunks64 hmacSha256Trunc8 keyToBytes32)
open CryptoGames.LibsignalSession (ShaCompress PublicKey IdentityKey macIds computeMac)
open LibsignalBinary.Generated.Protocol (
  rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtom)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolCoreCtx
  ProtocolCryptoCtx ProtocolCodecsCtx sha256CompressSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (resultOkNeg2Word IdentityKeyAt)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (shaStateBytes sha256CompressBlocksCallSpec
  sha256CompressBlocksCallSpec_frameX16 sha256CompressBlocksCallSpec_frameX30)
open LibsignalBinary.Proofs.Protocol.CoreCurve (BoxSliceRegsOwn publicKeySerializeSpec
  publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30 public_key_serialize_sym_ok)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (hmacIpadBlock hmacOpadBlock
  shaStateBytes_length sha256With_length hmacWith_length hmacKeyPadded_length
  hmacIpadBlock_length hmacOpadBlock_length toBEBytes_8_length
  chunks64_append_of_dvd chunks64_exact_one sha256FinalizeState hmacFinalize_eq_hmacWith
  leBytes64_rev64_eq_toBEBytes_8 bitlen_orr_eq eor63_of_lt64 drop_step16 bytes144_chunks9
  shaStateBytes_rev32_pair_eq simdRev32_128 hmacSha256Bytes hmacSha256Bytes_length
  HmacSha256At HmacSha256Own hmacNewFromSliceSpec hmacNewFromSliceSpec_frameX16
  hmacNewFromSliceSpec_frameX30 ptsTo_demote_eq ptsTo_merge_at demote_63_plus_zero1
  split_byte48_zero8 bv_lsr6_eq bv_and_mod64_eq bv_and_align64_eq)
open scoped LibsignalBinary.Proofs.Protocol.CryptoHmacInit
open LibsignalBinary.Proofs.Protocol.CryptoHmac (hmac_new_from_slice_atom_ok
  hmacBytes_split_nil merge_hmac_parts7 ptsTo_split_64mul demote_take_at)
open GeneratedLean.VDec.SignalMsgComputeMacDecomp (
  signalMsgComputeMacHints signalMsgComputeMacIR signalMsgComputeMacMachCFG
  signalMsgComputeMac_all64 signalMsgComputeMac_decompiled
  signalMsgComputeMac_ir_0 signalMsgComputeMac_ir_1 signalMsgComputeMac_ir_2
  signalMsgComputeMac_ir_3 signalMsgComputeMac_ir_11 signalMsgComputeMac_ir_12
  signalMsgComputeMac_ir_15 signalMsgComputeMac_ir_16 signalMsgComputeMac_ir_17
  signalMsgComputeMac_ir_18 signalMsgComputeMac_ir_20 signalMsgComputeMac_ir_21
  signalMsgComputeMac_ir_22 signalMsgComputeMac_ir_23 signalMsgComputeMac_ir_24
  signalMsgComputeMac_ir_25 signalMsgComputeMac_ir_26 signalMsgComputeMac_ir_27
  signalMsgComputeMac_ir_28 signalMsgComputeMac_ir_29 signalMsgComputeMac_ir_30)
open VDec.IR (IRReaches)

attribute [local simp]
  freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memsetUninitSpec_frameX16 memsetUninitSpec_frameX30
  sha256CompressBlocksCallSpec_frameX16 sha256CompressBlocksCallSpec_frameX30
  hmacNewFromSliceSpec_frameX16 hmacNewFromSliceSpec_frameX30
  publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30
  shaStateBytes_length sha256With_length hmacWith_length hmacKeyPadded_length
  hmacIpadBlock_length hmacOpadBlock_length toBEBytes_8_length

/-! ## 1. `computeMacSpec` Public Interface -/

abbrev computeMacAtom :=
  rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtom

@[expose] def computeMacPhysAfter (physAvail : Nat) : Nat :=
  physAvail - mallocPhysCost 33 + freePhysRefund 33 - mallocPhysCost 33 + freePhysRefund 33

@[expose] def computeMacSlotsAfter (slotsAvail : Nat) : Nat :=
  slotsAvail - 2 * mallocSlotsCost 33

/-- `AbiSpec` for `P036` `SignalMessage::compute_mac`. -/
@[expose] def computeMacSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (sretPtr senderIkPtr receiverIkPtr macKeyPtr msgPtr : BitVec 64)
    (dqS dqR dqKey dqMsg : Dfrac)
    (senderIk receiverIk : IdentityKey) (macKey : BitVec 256) (msg : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 496 + Nat.max 4640 (Nat.max (32 + m.mallocStackNeed) m.freeStackNeed)
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = senderIkPtr ∧ rb.x2 = receiverIkPtr ∧
      rb.x3 = macKeyPtr ∧ rb.x4 = 32#64 ∧
      rb.x5 = msgPtr ∧ rb.x6 = BitVec.ofNat 64 msg.length ∧
      sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ macKeyPtr.toNat + 32 ≤ 2 ^ 64 ∧
      msgPtr.toNat + msg.length ≤ 2 ^ 64 ∧ msg.length < 2 ^ 58 ∧
      2 * mallocPhysCost 33 ≤ physAvail ∧ 2 * mallocSlotsCost 33 ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗
    IdentityKeyAt senderIkPtr dqS senderIk ∗
    IdentityKeyAt receiverIkPtr dqR receiverIk ∗
    ptsTo macKeyPtr dqKey (keyToBytes32 macKey) ∗
    ptsTo msgPtr dqMsg msg ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    IdentityKeyAt senderIkPtr dqS senderIk ∗
    IdentityKeyAt receiverIkPtr dqR receiverIk ∗
    ptsTo macKeyPtr dqKey (keyToBytes32 macKey) ∗
    ptsTo msgPtr dqMsg msg ∗
    ptsToU64 sretPtr .full resultOkNeg2Word ∗
    ptsTo (sretPtr + 8#64) .full (computeMac F senderIk receiverIk macKey msg) ∗
    ptsToUninit (sretPtr + 16#64) 32 ∗
    m.Heap (computeMacPhysAfter physAvail) (computeMacSlotsAfter slotsAvail)

@[simp] theorem computeMacSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (sretPtr senderIkPtr receiverIkPtr macKeyPtr msgPtr : BitVec 64)
    (dqS dqR dqKey dqMsg : Dfrac)
    (senderIk receiverIk : IdentityKey) (macKey : BitVec 256) (msg : List (BitVec 8)) (pa sa : Nat) :
    (computeMacSpec F m sretPtr senderIkPtr receiverIkPtr macKeyPtr msgPtr
      dqS dqR dqKey dqMsg senderIk receiverIk macKey msg pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem computeMacSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (sretPtr senderIkPtr receiverIkPtr macKeyPtr msgPtr : BitVec 64)
    (dqS dqR dqKey dqMsg : Dfrac)
    (senderIk receiverIk : IdentityKey) (macKey : BitVec 256) (msg : List (BitVec 8)) (pa sa : Nat) :
    (computeMacSpec F m sretPtr senderIkPtr receiverIkPtr macKeyPtr msgPtr
      dqS dqR dqKey dqMsg senderIk receiverIk macKey msg pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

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
    let lim := min t1aSorted.size 10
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

/-! ## 2. Pure & Separation-Logic Byte Helpers -/

local macro "ir_blk" b:term : tactic => `(tactic| (
  refine IRReaches.step rfl ?_
  dsimp only [VDec.IR.wpBlock, $b:term]
  ir_steps))

private theorem ab_off_facts {a : BitVec 64} (h16 : a.toNat % 16 = 0) (hb : a.toNat + 400 ≤ USER_VA_LIMIT)
    (off sz : Nat) (hsz : off + sz ≤ 400) :
    (a + BitVec.ofNat 64 off).toNat = a.toNat + off ∧
      (a + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 ∧
      (off % 4 = 0 → (a + BitVec.ofNat 64 off).toNat % 4 = 0) := by
  have hva : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hadd : (a + BitVec.ofNat 64 off).toNat = a.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by pm_omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by pm_omega)]
  exact ⟨hadd, by pm_omega, fun h4 => by rw [hadd]; pm_omega⟩

private theorem merge_bytes144_9 (base : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 144) :
    (ptsTo base .full (leBytes128 (word128OfBytesLE bs 0)) ∗
      ptsTo (base + 16#64) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
      ptsTo (base + 16#64 + 16#64) .full (leBytes128 (word128OfBytesLE bs 32)) ∗
      ptsTo (base + 48#64) .full (leBytes128 (word128OfBytesLE bs 48)) ∗
      ptsTo (base + 48#64 + 16#64) .full (leBytes128 (word128OfBytesLE bs 64)) ∗
      ptsTo (base + 80#64) .full (leBytes128 (word128OfBytesLE bs 80)) ∗
      ptsTo (base + 96#64) .full (leBytes128 (word128OfBytesLE bs 96)) ∗
      ptsTo (base + 96#64 + 16#64) .full (leBytes128 (word128OfBytesLE bs 112)) ∗
      ptsTo (base + 128#64) .full (leBytes128 (word128OfBytesLE bs 128))) =
    ptsTo base .full bs := by
  have h16 : ∀ k, (leBytes128 (word128OfBytesLE bs k)).length = 16 := fun _ => AtomSep.Pure.leBytes128_length _
  rw [show base + 16#64 + 16#64 = base + 32#64 by fast_bv,
      show base + 48#64 + 16#64 = base + 64#64 by fast_bv,
      show base + 96#64 + 16#64 = base + 112#64 by fast_bv]
  repeat (rw [← sepConj_assoc])
  rw [ptsTo_merge_at base .full _ _ 16 (h16 0) (by simp [h16]),
      ptsTo_merge_at base .full _ _ 32 (by simp [h16]) (by simp [h16]),
      ptsTo_merge_at base .full _ _ 48 (by simp [h16]) (by simp [h16]),
      ptsTo_merge_at base .full _ _ 64 (by simp [h16]) (by simp [h16]),
      ptsTo_merge_at base .full _ _ 80 (by simp [h16]) (by simp [h16]),
      ptsTo_merge_at base .full _ _ 96 (by simp [h16]) (by simp [h16]),
      ptsTo_merge_at base .full _ _ 112 (by simp [h16]) (by simp [h16]),
      ptsTo_merge_at base .full _ _ 128 (by simp [h16]) (by simp [h16])]
  conv_rhs => rw [bytes144_chunks9 bs hlen]

private theorem demote_pad1_at (base : BitVec 64) (pad : List (BitVec 8)) (pos : Nat)
    (hpos64 : pos < 64) (hpad : pad.length = 63 - pos) (hnw : base.toNat + 64 ≤ 2 ^ 64) :
    ptsTo (base + BitVec.ofNat 64 pos) .full (pad ++ [BitVec.ofNat 8 pos]) ⊢
      |==> (ptsToUninit (base + BitVec.ofNat 64 pos) 1 ∗
        ptsToUninit (base + BitVec.ofNat 64 (pos + 1)) (63 - pos)) := by
  refine Entails.trans (ptsTo_uninit_of_full _ _) (bupd_mono (Entails.of_eq ?_))
  have hpos : (base + BitVec.ofNat 64 pos).toNat = base.toNat + pos := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by pm_omega : pos < 2 ^ 64), Nat.mod_eq_of_lt (by pm_omega)]
  rw [List.length_append, hpad, List.length_singleton, show (63 - pos) + 1 = 1 + (63 - pos) by pm_omega,
      ← AtomSep.atomAddr_add_off_add base pos 1, ← AtomSep.ptsToUninit_merge_step (by pm_omega)]

private theorem merge_rem_pad80_at (base aPos aPos1 : BitVec 64) (rem : List (BitVec 8)) (pos : Nat)
    (haPos : aPos = base + BitVec.ofNat 64 pos) (haPos1 : aPos1 = base + BitVec.ofNat 64 (pos + 1))
    (hrem : rem.length = pos) (hpos : pos < 64) :
    (ptsTo base .full rem ∗ ptsTo aPos .full [0x80#8] ∗
      ptsTo aPos1 .full (List.replicate (63 - pos) 0#8)) =
    ptsTo base .full (rem ++ [0x80#8] ++ List.replicate (63 - pos) 0#8) := by
  rw [haPos, haPos1, List.append_assoc, ptsTo_append (by simp [hrem]; pm_omega), hrem,
      ptsTo_append (by simp; pm_omega), List.length_singleton, AtomSep.atomAddr_add_off_add base pos 1]

private theorem bytes96_chunks6 (bs : List (BitVec 8)) (h : bs.length = 96) :
    bs = leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) ++
      leBytes128 (word128OfBytesLE bs 32) ++ leBytes128 (word128OfBytesLE bs 48) ++
      leBytes128 (word128OfBytesLE bs 64) ++ leBytes128 (word128OfBytesLE bs 80) := by
  conv_lhs => rw [show bs = bs.drop 0 from rfl, drop_step16 (by pm_omega), drop_step16 (by pm_omega),
    drop_step16 (by pm_omega), drop_step16 (by pm_omega), drop_step16 (by pm_omega), drop_step16 (by pm_omega)]
  simp [List.drop_eq_nil_of_le (by pm_omega : bs.length ≤ 96), List.append_assoc]

private theorem chunk48_b96_eq (b63 st32 : List (BitVec 8)) (p : BitVec 8)
    (hb : b63.length = 63) (hst : st32.length = 32) :
    leBytes128 (word128OfBytesLE ((b63 ++ [p]) ++ st32) 48) = b63.drop 48 ++ [p] := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hb, hst]),
      List.drop_append_of_le_length (by simp [hb]), List.drop_append_of_le_length (by pm_omega),
      List.take_append_of_le_length (by simp [hb]), List.take_of_length_le (by simp [hb])]

private theorem reasm_prefix96_at (p0 p48 p63 p64 : BitVec 64)
    (rem pad stBytes bs : List (BitVec 8)) (pos : Nat)
    (hp48 : p48 = p0 + 48#64) (hp63 : p63 = p0 + 63#64) (hp64 : p64 = p0 + 64#64)
    (hpos : pos < 64) (hrem : rem.length = pos) (hpad : pad.length = 63 - pos) (hst : stBytes.length = 32)
    (htake96 : bs.take 96 = ((rem ++ pad) ++ [BitVec.ofNat 8 pos]) ++ stBytes)
    (hbs96 : 96 ≤ bs.length) (hbsLt : bs.length ≤ 2 ^ 64) :
    (ptsTo p0 .full ((leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16)) ++
        leBytes128 (word128OfBytesLE bs 32)) ∗
      ptsTo p48 .full ((rem ++ pad).drop 48) ∗ ptsToU8 p63 .full (BitVec.ofNat 8 pos) ∗
      ptsTo p64 .full (leBytes128 (word128OfBytesLE bs 64) ++ leBytes128 (word128OfBytesLE bs 80))) =
    (ptsTo p0 .full rem ∗ ptsTo (p0 + BitVec.ofNat 64 pos) .full (pad ++ [BitVec.ofNat 8 pos]) ∗
      ptsTo p64 .full stBytes) := by
  unfold ptsToU8
  set b63 := rem ++ pad; have hb63 : b63.length = 63 := by simp [b63, hrem, hpad]; pm_omega
  set h96 := (b63 ++ [BitVec.ofNat 8 pos]) ++ stBytes; have hh96 : h96.length = 96 := by simp [h96, hb63, hst]
  have hwk : ∀ k, k + 16 ≤ 96 → word128OfBytesLE bs k = word128OfBytesLE h96 k := fun k hk => by
    rw [← AtomSep.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE bs k),
        AtomSep.Pure.leBytes128_word128OfBytesLE (by pm_omega),
        ← AtomSep.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE h96 k),
        AtomSep.Pure.leBytes128_word128OfBytesLE (by pm_omega),
        ← List.take_append_drop 96 bs,
        List.drop_append_of_le_length (by rw [List.length_take_of_le hbs96]; pm_omega),
        List.take_append_of_le_length (by rw [List.length_drop, List.length_take_of_le hbs96]; pm_omega),
        htake96]
  rw [hp48, hp63, hp64,
      ← sepConj_assoc, ptsTo_merge_at p0 .full _ _ 48 (by simp [AtomSep.Pure.leBytes128_length]) (by simp [hb63]),
      ← sepConj_assoc, ptsTo_merge_at p0 .full _ _ 63 (by simp [AtomSep.Pure.leBytes128_length, hb63]) (by simp),
      ptsTo_merge_at p0 .full _ _ 64 (by simp [AtomSep.Pure.leBytes128_length, hb63]) (by simp [AtomSep.Pure.leBytes128_length])]
  have heq : ((((leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16)) ++
      leBytes128 (word128OfBytesLE bs 32)) ++ b63.drop 48) ++ [BitVec.ofNat 8 pos]) ++
      (leBytes128 (word128OfBytesLE bs 64) ++ leBytes128 (word128OfBytesLE bs 80)) = h96 := by
    have hc48 : b63.drop 48 ++ [BitVec.ofNat 8 pos] = leBytes128 (word128OfBytesLE h96 48) :=
      (chunk48_b96_eq b63 stBytes (BitVec.ofNat 8 pos) hb63 hst).symm
    rw [List.append_assoc (((leBytes128 _ ++ _) ++ _)), hc48,
        hwk 0 (by pm_omega), hwk 16 (by pm_omega), hwk 32 (by pm_omega), hwk 64 (by pm_omega), hwk 80 (by pm_omega)]
    conv_rhs => rw [bytes96_chunks6 h96 hh96]
    simp only [List.append_assoc]
  rw [heq]; dsimp only [h96, b63]
  rw [List.append_assoc rem pad, List.append_assoc rem,
      ptsTo_append (by simp [hrem, hpad, hst]; pm_omega), hrem,
      ptsTo_append (by simp [hpad, hst]; pm_omega),
      show (pad ++ [BitVec.ofNat 8 pos]).length = 64 - pos by simp [hpad]; pm_omega,
      BitVec.add_assoc p0, ← BitVec.ofNat_add, show pos + (64 - pos) = 64 by pm_omega]

private theorem split_hmac_tail48_at (F : ShaCompress) (p240 p248 p272 p280 : BitVec 64)
    (key data pad1 : List (BitVec 8))
    (hp248 : p248 = p240 + 8#64) (hp272 : p272 = p240 + 32#64) (hp280 : p280 = p240 + 40#64)
    (hpad1 : pad1.length = 63 - data.length % 64) :
    let bs := hmacSha256Bytes F key data pad1
    (ptsTo p240 .full (leBytes128 (word128OfBytesLE bs 96) ++ leBytes128 (word128OfBytesLE bs 112)) ∗
      ptsTo p272 .full (leBytes128 (word128OfBytesLE bs 128))) =
    (ptsToU64 p240 .full (BitVec.ofNat 64 (1 + data.length / 64)) ∗
      ptsTo p248 .full (shaStateBytes (F sha256IV (hmacOpadBlock F key))) ∗
      ptsToU64 p280 .full 1#64) := by
  dsimp only; unfold ptsToU64; set bs := hmacSha256Bytes F key data pad1
  have h144 : bs.length = 144 := hmacSha256Bytes_length F key data pad1 hpad1
  rw [hp272, ptsTo_merge_at p240 .full _ _ 32 (by simp [AtomSep.Pure.leBytes128_length]) (by simp [AtomSep.Pure.leBytes128_length])]
  have hd96 : (leBytes128 (word128OfBytesLE bs 96) ++ leBytes128 (word128OfBytesLE bs 112)) ++
      leBytes128 (word128OfBytesLE bs 128) = bs.drop 96 := by
    symm; conv_lhs => rw [drop_step16 (by pm_omega), drop_step16 (by pm_omega), drop_step16 (by pm_omega)]
    simp [List.drop_eq_nil_of_le (by pm_omega : bs.length ≤ 144), List.append_assoc]
  set h96 := data.drop (64 * (data.length / 64)) ++ pad1 ++ [BitVec.ofNat 8 (data.length % 64)] ++
    shaStateBytes ((chunks64 (data.take (64 * (data.length / 64)))).foldl F (F sha256IV (hmacIpadBlock F key)))
  have hh96 : h96.length = 96 := by simp [h96, List.length_drop, hpad1]; pm_omega
  have hbs_eq : bs = h96 ++ (leBytes64 (BitVec.ofNat 64 (1 + data.length / 64)) ++
      shaStateBytes (F sha256IV (hmacOpadBlock F key)) ++ leBytes64 1#64) := by
    unfold bs hmacSha256Bytes; simp [h96, List.append_assoc]
  rw [hd96, hbs_eq, List.drop_append_of_le_length (by pm_omega), List.drop_eq_nil_of_le (by pm_omega),
      List.nil_append, List.append_assoc,
      ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]), AtomSep.Pure.leBytes64_length,
      ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]), shaStateBytes_length,
      AtomSep.atomAddr_add_off_add p240 8 32, ← hp248, ← hp280]

private theorem outerSt_word64_trunc8 (outerSt : ShaState) :
    let w64 := word64OfBytesLE (shaStateBytes outerSt) 0
    leBytes64 (rev64 (((w64 >>> 32).truncate 32).zeroExtend 64 ||| ((w64.truncate 32).zeroExtend 64 <<< 32))) =
      (outerSt.toList.flatMap (toBEBytes 4)).take 8 := by
  rcases outerSt with ⟨l, hl⟩
  rcases l with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at hl)
  simp only [shaStateBytes, List.Vector.toList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  set rest := leBytes32 u2 ++ (leBytes32 u3 ++ (leBytes32 u4 ++ (leBytes32 u5 ++ (leBytes32 u6 ++ leBytes32 u7))))
  have hrest : rest.length = 24 := by simp [rest, AtomSep.Pure.leBytes32_length]
  have hw64 : word64OfBytesLE (leBytes32 u0 ++ (leBytes32 u1 ++ rest)) 0 =
      u0.zeroExtend 64 ||| (u1.zeroExtend 64 <<< 32) := by
    have h8 : (leBytes32 u0 ++ leBytes32 u1).length = 8 := by simp [AtomSep.Pure.leBytes32_length]
    have hle : leBytes64 (u0.zeroExtend 64 ||| (u1.zeroExtend 64 <<< 32)) = leBytes32 u0 ++ leBytes32 u1 := by
      simp only [leBytes64, leBytes32, List.cons_append, List.nil_append]
      repeat (apply congrArg₂ List.cons (by bv_solve))
      rfl
    rw [← AtomSep.Pure.word64OfBytesLE_leBytes64 (word64OfBytesLE _ 0),
        AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [AtomSep.Pure.leBytes32_length, hrest]),
        List.drop_zero, ← List.append_assoc,
        List.take_append_of_le_length (by pm_omega), List.take_of_length_le (by pm_omega),
        ← hle, AtomSep.Pure.word64OfBytesLE_leBytes64]
  rw [hw64, show (u0.zeroExtend 64 ||| (u1.zeroExtend 64 <<< 32)).truncate 32 = u0 by bv_solve,
      show ((u0.zeroExtend 64 ||| (u1.zeroExtend 64 <<< 32)) >>> 32).truncate 32 = u1 by bv_solve,
      leBytes64_rev64_eq_toBEBytes_8]
  simp only [toBEBytes]
  repeat (apply congrArg₂ List.cons (by bv_solve))
  rfl

private theorem merge_pairQ_32 (p : BitVec 64) (bs32 : List (BitVec 8)) (h32 : bs32.length = 32) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE (bs32.take 16) 0)) ∗
     ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE (bs32.drop 16) 0))) =
    ptsTo p .full bs32 := by
  have h1 : leBytes128 (word128OfBytesLE (bs32.take 16) 0) = bs32.take 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [h32]), List.drop_zero, List.take_take]; rfl
  have h2 : leBytes128 (word128OfBytesLE (bs32.drop 16) 0) = bs32.drop 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [h32]), List.drop_zero,
        List.take_of_length_le (by simp [h32])]
  rw [h1, h2, ptsTo_merge_at p .full _ _ 16 (by simp [h32]) (by simp [h32]), List.take_append_drop]

private theorem ids66_msg_drop {ids66 msg : List (BitVec 8)} (hids66 : ids66.length = 66) (q : Nat) :
    (ids66 ++ msg).drop (64 * (2 + q)) = (msg.drop 62).drop (64 * q) := by
  rw [show 64 * (2 + q) = 66 + (62 + 64 * q) by pm_omega,
      List.drop_append, List.drop_of_length_le (l := ids66) (by pm_omega), List.nil_append,
      hids66, show 66 + (62 + 64 * q) - 66 = 62 + 64 * q by pm_omega, ← List.drop_drop]

private theorem ids66_msg_chunks64_take {ids66 msg : List (BitVec 8)}
    (hids66 : ids66.length = 66) (hge62 : 62 ≤ msg.length) (q : Nat) :
    chunks64 ((ids66 ++ msg).take (64 * (2 + q))) =
      [ids66.take 64, ids66.drop 64 ++ msg.take 62] ++ chunks64 ((msg.drop 62).take (64 * q)) := by
  set blk1 := ids66.drop 64 ++ msg.take 62
  have hblk1_64 : blk1.length = 64 := by simp [blk1, hids66, List.length_take_of_le hge62]
  have ht : (ids66 ++ msg).take (64 * (2 + q)) =
      ids66.take 64 ++ blk1 ++ (msg.drop 62).take (64 * q) := by
    rw [show 64 * (2 + q) = 66 + (62 + 64 * q) by pm_omega,
        List.take_append, List.take_of_length_le (l := ids66) (by pm_omega), hids66,
        show 66 + (62 + 64 * q) - 66 = 62 + 64 * q by pm_omega]
    conv_lhs => enter [2]; rw [← List.take_append_drop 62 msg,
      List.take_append,
      List.take_of_length_le (l := msg.take 62) (by rw [List.length_take_of_le hge62]; pm_omega),
      List.length_take_of_le hge62, show 62 + 64 * q - 62 = 64 * q by pm_omega]
    conv_lhs => enter [1]; rw [← List.take_append_drop 64 ids66]
    simp only [blk1, List.append_assoc]
  rw [ht, List.append_assoc (ids66.take 64),
      chunks64_append_of_dvd (ids66.take 64) _ (by simp [hids66]),
      chunks64_exact_one (ids66.take 64) (by simp [hids66]),
      chunks64_append_of_dvd blk1 _ (by rw [hblk1_64]),
      chunks64_exact_one blk1 hblk1_64]
  simp only [List.nil_append, List.cons_append]

private theorem hmacSha256Bytes_lt62 (F : ShaCompress) (key ids66 msg pad61 : List (BitVec 8))
    (hids66 : ids66.length = 66) (hlt62 : msg.length < 62) :
    ids66.drop 64 ++ msg ++ pad61.drop msg.length ++ [BitVec.ofNat 8 (2 + msg.length)] ++
      shaStateBytes ((chunks64 (ids66.take 64)).foldl F (F sha256IV (hmacIpadBlock F key))) ++
      leBytes64 2#64 ++ shaStateBytes (F sha256IV (hmacOpadBlock F key)) ++ leBytes64 1#64 =
    hmacSha256Bytes F key (ids66 ++ msg) (pad61.drop msg.length) := by
  have htot_div : (ids66 ++ msg).length / 64 = 1 := by simp [hids66]; pm_omega
  have htot_mod : (ids66 ++ msg).length % 64 = 2 + msg.length := by simp [hids66]; pm_omega
  unfold hmacSha256Bytes; simp only [htot_div, htot_mod]
  rw [show 64 * 1 = 64 from rfl, show BitVec.ofNat 64 (1 + 1) = 2#64 from rfl,
      List.take_append_of_le_length (by pm_omega), List.drop_append_of_le_length (by pm_omega)]

private theorem hmacSha256Bytes_ge62 (F : ShaCompress) (key ids66 msg padRem : List (BitVec 8))
    (hids66 : ids66.length = 66) (hge62 : 62 ≤ msg.length) :
    let tail := msg.drop 62; let q := tail.length / 64; let r := tail.length % 64
    let blk1 := ids66.drop 64 ++ msg.take 62
    tail.drop (64 * q) ++ padRem ++ [BitVec.ofNat 8 r] ++
      shaStateBytes ((chunks64 (tail.take (64 * q))).foldl F
        (F ((chunks64 (ids66.take 64)).foldl F (F sha256IV (hmacIpadBlock F key))) blk1)) ++
      leBytes64 (3#64 + BitVec.ofNat 64 q) ++
      shaStateBytes (F sha256IV (hmacOpadBlock F key)) ++ leBytes64 1#64 =
    hmacSha256Bytes F key (ids66 ++ msg) padRem := by
  dsimp only; set tail := msg.drop 62; set q := tail.length / 64; set r := tail.length % 64
  have htailLen : tail.length = msg.length - 62 := List.length_drop
  have htot_div : (ids66 ++ msg).length / 64 = 2 + q := by simp [hids66, q, htailLen]; pm_omega
  have htot_mod : (ids66 ++ msg).length % 64 = r := by simp [hids66, r, htailLen]; pm_omega
  have h3q : (3#64 + BitVec.ofNat 64 q) = BitVec.ofNat 64 (1 + (2 + q)) := by
    rw [show 1 + (2 + q) = 3 + q by pm_omega, BitVec.ofNat_add]
  unfold hmacSha256Bytes; simp only [htot_div, htot_mod]
  rw [ids66_msg_drop hids66 q, ids66_msg_chunks64_take hids66 hge62 q, h3q,
      chunks64_exact_one (ids66.take 64) (by simp [hids66])]; rfl

/-! ## 3. VDec `CalleeEnv` & Finalize Tail (`b27..b30`) -/

private def cmCallees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) : VDec.IR.CalleeEnv :=
  VDec.Lift.calleeEnvOfList pl signalMsgComputeMacMachCFG.symSigs [
    fun spec => ∃ ptr pa sa, spec = VDec.Lift.abiCallSpec 3 0 (freeBlockBudgetSpec m.Heap m.Block ptr 33 pa sa m.freeStackNeed),
    fun spec => ∃ pkPtr dqPk pk pa sa, spec = VDec.Lift.abiCallSpec 1 2 (publicKeySerializeSpec m pkPtr dqPk pk pa sa),
    fun spec => ∃ pa sa stPtr blkPtr dqBlk st n bs,
        spec = VDec.Lift.abiCallSpec 3 1 (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs),
    fun spec => ∃ dq srcBs, spec = VDec.Lift.abiCallSpec 3 1 (memcpyUninitSpec dq srcBs),
    fun spec => spec = VDec.Lift.abiCallSpec 3 1 memsetUninitSpec,
    fun spec => ∃ pa sa outPtr keyPtr dqKey key,
        spec = VDec.Lift.abiCallSpec 3 1 (hmacNewFromSliceSpec F (m.Heap pa sa) outPtr keyPtr dqKey key)
  ]

private theorem cm_callees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsha256 : ∀ pa sa stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    VDec.Lift.CalleeAbiEnv onExit computeMacAtom pl ctx
      (Nat.max 4640 (Nat.max (32 + m.mallocStackNeed) m.freeStackNeed))
      signalMsgComputeMacMachCFG.symSigs (cmCallees F m) signalMsgComputeMacMachCFG.sretSyms := by
  refine VDec.Lift.calleeAbiEnv_ofList fun i _ h => ?_
  match i with
  | 0 => cases h; exact VDec.Lift.calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers computeMacAtom.id r.offset) fun _ ⟨ptr, pa, sa, hs⟩ =>
      ⟨freeBlockBudgetSpec m.Heap m.Block ptr 33 pa sa m.freeStackNeed, hs, {},
        by dsimp [freeBlockBudgetSpec]; exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _),
        rt.rust_dealloc_block_ok m ptr 33 pa sa hrt hm⟩
  | 1 => cases h; exact VDec.Lift.calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers computeMacAtom.id r.offset) fun _ ⟨pkPtr, dqPk, pk, pa, sa, hs⟩ =>
      ⟨publicKeySerializeSpec m pkPtr dqPk pk pa sa, hs, {},
        by dsimp [publicKeySerializeSpec]; exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
        public_key_serialize_sym_ok m pkPtr dqPk pk pa sa hpl rt hcore hrt hm⟩
  | 2 => cases h; exact VDec.Lift.calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers computeMacAtom.id r.offset) fun _ ⟨pa, sa, stPtr, blkPtr, dqBlk, st, n, bs, hs⟩ =>
      ⟨sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs, hs, {},
        by dsimp [sha256CompressBlocksCallSpec]; exact Nat.le_trans (by decide : 4096 ≤ 4640) (Nat.le_max_left _ _),
        hsha256 pa sa stPtr blkPtr dqBlk st n bs⟩
  | 3 => cases h; exact VDec.Lift.calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers computeMacAtom.id r.offset) fun _ ⟨dq, srcBs, hs⟩ =>
      ⟨memcpyUninitSpec dq srcBs, hs, {}, by dsimp [memcpyUninitSpec]; exact Nat.zero_le _, hmemcpy dq srcBs⟩
  | 4 => cases h; exact VDec.Lift.calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers computeMacAtom.id r.offset) fun _ hs =>
      ⟨memsetUninitSpec, hs, {}, by dsimp [memsetUninitSpec]; exact Nat.zero_le _, hmemset⟩
  | 5 => cases h; exact VDec.Lift.calleeEntryOk_abi_atom rfl (fun r _ _ _ => hpl.no_veneers computeMacAtom.id r.offset) fun _ ⟨pa, sa, outPtr, keyPtr, dqKey, key, hs⟩ =>
      ⟨hmacNewFromSliceSpec F (m.Heap pa sa) outPtr keyPtr dqKey key, hs, {},
        by dsimp [hmacNewFromSliceSpec]; exact Nat.le_max_left _ _,
        hmac_new_from_slice_atom_ok F (m.Heap pa sa) outPtr keyPtr dqKey key
          hcrypto hpl.no_veneers (hsha256 pa sa) hmemcpy hmemset⟩
  | _ + 6 => cases h

set_option maxHeartbeats 800000 in
/-- `b27..b30`: inline `Hmac<Sha256>::finalize_fixed` + 8-byte MAC truncation into `sretPtr`. -/
private theorem cm_finalize_b27 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (ab : VDec.IR.AllocaId → BitVec 64)
    (sretPtr : BitVec 64) (key data pad : List (BitVec 8)) (pa sa : Nat) (R : SepProp)
    (hab16 : (ab 0).toNat % 16 = 0) (habBnd : (ab 0).toNat + 400 ≤ USER_VA_LIMIT)
    (hpad : pad.length = 63 - data.length % 64) (hdataLt : data.length < 2 ^ 59) :
    IRReaches signalMsgComputeMacIR (cmCallees F m) ab
      (fun rv => ⌜∃ r0, rv = [.i64 r0]⌝ ∗ R ∗
        ptsToU64 sretPtr .full resultOkNeg2Word ∗
        ptsTo (sretPtr + 8#64) .full (hmacSha256Trunc8 F key data) ∗
        ptsToUninit (sretPtr + 16#64) 32 ∗
        m.Heap pa sa ∗ VDec.IR.allocasUninit ab signalMsgComputeMacIR.allocas 0)
      27 [.i64 sretPtr]
      (R ∗ ptsToUninit sretPtr 48 ∗
        ptsTo (ab 0) .full (hmacSha256Bytes F key data pad) ∗
        ptsToUninit (ab 0 + 144#64) 256 ∗ m.Heap pa sa)
      (tailPost := fun _ => ⌜False⌝) := by
  let sp := ab 0
  set pos := data.length % 64
  set nblk := data.length / 64
  set rem := data.drop (64 * nblk)
  set inner0 := (chunks64 (data.take (64 * nblk))).foldl F (F sha256IV (hmacIpadBlock F key))
  set opadSt := F sha256IV (hmacOpadBlock F key)
  set innerSt := sha256FinalizeState F (64 + data.length) rem inner0
  set outerBlk := innerSt.toList.flatMap (toBEBytes 4) ++ [0x80#8] ++ List.replicate 23 0#8 ++ toBEBytes 8 768#64
  set outerSt := F opadSt outerBlk
  have hpos64 : pos < 64 := Nat.mod_lt _ (by decide)
  have hremLen : rem.length = pos := by simp [rem, pos, nblk]; pm_omega
  have hbs144 : (hmacSha256Bytes F key data pad).length = 144 := hmacSha256Bytes_length F key data pad hpad
  have houter64 : outerBlk.length = 64 := by
    have hi32 : (innerSt.toList.flatMap (toBEBytes 4)).length = 32 := by
      rw [← shaStateBytes_rev32_pair_eq]; simp [AtomSep.Pure.leBytes128_length]
    simp [outerBlk, hi32]
  have h0_nw : sp.toNat + 400 ≤ 2 ^ 64 := by
    have := (ab_off_facts hab16 habBnd 0 400 (by pm_omega)).2.1; simpa using this
  have h144_f := ab_off_facts hab16 habBnd 144 256 (by pm_omega)
  have h208_f := ab_off_facts hab16 habBnd 208 32 (by pm_omega)
  have h248_f := ab_off_facts hab16 habBnd 248 32 (by pm_omega)
  have h304_f := ab_off_facts hab16 habBnd 304 64 (by pm_omega)
  -- Shared `b29` continuation (takes the final 64-byte inner block at `sp + 144` and `innerCur` at `sp + 208`)
  have hb29 : ∀ (innerCur : ShaState) (blkIn : List (BitVec 8)),
      blkIn.length = 56 →
      F innerCur (blkIn ++ toBEBytes 8 (BitVec.ofNat 64 ((1 + nblk) * 512 + pos * 8))) = innerSt →
      IRReaches signalMsgComputeMacIR (cmCallees F m) ab
        (fun rv => ⌜∃ r0, rv = [.i64 r0]⌝ ∗ R ∗
          ptsToU64 sretPtr .full resultOkNeg2Word ∗
          ptsTo (sretPtr + 8#64) .full (hmacSha256Trunc8 F key data) ∗
          ptsToUninit (sretPtr + 16#64) 32 ∗
          m.Heap pa sa ∗ VDec.IR.allocasUninit ab signalMsgComputeMacIR.allocas 0)
        29 [.i64 (BitVec.ofNat 64 (1 + nblk)), .i64 (BitVec.ofNat 64 pos), .i64 0x80#64, .i64 sretPtr]
        (R ∗ ptsToUninit sretPtr 48 ∗
          ptsToUninit sp 144 ∗
          ptsTo (sp + 144#64) .full blkIn ∗ ptsToUninit (sp + 200#64) 8 ∗
          ptsTo (sp + 208#64) .full (shaStateBytes innerCur) ∗
          ptsToUninit (sp + 240#64) 8 ∗
          ptsTo (sp + 248#64) .full (shaStateBytes opadSt) ∗
          ptsToU64 (sp + 280#64) .full 1#64 ∗
          ptsToUninit (sp + 288#64) 112 ∗ m.Heap pa sa)
        (tailPost := fun _ => ⌜False⌝) := by
    intro innerCur blkIn hblkIn56 hfinEq
    set blkFull := blkIn ++ toBEBytes 8 (BitVec.ofNat 64 ((1 + nblk) * 512 + pos * 8))
    have hblkFull64 : blkFull.length = 64 := by simp [blkFull, hblkIn56]
    have hbitlen : ((BitVec.ofNat 64 (1 + nblk) <<< 9) ||| (BitVec.ofNat 64 pos <<< 3)) =
        BitVec.ofNat 64 ((1 + nblk) * 512 + pos * 8) := by
      rw [show (1 + nblk) * 512 + pos * 8 = 8 * (64 * (1 + nblk) + pos) by pm_omega]
      exact bitlen_orr_eq (nblk := 1 + nblk) (pos := pos) hpos64 (by pm_omega)
    have h200 : sp + 0xc8#64 = sp + 200#64 := by fast_bv
    have h304a : sp + 400#64 + 0xffffffffffffffa0#64 = sp + 304#64 := by fast_bv
    have h336a : sp + 400#64 + 0xffffffffffffffc0#64 = sp + 336#64 := by fast_bv
    ir_alloca_split (sp + 288#64), [16, 32, 32, 32]
    rw [show sp + 288#64 + 16#64 = sp + 304#64 by fast_bv,
        show sp + 288#64 + 48#64 = sp + 336#64 by fast_bv,
        show sp + 288#64 + 80#64 = sp + 368#64 by fast_bv]
    -- Split `blkIn` (56B) into 32B (`sp+144`) + 24B (`sp+176`), then after writing 8B length at `sp+200` merge 24+8=32B
    rw [show blkIn = blkIn.take 32 ++ blkIn.drop 32 from (List.take_append_drop 32 blkIn).symm,
        ptsTo_append (by simp [hblkIn56]), List.length_take_of_le (by pm_omega : 32 ≤ blkIn.length),
        show (sp + 144#64) + 32#64 = sp + 176#64 by fast_bv]
    ir_blk signalMsgComputeMac_ir_29
    rw [hbitlen, h200]
    ir_sep_rw [Entails.of_eq (show ptsToU64 (sp + 200#64) .full
        (rev64 (BitVec.ofNat 64 ((1 + nblk) * 512 + pos * 8))) =
        ptsTo (sp + 200#64) .full (toBEBytes 8 (BitVec.ofNat 64 ((1 + nblk) * 512 + pos * 8))) by
      unfold ptsToU64; rw [leBytes64_rev64_eq_toBEBytes_8])]
    set blkHi := blkIn.drop 32 ++ toBEBytes 8 (BitVec.ofNat 64 ((1 + nblk) * 512 + pos * 8))
    have hblkHi32 : blkHi.length = 32 := by simp [blkHi, hblkIn56]
    have hm24_8 : (ptsTo (sp + 176#64) .full (blkIn.drop 32) ∗
        ptsTo (sp + 200#64) .full (toBEBytes 8 (BitVec.ofNat 64 ((1 + nblk) * 512 + pos * 8)))) =
        (ptsTo (sp + 176#64) .full (blkHi.take 16) ∗ ptsTo (sp + 176#64 + 16#64) .full (blkHi.drop 16)) := by
      rw [show sp + 200#64 = sp + 176#64 + 24#64 by fast_bv,
          ptsTo_merge_at (sp + 176#64) .full _ _ 24 (by simp [hblkIn56]) (by simp)]
      change ptsTo (sp + 176#64) .full blkHi = _
      conv_lhs => rw [← List.take_append_drop 16 blkHi]
      rw [ptsTo_append (by simp [hblkHi32]), List.length_take_of_le (by pm_omega : 16 ≤ blkHi.length)]
    ir_sep_rw [Entails.of_eq hm24_8]
    ir_steps
    -- Merge `[sp+304..336)` and `[sp+336..368)` into `blkFull` (64B) for `compress256`
    have hm_blk : (ptsTo (sp + 304#64) .full (blkIn.take 32) ∗ ptsTo (sp + 336#64) .full blkHi) =
        ptsTo (sp + 304#64) .full blkFull := by
      rw [show sp + 336#64 = sp + 304#64 + 32#64 by fast_bv,
          ptsTo_merge_at (sp + 304#64) .full _ _ 32 (by simp [hblkIn56]) (by simp [hblkHi32])]
      congr 1; dsimp only [blkHi, blkFull]; rw [← List.append_assoc, List.take_append_drop]
    ir_sep_rw [Entails.of_eq hm_blk]
    ir_call (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) (sp + 208#64) (sp + 304#64) .full innerCur 1 blkFull) with _r_c1
    swap
    · exact ⟨rfl, rfl, rfl, by decide, by decide, by simpa using hblkFull64,
        h208_f.2.2 (by decide), h208_f.2.1, by rw [hblkFull64]; exact h304_f.2.1⟩
    rw [chunks64_exact_one blkFull hblkFull64, List.foldl_cons, List.foldl_nil, hfinEq]
    -- Demote `sp + 144..208` (64B) and `sp + 304..368` (64B) to uninit, then split `sp + 144` for outer block assembly
    ir_sep_rw [ptsTo_demote_eq (sp + 304#64) blkFull hblkFull64]
    ir_sep_rw [ptsTo_demote_eq (sp + 144#64) (blkIn.take 32) (by simp [hblkIn56] : (blkIn.take 32).length = 32)]
    ir_sep_rw [ptsTo_demote_eq (sp + 176#64) (blkHi.take 16) (by simp [hblkHi32] : (blkHi.take 16).length = 16)]
    ir_sep_rw [ptsTo_demote_eq (sp + 176#64 + 16#64) (blkHi.drop 16) (by simp [hblkHi32] : (blkHi.drop 16).length = 16)]
    ir_alloca_reclaim (sp + 176#64), 32, [16, 16]
    ir_alloca_split (sp + 144#64), [32]
    ir_alloca_split (sp + 176#64), [1, 8, 8, 15]
    rw [show sp + 176#64 + 1#64 = sp + 144#64 + 0x21#64 by fast_bv,
        show sp + 176#64 + 9#64 = sp + 144#64 + 0x29#64 by fast_bv,
        show sp + 176#64 + 17#64 = sp + 193#64 by fast_bv]
    ir_alloca_split (sp + 304#64), [32, 32]
    rw [show sp + 304#64 + 32#64 = sp + 336#64 by fast_bv]
    -- Step through `loadPairQ (sp+208)`, `store.B8 (sp+176) 0x80`, `store.X64 (sp+185) 0`, `store.X64 (sp+177) 0`
    have hinner32 : (shaStateBytes innerSt).length = 32 := shaStateBytes_length _
    ir_steps
    rw [show sp + 144#64 + 0x29#64 = sp + 185#64 by fast_bv,
        show sp + 144#64 + 0x21#64 = sp + 177#64 by fast_bv,
        show List.take 7 (leBytes64 0#64) = List.replicate 7 0#8 by decide]
    -- Normalize `word128OfBytesLE (take/drop 16 (shaStateBytes innerSt)) 0` -> `word128OfBytesLE (shaStateBytes innerSt) {0,16}`
    have hwi0 : word128OfBytesLE ((shaStateBytes innerSt).take 16) 0 = word128OfBytesLE (shaStateBytes innerSt) 0 := by
      rw [← AtomSep.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE _ 0),
          AtomSep.Pure.leBytes128_word128OfBytesLE (by simp),
          ← AtomSep.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE (shaStateBytes innerSt) 0),
          AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero, List.drop_zero,
          List.take_take, Nat.min_self]
    have hwi16 : word128OfBytesLE ((shaStateBytes innerSt).drop 16) 0 = word128OfBytesLE (shaStateBytes innerSt) 16 := by
      rw [← AtomSep.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE _ 0),
          AtomSep.Pure.leBytes128_word128OfBytesLE (by simp),
          ← AtomSep.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE (shaStateBytes innerSt) 16),
          AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero]
    rw [hwi0, hwi16]
    -- Assemble `outerBlk` high half at `sp + 176..208`, step `loadPairQ (sp+176)` + `storePairQ (sp+336)`
    rw [show (BitVec.zeroExtend 64 (0x100#32 : BitVec 32) ||| ((1 : BitVec 64) <<< (9 % 64))) = 768#64 by decide,
        show BitVec.truncate 8 (128#64 : BitVec 64) = 0x80#8 by decide]
    simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
    have hrev32_eq : ∀ x : BitVec 128,
        VDec.IR.evalSimdTwoRegMiscVal true true 0#2 0#5 x 0#128 = simdRev32_128 x := fun x => by
      unfold VDec.IR.evalSimdTwoRegMiscVal
      simp only [show (!true && (0#5 : BitVec 5) == 0#5 && (0#2 : BitVec 2) != 3#2) = false by decide,
        show (true && (0#5 : BitVec 5) == 0#5 && decide ((0#2 : BitVec 2).toNat < 2)) = true by decide,
        Bool.false_eq_true, ↓reduceIte,
        show 8 <<< (0#2 : BitVec 2).toNat = 8 by decide,
        show BitVec.truncate 32 ((1#64 : BitVec 64) <<< 8 - 1#64) = 0xff#32 by decide]
      norm_rev32
      simp only [show (32 / 8 - 1) * 8 = 24 by decide, show (32 / 8 - 1 - 1) * 8 = 16 by decide,
        show (32 / 8 - 1 - 2) * 8 = 8 by decide]
      rfl
    have hlo304 : (ptsTo (sp + 304#64) .full (leBytes128 (VDec.IR.evalSimdTwoRegMiscVal true true 0#2 0#5 (word128OfBytesLE ((shaStateBytes innerSt).take 16) 0) 0#128)) ∗
        ptsTo (sp + 304#64 + 16#64) .full (leBytes128 (VDec.IR.evalSimdTwoRegMiscVal true true 0#2 0#5 (word128OfBytesLE ((shaStateBytes innerSt).drop 16) 0) 0#128))) =
        ptsTo (sp + 304#64) .full (innerSt.toList.flatMap (toBEBytes 4)) := by
      rw [hrev32_eq, hrev32_eq, hwi0, hwi16,
        ptsTo_merge_at (sp + 304#64) .full _ _ 16 (AtomSep.Pure.leBytes128_length _)
        (by simp [AtomSep.Pure.leBytes128_length])]
      congr 1; exact shaStateBytes_rev32_pair_eq innerSt
    ir_sep_rw [Entails.of_eq (show ptsTo (sp + 144#64) .full
          (leBytes128 (VDec.IR.evalSimdTwoRegMiscVal true true 0#2 0#5 (word128OfBytesLE ((shaStateBytes innerSt).take 16) 0) 0#128)) =
        ptsTo (sp + 144#64) .full (leBytes128 (simdRev32_128 (word128OfBytesLE (shaStateBytes innerSt) 0))) by
      rw [hrev32_eq, hwi0])]
    ir_sep_rw [Entails.of_eq (show ptsTo (sp + 144#64 + 16#64) .full
          (leBytes128 (VDec.IR.evalSimdTwoRegMiscVal true true 0#2 0#5 (word128OfBytesLE ((shaStateBytes innerSt).drop 16) 0) 0#128)) =
        ptsTo (sp + 144#64 + 16#64) .full (leBytes128 (simdRev32_128 (word128OfBytesLE (shaStateBytes innerSt) 16))) by
      rw [hrev32_eq, hwi16])]
    set outerHi := ([0x80#8] ++ List.replicate 23 0#8 ++ toBEBytes 8 768#64)
    have houterHi32 : outerHi.length = 32 := by decide
    have hhi176 : (ptsToU8 (sp + 176#64) .full 0x80#8 ∗ ptsToU64 (sp + 177#64) .full 0#64 ∗
        ptsTo (sp + 185#64) .full (List.replicate 7 0#8) ∗ ptsToU64 (sp + 192#64) .full 0#64 ∗
        ptsToU64 (sp + 192#64 + 8#64) .full (rev64 768#64)) =
        ptsTo (sp + 176#64) .full outerHi := by
      unfold ptsToU8 ptsToU64
      rw [leBytes64_rev64_eq_toBEBytes_8,
          show sp + 177#64 = sp + 176#64 + 1#64 by fast_bv,
          show sp + 185#64 = sp + 176#64 + 9#64 by fast_bv,
          show sp + 192#64 = sp + 176#64 + 16#64 by fast_bv,
          show sp + 176#64 + 16#64 + 8#64 = sp + 176#64 + 24#64 by fast_bv,
          show leBytes64 0#64 = List.replicate 8 0#8 by decide]
      simp only [← sepConj_assoc]
      rw [ptsTo_merge_at (sp + 176#64) .full _ _ 1 rfl (by decide),
          ptsTo_merge_at (sp + 176#64) .full _ _ 9 (by decide) (by decide),
          ptsTo_merge_at (sp + 176#64) .full _ _ 16 (by decide) (by decide),
          ptsTo_merge_at (sp + 176#64) .full _ _ 24 (by decide) (by decide)]
      rfl
    ir_sep_rw [Entails.of_eq hlo304]
    ir_sep_rw [Entails.of_eq hhi176]
    ir_steps
    have hm_outer : (ptsTo (sp + 304#64) .full (innerSt.toList.flatMap (toBEBytes 4)) ∗
        ptsTo (sp + 336#64) .full outerHi) = ptsTo (sp + 304#64) .full outerBlk := by
      have h32lo : (innerSt.toList.flatMap (toBEBytes 4)).length = 32 := by
        rw [← shaStateBytes_rev32_pair_eq]; simp [AtomSep.Pure.leBytes128_length]
      rw [show sp + 336#64 = sp + 304#64 + 32#64 by fast_bv,
          ptsTo_merge_at (sp + 304#64) .full (innerSt.toList.flatMap (toBEBytes 4)) outerHi 32 h32lo
            (by rw [houterHi32]; pm_omega)]
      congr 1; simp [outerBlk, outerHi, List.append_assoc]
    ir_sep_rw [Entails.of_eq hm_outer]
    ir_call (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) (sp + 248#64) (sp + 304#64) .full opadSt 1 outerBlk) with _r_c2
    swap
    · exact ⟨rfl, rfl, rfl, by decide, by decide, by simpa using houter64,
        h248_f.2.2 (by decide), h248_f.2.1, by rw [houter64]; exact h304_f.2.1⟩
    rw [chunks64_exact_one outerBlk houter64, List.foldl_cons, List.foldl_nil]
    -- Demote `[sp+144..208)` and `[sp+304..368)` and split `sretPtr` `[16, 32]` + `sp+248` `[8, 24]`
    ir_sep_rw [ptsTo_demote_eq (sp + 304#64) outerBlk houter64]
    ir_sep_rw [ptsTo_demote_eq (sp + 144#64) (leBytes128 (simdRev32_128 (word128OfBytesLE (shaStateBytes innerSt) 0))) (AtomSep.Pure.leBytes128_length _)]
    ir_sep_rw [ptsTo_demote_eq (sp + 144#64 + 16#64) (leBytes128 (simdRev32_128 (word128OfBytesLE (shaStateBytes innerSt) 16))) (AtomSep.Pure.leBytes128_length _)]
    ir_alloca_reclaim (sp + 144#64), 32, [16, 16]
    ir_sep_rw [ptsTo_demote_eq (sp + 176#64) outerHi houterHi32]
    ir_alloca_split (sp + 176#64), [31, 1]
    rw [show sp + 176#64 + 31#64 = sp + 207#64 by fast_bv]
    ir_alloca_split (sp + 304#64), [32, 32]
    rw [show sp + 304#64 + 32#64 = sp + 336#64 by fast_bv]
    ir_alloca_split sretPtr, [16, 32]
    rw [show shaStateBytes outerSt = (shaStateBytes outerSt).take 8 ++ (shaStateBytes outerSt).drop 8 from
          (List.take_append_drop 8 _).symm,
        ptsTo_append (by simp), List.length_take_of_le (by simp)]
    have htake8_u64 : ptsTo (sp + 248#64) .full ((shaStateBytes outerSt).take 8) =
        ptsToU64 (sp + 248#64) .full (word64OfBytesLE (shaStateBytes outerSt) 0) := by
      unfold ptsToU64; congr 1
      rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp), List.drop_zero]
    ir_sep_rw [Entails.of_eq htake8_u64]
    ir_steps
    -- Demote all stack scratch back to `ptsToUninit sp 400` BEFORE `ir_blk signalMsgComputeMac_ir_30`
    have hmac_eq : leBytes64 (rev64 (((word64OfBytesLE (shaStateBytes outerSt) 0 >>> 32).truncate 32).zeroExtend 64 |||
        ((word64OfBytesLE (shaStateBytes outerSt) 0).truncate 32).zeroExtend 64 <<< 32)) =
        hmacSha256Trunc8 F key data := by
      rw [outerSt_word64_trunc8 outerSt]
      unfold hmacSha256Trunc8; rw [← hmacFinalize_eq_hmacWith F key data]
    simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
    ir_sep_rw [ptsTo_demote_eq (sp + 144#64) (leBytes128 0#128) (AtomSep.Pure.leBytes128_length _)]
    ir_sep_rw [ptsTo_demote_eq (sp + 160#64) (leBytes128 0#128) (AtomSep.Pure.leBytes128_length _)]
    ir_sep_rw [ptsTo_demote_eq (sp + 176#64) (leBytes128 0#128) (AtomSep.Pure.leBytes128_length _)]
    ir_sep_rw [ptsTo_demote_eq (sp + 192#64) (leBytes128 0#128) (AtomSep.Pure.leBytes128_length _)]
    ir_sep_rw [ptsTo_demote_eq (sp + 208#64) (shaStateBytes innerSt) (shaStateBytes_length _)]
    ir_sep_rw [Entails.of_eq htake8_u64.symm]
    ir_sep_rw [ptsTo_demote_eq (sp + 248#64) ((shaStateBytes outerSt).take 8) (by simp : ((shaStateBytes outerSt).take 8).length = 8)]
    ir_sep_rw [ptsTo_demote_eq (sp + 248#64 + 8#64) ((shaStateBytes outerSt).drop 8) (by simp : ((shaStateBytes outerSt).drop 8).length = 24)]
    ir_sep_rw [Entails.of_eq (show ptsToU64 (sp + 280#64) .full 1#64 = ptsTo (sp + 280#64) .full (leBytes64 1#64) from rfl)]
    ir_sep_rw [ptsTo_demote_eq (sp + 280#64) (leBytes64 1#64) (AtomSep.Pure.leBytes64_length _)]
    ir_sep_rw [ptsTo_demote_eq (sp + 304#64) (leBytes128 0#128) (AtomSep.Pure.leBytes128_length _)]
    ir_sep_rw [ptsTo_demote_eq (sp + 320#64) (leBytes128 0#128) (AtomSep.Pure.leBytes128_length _)]
    ir_sep_rw [ptsTo_demote_eq (sp + 336#64) (leBytes128 0#128) (AtomSep.Pure.leBytes128_length _)]
    ir_sep_rw [ptsTo_demote_eq (sp + 352#64) (leBytes128 0#128) (AtomSep.Pure.leBytes128_length _)]
    ir_alloca_reclaim sp, 400, [144, 16, 16, 16, 16, 32, 8, 8, 24, 8, 16, 16, 16, 16, 16, 32]
    -- Jump to `b30` and return!
    ir_blk signalMsgComputeMac_ir_30
    refine pure_sepConj_intro_left ⟨_, rfl⟩ ?_
    rw [show ptsToU64 (sretPtr + (8 : BitVec 64)) .full (rev64 (((word64OfBytesLE (shaStateBytes outerSt) 0 >>> 32).truncate 32).zeroExtend 64 |||
        ((word64OfBytesLE (shaStateBytes outerSt) 0).truncate 32).zeroExtend 64 <<< 32)) =
        ptsTo (sretPtr + (8 : BitVec 64)) .full (hmacSha256Trunc8 F key data) by unfold ptsToU64; rw [hmac_eq]]
    unfold resultOkNeg2Word; simp only [VDec.IR.allocasUninit, signalMsgComputeMacIR]; sep_frame
  -- Now step `b27`: copy `sp + 0..144` to `sp + 144..288`, write `0x80`, `memset` zero padding, branch on `63 - pos > 7`
  set bs := hmacSha256Bytes F key data pad
  have hbs_split : ptsTo sp .full bs =
      (ptsTo sp .full (bs.take 32) ∗ ptsTo (sp + 32#64) .full ((bs.drop 32).take 32) ∗
       ptsTo (sp + 64#64) .full ((bs.drop 64).take 32) ∗ ptsTo (sp + 96#64) .full ((bs.drop 96).take 32) ∗
       ptsTo (sp + 128#64) .full (bs.drop 128)) := by
    have hsplit : bs = bs.take 32 ++ ((bs.drop 32).take 32 ++ ((bs.drop 64).take 32 ++
        ((bs.drop 96).take 32 ++ bs.drop 128))) := by
      conv_rhs =>
        rw [show (bs.drop 96).take 32 ++ bs.drop 128 = bs.drop 96 by
          rw [show bs.drop 128 = (bs.drop 96).drop 32 by simp [List.drop_drop], List.take_append_drop]]
        rw [show (bs.drop 64).take 32 ++ bs.drop 96 = bs.drop 64 by
          rw [show bs.drop 96 = (bs.drop 64).drop 32 by simp [List.drop_drop], List.take_append_drop]]
        rw [show (bs.drop 32).take 32 ++ bs.drop 64 = bs.drop 32 by
          rw [show bs.drop 64 = (bs.drop 32).drop 32 by simp [List.drop_drop], List.take_append_drop]]
        rw [List.take_append_drop]
    conv_lhs => rw [hsplit]
    rw [ptsTo_append (by simp [hbs144]), List.length_take_of_le (by pm_omega : 32 ≤ bs.length),
        ptsTo_append (by simp [hbs144]), List.length_take_of_le (by simp [hbs144]),
        ptsTo_append (by simp [hbs144]), List.length_take_of_le (by simp [hbs144]),
        ptsTo_append (by simp [hbs144]), List.length_take_of_le (by simp [hbs144]),
        show sp + 32#64 + 32#64 = sp + 64#64 by fast_bv,
        show sp + 64#64 + 32#64 = sp + 96#64 by fast_bv,
        show sp + 96#64 + 32#64 = sp + 128#64 by fast_bv]
  have hw_lo : ∀ (k : Nat), k + 32 ≤ 144 →
      word128OfBytesLE (((bs.drop k).take 32).take 16) 0 = word128OfBytesLE bs k := by
    intro k hk
    rw [← AtomSep.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE _ 0),
        AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hbs144]; pm_omega),
        ← AtomSep.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE bs k),
        AtomSep.Pure.leBytes128_word128OfBytesLE (by pm_omega), List.drop_zero, List.take_take,
        Nat.min_self, List.take_take, Nat.min_eq_left (by decide : 16 ≤ 32)]
  have hw_hi : ∀ (k : Nat), k + 32 ≤ 144 →
      word128OfBytesLE (((bs.drop k).take 32).drop 16) 0 = word128OfBytesLE bs (k + 16) := by
    intro k hk
    rw [← AtomSep.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE _ 0),
        AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hbs144]; pm_omega),
        ← AtomSep.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE bs (k + 16)),
        AtomSep.Pure.leBytes128_word128OfBytesLE (by pm_omega), List.drop_zero, List.drop_take,
        List.take_take, List.drop_drop]
    simp only [Nat.min_eq_left (by decide : 16 ≤ 32 - 16)]
  have hw_take32_lo : word128OfBytesLE ((bs.take 32).take 16) 0 = word128OfBytesLE bs 0 := by
    simpa using hw_lo 0 (by pm_omega)
  have hw_take32_hi : word128OfBytesLE ((bs.take 32).drop 16) 0 = word128OfBytesLE bs 16 := by
    simpa using hw_hi 0 (by pm_omega)
  have hw_drop128 : word128OfBytesLE (bs.drop 128) 0 = word128OfBytesLE bs 128 := by
    rw [← AtomSep.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE (bs.drop 128) 0),
        AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hbs144]),
        ← AtomSep.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE bs 128),
        AtomSep.Pure.leBytes128_word128OfBytesLE (by pm_omega), List.drop_zero]
  ir_alloca_split (sp + 144#64), [16, 32, 16, 32, 32, 16, 112]
  rw [hbs_split]
  ir_blk signalMsgComputeMac_ir_27
  -- `b27` stops right at `load .X64 (sp + 0xf0)`; normalize `[sp+240..272)` + `[sp+272..288)` and split tail 48B!
  rw [hw_lo 96 (by pm_omega), hw_hi 96 (by pm_omega), hw_drop128,
      hw_lo 32 (by pm_omega), hw_hi 32 (by pm_omega), hw_take32_lo, hw_take32_hi]
  have htake32_eq : ∀ k, k + 32 ≤ 144 →
      (bs.drop k).take 32 = leBytes128 (word128OfBytesLE bs k) ++ leBytes128 (word128OfBytesLE bs (k + 16)) := by
    intro k hk
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by pm_omega),
        AtomSep.Pure.leBytes128_word128OfBytesLE (by pm_omega)]
    conv_lhs => rw [← List.take_append_drop 16 ((bs.drop k).take 32)]
    simp [List.take_take, List.drop_take, List.drop_drop]
  have hm240 : ptsTo (sp + 144#64 + 96#64) .full ((bs.drop 96).take 32) =
      ptsTo (sp + 240#64) .full (leBytes128 (word128OfBytesLE bs 96) ++ leBytes128 (word128OfBytesLE bs 112)) := by
    rw [show sp + 144#64 + 96#64 = sp + 240#64 by fast_bv, htake32_eq 96 (by pm_omega)]
  rw [show sp + 144#64 + 128#64 = sp + 272#64 by fast_bv]
  ir_sep_rw [Entails.of_eq hm240]
  ir_sep_rw [Entails.of_eq (split_hmac_tail48_at F (sp + 240#64) (sp + 248#64) (sp + 272#64) (sp + 280#64)
    key data pad (by fast_bv) (by fast_bv) (by fast_bv) hpad)]
  ir_steps
  -- Now `b27` stops right at `load .B8 (sp + 0xcf)` (`sp + 207`); split `leBytes128 (word128OfBytesLE bs 48)` into `15B ++ [pos]`!
  have htake96 : bs.take 96 = ((rem ++ pad) ++ [BitVec.ofNat 8 pos]) ++ shaStateBytes inner0 := by
    have h96len : (((rem ++ pad) ++ [BitVec.ofNat 8 pos]) ++ shaStateBytes inner0).length = 96 := by
      simp [hremLen, hpad]; pm_omega
    unfold bs hmacSha256Bytes
    rw [show (rem ++ pad ++ [BitVec.ofNat 8 pos] ++ shaStateBytes inner0 ++
          leBytes64 (BitVec.ofNat 64 (1 + nblk)) ++ shaStateBytes opadSt ++ leBytes64 1#64) =
          (((rem ++ pad) ++ [BitVec.ofNat 8 pos]) ++ shaStateBytes inner0) ++
          (leBytes64 (BitVec.ofNat 64 (1 + nblk)) ++ shaStateBytes opadSt ++ leBytes64 1#64) by
      simp [List.append_assoc]]
    rw [List.take_append_of_le_length (by pm_omega), List.take_of_length_le (by pm_omega)]
  have hc48 : leBytes128 (word128OfBytesLE bs 48) = (rem ++ pad).drop 48 ++ [BitVec.ofNat 8 pos] := by
    have hlen63 : (rem ++ pad).length = 63 := by simp [hremLen, hpad]; pm_omega
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by pm_omega),
        ← List.take_append_drop 96 bs,
        List.drop_append_of_le_length (by rw [List.length_take_of_le (by pm_omega)]; pm_omega),
        List.take_append_of_le_length (by rw [List.length_drop, List.length_take_of_le (by pm_omega)]; pm_omega),
        htake96, ← AtomSep.Pure.leBytes128_word128OfBytesLE (by
          rw [List.length_append, List.length_append, hlen63, List.length_singleton, shaStateBytes_length]; pm_omega),
        chunk48_b96_eq (rem ++ pad) (shaStateBytes inner0) (BitVec.ofNat 8 pos) hlen63 (shaStateBytes_length _)]
  rw [hc48, ptsTo_append (by simp [hremLen, hpad]; pm_omega),
      show ((rem ++ pad).drop 48).length = 15 by simp [hremLen, hpad]; pm_omega,
      show sp + (144 : BitVec 64) + (48 : BitVec 64) + 15#64 = sp + 207#64 by fast_bv,
      show sp + (144 : BitVec 64) + (48 : BitVec 64) = sp + 192#64 by fast_bv,
      show sp + (144 : BitVec 64) + (16 : BitVec 64) + (16 : BitVec 64) = sp + 176#64 by fast_bv,
      show sp + (144 : BitVec 64) + (16 : BitVec 64) = sp + 160#64 by fast_bv,
      show sp + (144 : BitVec 64) + (64 : BitVec 64) = sp + 208#64 by fast_bv,
      show sp + (144 : BitVec 64) + (144 : BitVec 64) = sp + 288#64 by fast_bv]
  ir_steps
  -- Reassemble `[sp+144..240)` via `reasm_prefix96_at` and demote `[sp..144)` + `[sp+144+pos..208)`
  rw [hw_lo 64 (by pm_omega), hw_hi 64 (by pm_omega)]
  have hm160 : (ptsTo (sp + 160#64) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
      ptsTo (sp + 160#64 + 16#64) .full (leBytes128 (word128OfBytesLE bs 32))) =
      ptsTo (sp + 160#64) .full (leBytes128 (word128OfBytesLE bs 16) ++ leBytes128 (word128OfBytesLE bs 32)) := by
    rw [ptsTo_append (by simp [AtomSep.Pure.leBytes128_length]), AtomSep.Pure.leBytes128_length]
  have hm208 : ptsTo (sp + 208#64) .full ((bs.drop 64).take 32) =
      ptsTo (sp + 208#64) .full (leBytes128 (word128OfBytesLE bs 64) ++ leBytes128 (word128OfBytesLE bs 80)) := by
    rw [htake32_eq 64 (by pm_omega)]
  ir_sep_rw [Entails.of_eq hm160]
  ir_sep_rw [Entails.of_eq hm208]
  have hm0_16_32 : (ptsTo (sp + 144#64) .full (leBytes128 (word128OfBytesLE bs 0)) ∗
      ptsTo (sp + 160#64) .full (leBytes128 (word128OfBytesLE bs 16) ++ leBytes128 (word128OfBytesLE bs 32))) =
      ptsTo (sp + 144#64) .full ((leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16)) ++
        leBytes128 (word128OfBytesLE bs 32)) := by
    rw [show sp + 160#64 = sp + 144#64 + 16#64 by fast_bv,
        ptsTo_merge_at (sp + 144#64) .full _ _ 16 (AtomSep.Pure.leBytes128_length _)
          (by simp [AtomSep.Pure.leBytes128_length]),
        List.append_assoc]
  ir_sep_rw [Entails.of_eq hm0_16_32]
  ir_sep_rw [Entails.of_eq (reasm_prefix96_at (sp + 144#64) (sp + 192#64) (sp + 207#64) (sp + 208#64)
    rem pad (shaStateBytes inner0) bs pos (by fast_bv) (by fast_bv) (by fast_bv)
    hpos64 hremLen hpad (shaStateBytes_length _) htake96 (by pm_omega) (by pm_omega))]
  ir_sep_rw [demote_pad1_at (sp + 144#64) pad pos hpos64 hpad (by have := h144_f.1; have := h144_f.2.1; dsimp only [sp] at *; pm_omega)]
  have hpos_zx : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (BitVec.ofNat 8 pos)) = BitVec.ofNat 64 pos := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by pm_omega : pos < 2 ^ 8), Nat.mod_eq_of_lt (by pm_omega : pos < 2 ^ 32),
      Nat.mod_eq_of_lt (by pm_omega : pos < 2 ^ 64)]
  rw [show (List.drop 15 (List.drop 48 (rem ++ pad) ++ [BitVec.ofNat 8 pos])).headD 0#8 = BitVec.ofNat 8 pos by
        have hlen15 : (List.drop 48 (rem ++ pad)).length = 15 := by simp [hremLen, hpad]; pm_omega
        rw [List.drop_append_of_le_length (by pm_omega), List.drop_eq_nil_of_le (by pm_omega)]; rfl,
      show BitVec.ofInt 64 144 = 144#64 by decide, hpos_zx,
      show sp + (144 : BitVec 64) = ab 0 + 144#64 from rfl]
  -- Step `store .B8 (sp + 144 + pos) 0x80` and `zext32to64`, then `call memset (sp + 144 + pos + 1, 0, 63 - pos)`
  ir_steps
  rw [show (BitVec.ofNat 64 pos ^^^ 63#64) = BitVec.ofNat 64 (63 - pos) by
        have h1 := eor63_of_lt64 hpos64
        rwa [show BitVec.zeroExtend 64 (BitVec.ofNat 8 pos) = BitVec.ofNat 64 pos by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; pm_omega] at h1,
      show sp + 144#64 + BitVec.ofNat 64 pos + 1#64 =
        sp + 144#64 + BitVec.ofNat 64 (pos + 1) by rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
  ir_sep_rw [Entails.of_eq (show ptsToUninit (sp + 144#64 + BitVec.ofNat 64 (pos + 1)) (63 - pos) =
      ptsToUninit (sp + 144#64 + BitVec.ofNat 64 (pos + 1)) (BitVec.ofNat 64 (63 - pos)).toNat by
    congr 1; simp [BitVec.toNat_ofNat]; pm_omega)]
  ir_call memsetUninitSpec with _r_ms
  swap
  · exact by
      have h144a := h144_f.1; have h144b := h144_f.2.1; dsimp only [sp] at *
      have hadd : (ab 0 + 144#64 + BitVec.ofNat 64 (pos + 1)).toNat = (ab 0).toNat + 144 + (pos + 1) := by
        rw [BitVec.toNat_add, h144a, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega), Nat.mod_eq_of_lt (by pm_omega)]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega : 63 - pos < 2 ^ 64)]; pm_omega
  rw [show (BitVec.ofNat 64 (63 - pos)).toNat = 63 - pos by simp [BitVec.toNat_ofNat]; pm_omega]
  -- Reclaim `sp + 0..144` back to `ptsToUninit sp 144` and `sp + 240..248` (`nblk + 1`) to `ptsToUninit (sp + 240) 8`
  ir_sep_rw [ptsTo_demote_eq sp (bs.take 32) (by simp [hbs144] : (bs.take 32).length = 32)]
  ir_sep_rw [ptsTo_demote_eq (sp + 32#64) ((bs.drop 32).take 32) (by simp [hbs144] : ((bs.drop 32).take 32).length = 32)]
  ir_sep_rw [ptsTo_demote_eq (sp + 64#64) ((bs.drop 64).take 32) (by simp [hbs144] : ((bs.drop 64).take 32).length = 32)]
  ir_sep_rw [ptsTo_demote_eq (sp + 96#64) ((bs.drop 96).take 32) (by simp [hbs144] : ((bs.drop 96).take 32).length = 32)]
  ir_sep_rw [ptsTo_demote_eq (sp + 128#64) (bs.drop 128) (by simp [hbs144] : (bs.drop 128).length = 16)]
  ir_alloca_reclaim sp, 144, [32, 32, 32, 32, 16]
  ir_sep_rw [Entails.of_eq (show ptsToU64 (sp + 240#64) .full (BitVec.ofNat 64 (1 + nblk)) =
    ptsTo (sp + 240#64) .full (leBytes64 (BitVec.ofNat 64 (1 + nblk))) from rfl)]
  ir_sep_rw [ptsTo_demote_eq (sp + 240#64) (leBytes64 (BitVec.ofNat 64 (1 + nblk))) (AtomSep.Pure.leBytes64_length _)]
  -- Merge `[sp+144..208)` into `rem ++ [0x80] ++ replicate (63 - pos) 0` (64B)
  have hm64 := merge_rem_pad80_at (sp + 144#64) (sp + 144#64 + BitVec.ofNat 64 pos)
    (sp + 144#64 + BitVec.ofNat 64 (pos + 1)) rem pos rfl rfl hremLen hpos64
  rw [show BitVec.truncate 8 (0x80#32 : BitVec 32) = 0x80#8 by decide,
      show BitVec.truncate 8 (BitVec.zeroExtend 64 0#32) = 0#8 by decide]
  ir_sep_rw [Entails.of_eq hm64]
  ir_steps
  -- Branch on `63 - pos > 7` (i.e., `pos < 56` -> `b29`; `56 ≤ pos` -> `b28`)
  have h1nblk : word64OfBytesLE (List.take 8 (List.take 32 (List.drop 96 bs))) 0 = BitVec.ofNat 64 (1 + nblk) := by
    have hpre96 : (rem ++ pad ++ [BitVec.ofNat 8 pos] ++ shaStateBytes inner0).length = 96 := by
      simp [hremLen, hpad]; pm_omega
    have hdrop96 : bs.drop 96 = leBytes64 (BitVec.ofNat 64 (1 + nblk)) ++ shaStateBytes opadSt ++ leBytes64 1#64 := by
      unfold bs hmacSha256Bytes
      have heq : rem ++ pad ++ [BitVec.ofNat 8 pos] ++ shaStateBytes inner0 ++
          leBytes64 (BitVec.ofNat 64 (1 + nblk)) ++ shaStateBytes opadSt ++ leBytes64 1#64 =
          (rem ++ pad ++ [BitVec.ofNat 8 pos] ++ shaStateBytes inner0) ++
          (leBytes64 (BitVec.ofNat 64 (1 + nblk)) ++ shaStateBytes opadSt ++ leBytes64 1#64) := by
        simp [List.append_assoc]
      rw [heq, List.drop_append_of_le_length (by pm_omega), List.drop_eq_nil_of_le (by pm_omega), List.nil_append]
    rw [hdrop96, List.take_take, Nat.min_eq_left (by decide : 8 ≤ 32), List.append_assoc,
        List.take_append_of_le_length (by simp [AtomSep.Pure.leBytes64_length]),
        List.take_of_length_le (by simp [AtomSep.Pure.leBytes64_length]),
        AtomSep.Pure.word64OfBytesLE_leBytes64]
  rw [h1nblk, AtomSep.conditionHolds_HI_subPState, hpos_zx, show BitVec.zeroExtend 64 (128#32 : BitVec 32) = 128#64 by decide]
  by_cases hlt56 : pos < 56
  · have hhi_t : decide (7#64 < BitVec.ofNat 64 (63 - pos)) = true := by
      rw [decide_eq_true_eq, BitVec.lt_def, show (7#64 : BitVec 64).toNat = 7 from rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega)]; pm_omega
    rw [hhi_t]; ir_branch_bv hbr; swap; · exact Bool.noConfusion hbr
    set blkIn := rem ++ [0x80#8] ++ List.replicate (55 - pos) 0#8
    have hblkIn56 : blkIn.length = 56 := by simp [blkIn, hremLen]; pm_omega
    have hsplit56_8 : rem ++ [0x80#8] ++ List.replicate (63 - pos) 0#8 = blkIn ++ List.replicate 8 0#8 := by
      rw [show 63 - pos = (55 - pos) + 8 by pm_omega, List.replicate_add, ← List.append_assoc]
    rw [hsplit56_8, ptsTo_append (by simp [hblkIn56]), hblkIn56,
        show sp + (144 : BitVec 64) + 56#64 = sp + 200#64 by fast_bv]
    ir_sep_rw [ptsTo_demote_eq (sp + 200#64) (List.replicate 8 0#8) (by simp : (List.replicate 8 0#8).length = 8)]
    refine IRReaches.conseq ?_ (hb29 inner0 blkIn hblkIn56 (by
      unfold innerSt sha256FinalizeState
      simp only [hremLen, hlt56, ↓reduceIte, blkIn, List.append_assoc]
      congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; dsimp only [nblk, pos]; pm_omega))
    sep_frame
  · have hhi_f : decide (7#64 < BitVec.ofNat 64 (63 - pos)) = false := by
      rw [decide_eq_false_iff_not, BitVec.lt_def, show (7#64 : BitVec 64).toNat = 7 from rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega)]; pm_omega
    rw [hhi_f]; ir_branch_bv hbr; · exact Bool.noConfusion hbr
    set blk1 := rem ++ [0x80#8] ++ List.replicate (63 - pos) 0#8
    have hblk1_64 : blk1.length = 64 := by simp [blk1, hremLen]; pm_omega
    ir_alloca_split (sp + 288#64), [16, 32, 32, 32]
    rw [show sp + 288#64 + 16#64 = sp + 304#64 by fast_bv,
        show sp + 288#64 + 48#64 = sp + 336#64 by fast_bv,
        show sp + 288#64 + 80#64 = sp + 368#64 by fast_bv,
        show blk1 = blk1.take 32 ++ blk1.drop 32 from (List.take_append_drop 32 blk1).symm,
        ptsTo_append (by simp [hblk1_64]), List.length_take_of_le (by pm_omega : 32 ≤ blk1.length),
        show sp + (144 : BitVec 64) + 32#64 = sp + 176#64 by fast_bv]
    ir_blk signalMsgComputeMac_ir_28
    have hm_b1 : (ptsTo (sp + 304#64) .full (blk1.take 32) ∗ ptsTo (sp + 336#64) .full (blk1.drop 32)) =
        ptsTo (sp + 304#64) .full blk1 := by
      rw [show sp + 336#64 = sp + 304#64 + 32#64 by fast_bv,
          ptsTo_merge_at (sp + 304#64) .full _ _ 32 (by simp [hblk1_64]) (by simp [hblk1_64]),
          List.take_append_drop]
    ir_sep_rw [Entails.of_eq hm_b1]
    ir_call (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) (sp + 208#64) (sp + 304#64) .full inner0 1 blk1) with _r_c0
    swap
    · exact ⟨rfl, rfl, rfl, by decide, by decide, by simpa using hblk1_64,
        h208_f.2.2 (by decide), h208_f.2.1, by rw [hblk1_64]; exact h304_f.2.1⟩
    rw [chunks64_exact_one blk1 hblk1_64, List.foldl_cons, List.foldl_nil]
    ir_sep_rw [ptsTo_demote_eq (sp + 304#64) blk1 hblk1_64]
    ir_alloca_reclaim (sp + 288#64), 112, [16, 64, 32]
    ir_sep_rw [ptsTo_demote_eq (sp + 144#64) (blk1.take 32) (by simp [hblk1_64] : (blk1.take 32).length = 32)]
    ir_sep_rw [ptsTo_demote_eq (sp + 176#64) (blk1.drop 32) (by simp [hblk1_64] : (blk1.drop 32).length = 32)]
    ir_alloca_split (sp + 176#64), [16, 8, 8]
    rw [show sp + 176#64 + 16#64 = sp + 192#64 by fast_bv,
        show sp + 176#64 + 24#64 = sp + 200#64 by fast_bv]
    ir_steps
    -- Merge zeroed `[sp+144..176)` (16+16B) + `[sp+176..192)` (16B) + `[sp+192..200)` (8B) into `List.replicate 56 0#8`
    have hz56 : (ptsTo (sp + 144#64) .full (leBytes128 0#128) ∗
        ptsTo (sp + 144#64 + 16#64) .full (leBytes128 0#128) ∗
        ptsTo (sp + 176#64) .full (leBytes128 0#128) ∗
        ptsToU64 (sp + 192#64) .full 0#64) =
        ptsTo (sp + 144#64) .full (List.replicate 56 0#8) := by
      unfold ptsToU64
      have h16 : leBytes128 0#128 = List.replicate 16 0#8 := by decide
      have h8 : leBytes64 0#64 = List.replicate 8 0#8 := by decide
      rw [h16, h8, show sp + 176#64 = sp + 144#64 + 32#64 by fast_bv,
          show sp + 192#64 = sp + 144#64 + 48#64 by fast_bv]
      simp only [← sepConj_assoc]
      rw [ptsTo_merge_at (sp + 144#64) .full _ _ 16 (by decide) (by decide),
          ptsTo_merge_at (sp + 144#64) .full _ _ 32 (by decide) (by decide),
          ptsTo_merge_at (sp + 144#64) .full _ _ 48 (by decide) (by decide)]
      rfl
    ir_sep_rw [Entails.of_eq hz56]
    refine IRReaches.conseq ?_ (hb29 (F inner0 blk1) (List.replicate 56 0#8) (by simp) (by
      unfold innerSt sha256FinalizeState
      simp only [hremLen, hlt56, ↓reduceIte, blk1]
      congr 1; congr 1; congr 1; congr 1; congr 1; dsimp only [nblk, pos]; pm_omega))
    sep_frame

/-! ## 4. `P036` `SignalMessage::compute_mac` Top-Level Proof (`0-sorry`) -/

set_option maxHeartbeats 800000 in
/-- `P036`: `SignalMessage::compute_mac` satisfies `computeMacSpec` (`0-sorry`), taking
`CodeAtomLoaded computeMacAtom pl` directly without requiring the other `SignalMessage` atoms. -/
theorem compute_mac_atom_of_code_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (sretPtr senderIkPtr receiverIkPtr macKeyPtr msgPtr : BitVec 64)
    (dqS dqR dqKey dqMsg : Dfrac)
    (senderIk receiverIk : IdentityKey) (macKey : BitVec 256) (msg : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded computeMacAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsha256 : ∀ pa sa stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr computeMacAtom.id) ctx
      (computeMacSpec F m sretPtr senderIkPtr receiverIkPtr macKeyPtr msgPtr
        dqS dqR dqKey dqMsg senderIk receiverIk macKey msg physAvail slotsAvail) := by
  let spec := computeMacSpec F m sretPtr senderIkPtr receiverIkPtr macKeyPtr msgPtr
    dqS dqR dqKey dqMsg senderIk receiverIk macKey msg physAvail slotsAvail
  refine VDec.Lift.liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
    computeMacAtom signalMsgComputeMacMachCFG signalMsgComputeMacHints signalMsgComputeMacIR
    (cmCallees F m) spec 7 1 (Nat.max 4640 (Nat.max (32 + m.mallocStackNeed) m.freeStackNeed))
    hcode signalMsgComputeMac_decompiled signalMsgComputeMac_all64 rfl rfl rfl rfl
    ⟨fun _ => rfl, fun _ _ => rfl⟩
    (cm_callees_ok F m hpl rt hcore hcrypto hrt hm hsha256 hmemcpy hmemset) ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _
      (Nat.lt_of_lt_of_le (by decide : 0 < 4640) (Nat.le_max_left _ _)))
  -- Prove `IRFnOkAllocaBoundsMod16`
  intro ab args hab
  have habBnd : (ab 0).toNat + 400 ≤ USER_VA_LIMIT := (hab.1 0 400 (by rfl)).2
  have hab16 : (ab 0).toNat % 16 = 0 := by simpa using hab.2 0 0 (by rfl)
  have hpack_body :
      (∀ (a0 a1 a2 a3 a4 a5 a6 : BitVec 64),
        IRReaches signalMsgComputeMacIR (cmCallees F m) ab
          (fun rv => VDec.Lift.abiCallPost spec [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] 1 rv ∗
            VDec.IR.allocasUninit ab signalMsgComputeMacIR.allocas 0)
          0 [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6]
          (VDec.Lift.abiCallPre spec 7 [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] ∗
            VDec.IR.allocasUninit ab signalMsgComputeMacIR.allocas 0)
          (tailPost := VDec.Lift.abiCallPost spec [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] 1)) →
      IRReaches signalMsgComputeMacIR (cmCallees F m) ab
        (fun rv => VDec.Lift.abiCallPost spec args 1 rv ∗ VDec.IR.allocasUninit ab signalMsgComputeMacIR.allocas 0)
        0 args
        (VDec.Lift.abiCallPre spec 7 args ∗ VDec.IR.allocasUninit ab signalMsgComputeMacIR.allocas 0)
        (tailPost := VDec.Lift.abiCallPost spec args 1) := by
    intro hmain
    cases hpack : VDec.Lift.packArgsAux {} 0 7 args with
    | none =>
      change IRReaches signalMsgComputeMacIR (cmCallees F m) ab _ 0 args
        (Option.elim (VDec.Lift.packArgsAux {} 0 7 args) ⌜False⌝ spec.pre ∗ _) _
      rw [hpack]; exact IRReaches.pure_left fun h => False.elim h
    | some _ =>
      rcases args with _ | ⟨v0, r1⟩; · simp [VDec.Lift.packArgsAux] at hpack
      cases v0 <;> try simp [VDec.Lift.packArgsAux] at hpack
      rcases r1 with _ | ⟨v1, r2⟩; · simp [VDec.Lift.packArgsAux] at hpack
      cases v1 <;> try simp [VDec.Lift.packArgsAux] at hpack
      rcases r2 with _ | ⟨v2, r3⟩; · simp [VDec.Lift.packArgsAux] at hpack
      cases v2 <;> try simp [VDec.Lift.packArgsAux] at hpack
      rcases r3 with _ | ⟨v3, r4⟩; · simp [VDec.Lift.packArgsAux] at hpack
      cases v3 <;> try simp [VDec.Lift.packArgsAux] at hpack
      rcases r4 with _ | ⟨v4, r5⟩; · simp [VDec.Lift.packArgsAux] at hpack
      cases v4 <;> try simp [VDec.Lift.packArgsAux] at hpack
      rcases r5 with _ | ⟨v5, r6⟩; · simp [VDec.Lift.packArgsAux] at hpack
      cases v5 <;> try simp [VDec.Lift.packArgsAux] at hpack
      rcases r6 with _ | ⟨v6, r7⟩; · simp [VDec.Lift.packArgsAux] at hpack
      cases v6 <;> try simp [VDec.Lift.packArgsAux] at hpack
      rcases r7 with _ | ⟨_, _⟩; · exact hmain _ _ _ _ _ _ _
      simp [VDec.Lift.packArgsAux] at hpack
  refine hpack_body (fun a0 a1 a2 a3 a4 a5 a6 => ?_)
  ir_abi_simp
  dsimp only [VDec.IR.allocasUninit, signalMsgComputeMacIR, spec, computeMacSpec]
  ir_pure_left ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hsret48, hkeyNw, hmsgNw, hmsgMax, hphys, hslots⟩
  subst a0 a1 a2 a3 a4 a5
  let sp := ab 0
  set key := keyToBytes32 macKey
  have hkeyLen : key.length = 32 := by simp [key, keyToBytes32]
  have h0_f := ab_off_facts hab16 habBnd 0 144 (by pm_omega)
  have h64_f := ab_off_facts hab16 habBnd 64 32 (by pm_omega)
  have h144_f := ab_off_facts hab16 habBnd 144 152 (by pm_omega)
  -- `b0`: `32 != 32` is false -> `b1`
  ir_blk signalMsgComputeMac_ir_0
  ir_branch_bv hne32; · exact Bool.noConfusion hne32
  -- `b1`: split `sp` into `[144, 152, 104]` and call `hmac_new_from_slice`
  ir_alloca_split sp, [144, 152, 104]
  ir_blk signalMsgComputeMac_ir_1
  ir_call (hmacNewFromSliceSpec F (m.Heap physAvail slotsAvail) (sp + 144#64) macKeyPtr dqKey key) with _r_hm
  swap
  · exact ⟨rfl, rfl, by simp [hkeyLen], h144_f.2.2 (by decide), h144_f.2.1,
      by simpa [hkeyLen] using hkeyNw, by pm_omega⟩
  dsimp only [HmacSha256Own, HmacSha256At]; ir_exists bufPad0; ir_pure_left ⟨_, _, hpad0⟩
  have hpad0' : bufPad0.length = 63 := by simpa using hpad0
  ir_steps
  ir_branch_bv htag1; · exact Bool.noConfusion htag1
  -- `b2`: copy 144B `Hmac<Sha256>` from `sp + 152` to `sp + 0`, reclaim `sp + 144..296`, serialize `senderIk`
  ir_alloca_split sp, [16, 32, 32, 16, 32, 16]
  set hm0Bs := hmacSha256Bytes F key [] bufPad0
  have hhm0Len : hm0Bs.length = 144 := hmacSha256Bytes_length F key [] bufPad0 hpad0
  have hsplit152 : ptsTo (sp + 144#64 + 8#64) .full hm0Bs =
      (ptsTo (sp + 152#64) .full (leBytes128 (word128OfBytesLE hm0Bs 0)) ∗
       ptsTo (sp + 168#64) .full (leBytes128 (word128OfBytesLE hm0Bs 16)) ∗
       ptsTo (sp + 184#64) .full (leBytes128 (word128OfBytesLE hm0Bs 32)) ∗
       ptsTo (sp + 200#64) .full (leBytes128 (word128OfBytesLE hm0Bs 48)) ∗
       ptsTo (sp + 216#64) .full (leBytes128 (word128OfBytesLE hm0Bs 64)) ∗
       ptsTo (sp + 232#64) .full (leBytes128 (word128OfBytesLE hm0Bs 80)) ∗
       ptsTo (sp + 248#64) .full (leBytes128 (word128OfBytesLE hm0Bs 96)) ∗
       ptsTo (sp + 264#64) .full (leBytes128 (word128OfBytesLE hm0Bs 112)) ∗
       ptsTo (sp + 280#64) .full (leBytes128 (word128OfBytesLE hm0Bs 128))) := by
    rw [show sp + 144#64 + 8#64 = sp + 152#64 by fast_bv]
    conv_lhs => rw [bytes144_chunks9 hm0Bs hhm0Len]; simp only [List.append_assoc]
    repeat (rw [ptsTo_append (by simp [AtomSep.Pure.leBytes128_length]), AtomSep.Pure.leBytes128_length])
    rw [show sp + 152#64 + 16#64 = sp + 168#64 by fast_bv,
      show sp + 168#64 + 16#64 = sp + 184#64 by fast_bv,
      show sp + 184#64 + 16#64 = sp + 200#64 by fast_bv,
      show sp + 200#64 + 16#64 = sp + 216#64 by fast_bv,
      show sp + 216#64 + 16#64 = sp + 232#64 by fast_bv,
      show sp + 232#64 + 16#64 = sp + 248#64 by fast_bv,
      show sp + 248#64 + 16#64 = sp + 264#64 by fast_bv,
      show sp + 264#64 + 16#64 = sp + 280#64 by fast_bv]
  rw [hsplit152]
  ir_blk signalMsgComputeMac_ir_2
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
  ir_sep_rw [Entails.of_eq (merge_bytes144_9 sp hm0Bs hhm0Len)]
  ir_sep_rw [Entails.of_eq hsplit152.symm]
  ir_sep_rw [ptsTo_demote_eq (sp + 144#64) (leBytes64 0#64) (AtomSep.Pure.leBytes64_length _)]
  ir_sep_rw [ptsTo_demote_eq (sp + 144#64 + 8#64) hm0Bs hhm0Len]
  ir_alloca_reclaim (sp + 144#64), 256, [8, 144, 104]
  ir_sep_rw [Entails.of_eq (hmacBytes_split_nil F sp .full key bufPad0 (by simpa using h0_f.2.1) hpad0')]
  dsimp only [IdentityKeyAt]
  ir_call (publicKeySerializeSpec m senderIkPtr dqS senderIk.publicKey physAvail slotsAvail) with sPtr sLen
  swap
  · exact ⟨rfl, by pm_omega, by pm_omega⟩
  set sBs := senderIk.publicKey.serialize
  have hsLen : sBs.length = 33 := by simp [sBs, PublicKey.serialize]
  dsimp only [BoxSliceRegsOwn]; simp only [hsLen, show ¬(33 = 0) by decide, ↓reduceIte]
  ir_pure_left ⟨_, hsPtrNe, hsPtrBnd, hsLenEq⟩; subst hsLenEq
  ir_steps
  -- `33 ≥ 64 - 0` is false -> `b3`
  ir_branch_bv hcs1; · exact Bool.noConfusion hcs1
  -- `b3`: copy 33B `sBs` into `sp + 0..33`, set `pos = 33` -> `b11`
  ir_sep_rw [demote_take_at sp bufPad0 33 (by pm_omega) (by pm_omega)]
  ir_blk signalMsgComputeMac_ir_3
  rw [show BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (0#8 : BitVec 8)) = 0#64 by decide, BitVec.add_zero]
  ir_call (memcpyUninitSpec .full sBs) with _r_mc1
  swap
  · exact ⟨by simp [hsLen], by have := h0_f.2.1; simp; pm_omega, by simp; pm_omega⟩
  ir_steps
  ir_branch_bv hnz1; swap; · exact Bool.noConfusion hnz1
  -- `b11`: dealloc `sPtr` -> `b12`
  ir_sep_rw [ptsTo_demote_eq sPtr sBs hsLen]
  ir_blk signalMsgComputeMac_ir_11
  ir_call (freeBlockBudgetSpec m.Heap m.Block sPtr 33 (physAvail - mallocPhysCost 33) (slotsAvail - mallocSlotsCost 33) m.freeStackNeed)
  ir_steps
  -- `b12`: serialize `receiverIk` -> `(rPtr, 33)`, `33 ≥ 64 - 33 = 31` is true -> `b16`
  set pa1 := physAvail - mallocPhysCost 33 + freePhysRefund 33
  set sa1 := slotsAvail - mallocSlotsCost 33
  ir_blk signalMsgComputeMac_ir_12
  ir_call (publicKeySerializeSpec m receiverIkPtr dqR receiverIk.publicKey pa1 sa1) with rPtr rLen
  swap
  · exact ⟨rfl, by dsimp only [pa1]; pm_omega, by dsimp only [sa1]; pm_omega⟩
  set rBs := receiverIk.publicKey.serialize
  have hrLen : rBs.length = 33 := by simp [rBs, PublicKey.serialize]
  dsimp only [BoxSliceRegsOwn]; simp only [hrLen, show ¬(33 = 0) by decide, ↓reduceIte]
  ir_pure_left ⟨_, hrPtrNe, hrPtrBnd, hrLenEq⟩; subst hrLenEq
  ir_steps
  ir_branch_bv hcs2; swap; · exact Bool.noConfusion hcs2
  -- `b16`: `pos = 33 ≠ 0` -> `b17`
  ir_blk signalMsgComputeMac_ir_16
  ir_branch_bv hz2; · exact Bool.noConfusion hz2
  -- `b17`: copy first 31B of `rBs` to `sp + 33..64`, compress `blk0 = sBs ++ rBs.take 31`, set `pos = 0` -> `b18`
  have hrSplit : ptsTo rPtr .full rBs = (ptsTo rPtr .full (rBs.take 31) ∗ ptsTo (rPtr + 31#64) .full (rBs.drop 31)) := by
    conv_lhs => rw [← List.take_append_drop 31 rBs]
    rw [ptsTo_append (by simp [hrLen]), List.length_take_of_le (by pm_omega)]
  have hdem31 : (ptsTo (sp + 33#64) .full (bufPad0.drop 33) ∗ ptsToU8 (sp + 63#64) .full 33#8) ⊢
      |==> ptsToUninit (sp + 33#64) 31 := by
    unfold ptsToU8
    rw [show sp + 63#64 = sp + 33#64 + 30#64 by fast_bv,
        ptsTo_merge_at (sp + 33#64) .full _ _ 30 (by simp [hpad0']) (by simp)]
    exact ptsTo_demote_eq (sp + 33#64) _ (by simp [hpad0'])
  ir_sep_rw [hdem31]
  rw [hrSplit]
  ir_blk signalMsgComputeMac_ir_17
  rw [show BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.truncate 32 (0 : BitVec 64) + BitVec.truncate 32 (33 : BitVec 64)))) = 33#64 by decide,
      show (BitVec.zeroExtend 64 64#32 - 33#64 : BitVec 64) = 31#64 by decide]
  ir_call (memcpyUninitSpec .full (rBs.take 31)) with _r_mc2
  swap
  · exact ⟨by simp [hrLen], by have h33 := (ab_off_facts hab16 habBnd 33 31 (by pm_omega)).1; have := h0_f.2.1; simp; pm_omega, by simp; pm_omega⟩
  set blk0 := sBs ++ rBs.take 31
  have hblk0_64 : blk0.length = 64 := by simp [blk0, hsLen, hrLen]
  have hm_blk0 : (ptsTo sp .full sBs ∗ ptsTo (sp + 33#64) .full (rBs.take 31)) = ptsTo sp .full blk0 := by
    rw [ptsTo_merge_at sp .full sBs (rBs.take 31) 33 hsLen (by simp [hrLen])]
  ir_sep_rw [Entails.of_eq hm_blk0]
  ir_steps
  ir_call (sha256CompressBlocksCallSpec F 4096 (m.Heap (pa1 - mallocPhysCost 33) (sa1 - mallocSlotsCost 33))
    (sp + 64#64) sp .full (F sha256IV (hmacIpadBlock F key)) 1 blk0) with _r_c0
  swap
  · exact ⟨rfl, rfl, rfl, by decide, by decide, by simpa using hblk0_64,
      h64_f.2.2 (by decide), h64_f.2.1, by have := h0_f.2.1; dsimp only [sp] at *; simp [hblk0_64]; pm_omega⟩
  rw [chunks64_exact_one blk0 hblk0_64, List.foldl_cons, List.foldl_nil]
  have hblk0_s : ptsTo sp .full blk0 = (ptsTo sp .full (blk0.take 2) ∗
      ptsTo (sp + 2#64) .full ((blk0.drop 2).take 61) ∗ ptsTo (sp + 63#64) .full (blk0.drop 63)) := by
    have heq : blk0 = blk0.take 2 ++ ((blk0.drop 2).take 61 ++ blk0.drop 63) := by
      rw [show (blk0.drop 2).take 61 ++ blk0.drop 63 = blk0.drop 2 by
        rw [show blk0.drop 63 = (blk0.drop 2).drop 61 by simp [List.drop_drop], List.take_append_drop],
        List.take_append_drop]
    conv_lhs => rw [heq]
    rw [ptsTo_append (by simp [hblk0_64]), List.length_take_of_le (by pm_omega : 2 ≤ blk0.length),
        ptsTo_append (by simp [hblk0_64]), List.length_take_of_le (by simp [hblk0_64]),
        show sp + 2#64 + 61#64 = sp + 63#64 by fast_bv]
  rw [hblk0_s]
  ir_sep_rw [ptsTo_demote_eq (sp + 63#64) (blk0.drop 63) (by simp [hblk0_64] : (blk0.drop 63).length = 1)]
  ir_steps
  -- `b18`: `2 >>> 6 == 0` -> `b20`
  ir_blk signalMsgComputeMac_ir_18
  ir_branch_bv hq0; swap; · exact Bool.noConfusion hq0
  -- `b20`: store `pos = 2`, copy remaining 2 bytes `rBs.drop 31` to `sp + 0..2` -> `b21`
  ir_sep_rw [ptsTo_demote_eq sp (blk0.take 2) (by simp [hblk0_64] : (blk0.take 2).length = 2)]
  ir_blk signalMsgComputeMac_ir_20
  rw [show ((33#64 - 31#64) &&& 63#64 : BitVec 64) = 2#64 by decide,
      show ((33#64 - 31#64) &&& 9223372036854775744#64 : BitVec 64) = 0#64 by decide,
      BitVec.add_zero]
  ir_call (memcpyUninitSpec .full (rBs.drop 31)) with _r_mc3
  swap
  · exact ⟨by simp [hrLen], by have := h0_f.2.1; simp; pm_omega, by
      have h31 : (rPtr + 31#64).toNat = rPtr.toNat + 31 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega), Nat.mod_eq_of_lt (by pm_omega)]
      simp; pm_omega⟩
  ir_steps
  -- `b21`: rejoin `rBs`, dealloc `rPtr`, load `pos = 2`, branch on `msg.length < 62`
  ir_sep_rw [Entails.of_eq hrSplit.symm]
  ir_sep_rw [ptsTo_demote_eq rPtr rBs hrLen]
  ir_blk signalMsgComputeMac_ir_21
  ir_call (freeBlockBudgetSpec m.Heap m.Block rPtr 33 (pa1 - mallocPhysCost 33) (sa1 - mallocSlotsCost 33) m.freeStackNeed)
  ir_steps
  set ids66 := (macIds senderIk receiverIk).toList
  have hids66_eq : ids66 = sBs ++ rBs := rfl
  have hids66_len : ids66.length = 66 := by simp [hids66_eq, hsLen, hrLen]
  have hids66_take : ids66.take 64 = blk0 := by
    rw [hids66_eq, List.take_append, List.take_of_length_le (by pm_omega : sBs.length ≤ 64), hsLen]
  have hids66_drop : ids66.drop 64 = rBs.drop 31 := by
    rw [hids66_eq, List.drop_append, List.drop_of_length_le (l := sBs) (by pm_omega), List.nil_append, hsLen]
  set pad61 := (blk0.drop 2).take 61
  have hpad61 : pad61.length = 61 := by simp [pad61, hblk0_64]
  have hpa_fin : pa1 - mallocPhysCost 33 + freePhysRefund 33 = computeMacPhysAfter physAvail := rfl
  have hsa_fin : sa1 - mallocSlotsCost 33 = computeMacSlotsAfter slotsAvail := by
    unfold computeMacSlotsAfter; dsimp only [sa1]; pm_omega
  rw [hpa_fin, hsa_fin, hx6, AtomSep.conditionHolds_CC_subPState]
  -- Shared wrapper into `cm_finalize_b27`
  have hfin : ∀ (padFin : List (BitVec 8)),
      padFin.length = 63 - (ids66 ++ msg).length % 64 →
      IRReaches signalMsgComputeMacIR (cmCallees F m) ab
        (fun rv => VDec.Lift.abiCallPost spec
          [.i64 sretPtr, .i64 senderIkPtr, .i64 receiverIkPtr, .i64 macKeyPtr, .i64 32#64,
           .i64 msgPtr, .i64 (BitVec.ofNat 64 msg.length)] 1 rv ∗
          VDec.IR.allocasUninit ab signalMsgComputeMacIR.allocas 0)
        27 [.i64 sretPtr]
        (IdentityKeyAt senderIkPtr dqS senderIk ∗ IdentityKeyAt receiverIkPtr dqR receiverIk ∗
          ptsTo macKeyPtr dqKey key ∗ ptsTo msgPtr dqMsg msg ∗ ptsToUninit sretPtr 48 ∗
          ptsTo sp .full (hmacSha256Bytes F key (ids66 ++ msg) padFin) ∗
          ptsToUninit (sp + 144#64) 256 ∗
          m.Heap (computeMacPhysAfter physAvail) (computeMacSlotsAfter slotsAvail))
        (tailPost := VDec.Lift.abiCallPost spec
          [.i64 sretPtr, .i64 senderIkPtr, .i64 receiverIkPtr, .i64 macKeyPtr, .i64 32#64,
           .i64 msgPtr, .i64 (BitVec.ofNat 64 msg.length)] 1) := by
    intro padFin hpadFin
    refine IRReaches.conseq (by sep_frame) (IRReaches.mono_posts (fun rv => ?_) (fun _ => AtomSep.false_elim _)
      (cm_finalize_b27 F m ab sretPtr key (ids66 ++ msg) padFin
        (computeMacPhysAfter physAvail) (computeMacSlotsAfter slotsAvail)
        (IdentityKeyAt senderIkPtr dqS senderIk ∗ IdentityKeyAt receiverIkPtr dqR receiverIk ∗
          ptsTo macKeyPtr dqKey key ∗ ptsTo msgPtr dqMsg msg)
        hab16 habBnd hpadFin (by simp [hids66_len]; pm_omega)))
    rcases rv with _ | ⟨r0, _ | _⟩
    · exact pure_sepConj_elim_left (by rintro ⟨_, h⟩; cases h)
    · cases r0 with
      | i32 _ | v128 _ | flags _ => exact pure_sepConj_elim_left (by rintro ⟨_, h⟩; cases h)
      | i64 rv0 =>
        refine pure_sepConj_elim_left fun _ => ?_
        simp only [VDec.Lift.abiCallPost, spec, computeMacSpec, computeMac, key, ids66, IdentityKeyAt]
        sep_frame
    · exact pure_sepConj_elim_left (by rintro ⟨_, h⟩; cases h)
  rw [show (BitVec.truncate 8 (BitVec.truncate 32 (2 : BitVec 64)) : BitVec 8) = 2#8 by decide,
      show (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 2#8) : BitVec 64) = 2#64 by decide,
      show (BitVec.zeroExtend 64 64#32 - 2#64 : BitVec 64) = 62#64 by decide]
  by_cases hlt62 : msg.length < 62
  · have hcc_t : decide (BitVec.ofNat 64 msg.length < 62#64) = true := by
      rw [decide_eq_true_eq, BitVec.lt_def, show (62#64 : BitVec 64).toNat = 62 from rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega)]; exact hlt62
    rw [hcc_t]; ir_branch_bv hbr62; swap; · exact Bool.noConfusion hbr62
    -- `b15`: copy `msg` (len < 62) into `sp + 2..2+msg.length`, update `pos = 2 + msg.length` -> `b27`
    have hml : (BitVec.ofNat 64 msg.length).toNat = msg.length := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by pm_omega)
    ir_sep_rw [demote_take_at (sp + 2#64) pad61 msg.length (by pm_omega) (by pm_omega)]
    ir_sep_rw [Entails.of_eq (congrArg (ptsToUninit (sp + 2#64)) hml.symm)]
    ir_blk signalMsgComputeMac_ir_15
    ir_call (memcpyUninitSpec dqMsg msg) with _r_mc4
    swap
    · exact ⟨hml.symm, by have h2 := (ab_off_facts hab16 habBnd 2 62 (by pm_omega)).1; have := h0_f.2.1; pm_omega,
        by rw [hml]; exact hmsgNw⟩
    ir_steps
    have hpos_b : BitVec.truncate 8 (BitVec.truncate 32 2#64 + (BitVec.ofNat 64 msg.length).truncate 32) =
        BitVec.ofNat 8 (2 + msg.length) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [hpos_b]
    have hm_lt62 := merge_hmac_parts7 sp (sp + 2#64) (sp + 63#64) (sp + 64#64) (sp + 96#64)
      (sp + 104#64) (sp + 136#64) (rBs.drop 31) (msg ++ pad61.drop msg.length) (BitVec.ofNat 8 (2 + msg.length))
      (F (F sha256IV (hmacIpadBlock F key)) blk0) 2#64 (F sha256IV (hmacOpadBlock F key))
      (hmacSha256Bytes F key (ids66 ++ msg) (pad61.drop msg.length))
      (by simp [hrLen]) (by simp [hpad61]; pm_omega) rfl rfl rfl rfl rfl
      (by simpa using h0_f.2.1)
      (by rw [← hids66_drop, ← hmacSha256Bytes_lt62 F key ids66 msg pad61 hids66_len hlt62,
              hids66_take, chunks64_exact_one blk0 hblk0_64]
          simp only [List.foldl_cons, List.foldl_nil, List.append_assoc])
    have hm_msg_pad : (ptsTo (sp + 2#64) .full msg ∗
        ptsTo (sp + 2#64 + BitVec.ofNat 64 msg.length) .full (pad61.drop msg.length)) =
        ptsTo (sp + 2#64) .full (msg ++ pad61.drop msg.length) := by
      rw [ptsTo_append (by simp [hpad61]; pm_omega)]
    ir_sep_rw [Entails.of_eq hm_msg_pad]
    ir_sep_rw [Entails.of_eq hm_lt62]
    refine IRReaches.conseq ?_ (hfin (pad61.drop msg.length) (by simp [hpad61, hids66_len]; pm_omega))
    dsimp only [IdentityKeyAt]; sep_frame
  · have hge62 : 62 ≤ msg.length := by pm_omega
    have hcc_f : decide (BitVec.ofNat 64 msg.length < 62#64) = false := by
      rw [decide_eq_false_iff_not, BitVec.lt_def, show (62#64 : BitVec 64).toNat = 62 from rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega)]; pm_omega
    rw [hcc_f]; ir_branch_bv hbr62; · exact Bool.noConfusion hbr62
    -- `b22`: `pos = 2 != 0` -> `b23`
    ir_blk signalMsgComputeMac_ir_22
    ir_branch_bv hz3; · exact Bool.noConfusion hz3
    -- `b23`: copy first 62B of `msg` into `sp + 2..64`, compress `blk1`, set `pos = 0` -> `b24`
    have hmsgSplit : ptsTo msgPtr dqMsg msg =
        (ptsTo msgPtr dqMsg (msg.take 62) ∗ ptsTo (msgPtr + 62#64) dqMsg (msg.drop 62)) := by
      conv_lhs => rw [← List.take_append_drop 62 msg]
      rw [ptsTo_append (by rw [List.length_take_of_le hge62, List.length_drop]; pm_omega), List.length_take_of_le hge62]
    have hdem62 : (ptsTo (sp + 2#64) .full pad61 ∗ ptsToU8 (sp + 63#64) .full 2#8) ⊢
        |==> ptsToUninit (sp + 2#64) 62 := by
      unfold ptsToU8
      rw [show sp + 63#64 = sp + 2#64 + 61#64 by fast_bv,
          ptsTo_merge_at (sp + 2#64) .full pad61 [2#8] 61 hpad61 (by simp)]
      exact ptsTo_demote_eq (sp + 2#64) _ (by simp [hpad61] : (pad61 ++ [2#8]).length = 62)
    ir_sep_rw [hdem62]
    ir_sep_rw [Entails.of_eq hmsgSplit]
    ir_blk signalMsgComputeMac_ir_23
    ir_call (memcpyUninitSpec dqMsg (msg.take 62)) with _r_mc5
    swap
    · exact ⟨by simp [List.length_take_of_le hge62],
        by have h2 := (ab_off_facts hab16 habBnd 2 62 (by pm_omega)).1; have := h0_f.2.1; simp; pm_omega, by simp; pm_omega⟩
    set blk1 := rBs.drop 31 ++ msg.take 62
    have hblk1_64 : blk1.length = 64 := by simp [blk1, hrLen, List.length_take_of_le hge62]
    have hm_blk1 : (ptsTo sp .full (rBs.drop 31) ∗ ptsTo (sp + 2#64) .full (msg.take 62)) =
        ptsTo sp .full blk1 := by
      rw [ptsTo_merge_at sp .full (rBs.drop 31) (msg.take 62) 2 (by simp [hrLen]) (by simp [List.length_take_of_le hge62])]
    ir_sep_rw [Entails.of_eq hm_blk1]
    ir_steps
    ir_call (sha256CompressBlocksCallSpec F 4096
      (m.Heap (computeMacPhysAfter physAvail) (computeMacSlotsAfter slotsAvail))
      (sp + 64#64) sp .full (F (F sha256IV (hmacIpadBlock F key)) blk0) 1 blk1) with _r_c1
    swap
    · exact ⟨rfl, rfl, rfl, by decide, by decide, by simpa using hblk1_64,
        h64_f.2.2 (by decide), h64_f.2.1, by have := h0_f.2.1; dsimp only [sp] at *; simp [hblk1_64]; pm_omega⟩
    rw [chunks64_exact_one blk1 hblk1_64, List.foldl_cons, List.foldl_nil]
    have hblk1_63 : ptsTo sp .full blk1 =
        (ptsTo sp .full (blk1.take 63) ∗ ptsTo (sp + 63#64) .full (blk1.drop 63)) := by
      conv_lhs => rw [← List.take_append_drop 63 blk1]
      rw [ptsTo_append (by simp [hblk1_64]), List.length_take_of_le (by pm_omega : 63 ≤ blk1.length)]
    rw [hblk1_63]
    ir_sep_rw [ptsTo_demote_eq (sp + 63#64) (blk1.drop 63) (by simp [hblk1_64] : (blk1.drop 63).length = 1)]
    ir_steps
    -- `b24`: split `tail = msg.drop 62` into `q = tail.length / 64` blocks + `r = tail.length % 64` remainder
    set tail := msg.drop 62
    have htailLen : tail.length = msg.length - 62 := List.length_drop
    set q := tail.length / 64
    set r := tail.length % 64
    have hsub62 : BitVec.ofNat 64 msg.length - 62#64 = BitVec.ofNat 64 tail.length := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, BitVec.toNat_ofNat]; pm_omega)]
      simp [BitVec.toNat_ofNat, htailLen]; pm_omega
    ir_blk signalMsgComputeMac_ir_24
    rw [hsub62, bv_lsr6_eq (by pm_omega : tail.length < 2 ^ 60),
        bv_and_align64_eq (by pm_omega : tail.length < 2 ^ 60),
        bv_and_mod64_eq (by pm_omega : tail.length < 2 ^ 60)]
    set stAfterBlk1 := F (F (F sha256IV (hmacIpadBlock F key)) blk0) blk1
    -- Shared `b26` continuation after optional `b25` bulk compression
    have hb26 : IRReaches signalMsgComputeMacIR (cmCallees F m) ab
        (fun rv => VDec.Lift.abiCallPost spec
          [.i64 sretPtr, .i64 senderIkPtr, .i64 receiverIkPtr, .i64 macKeyPtr, .i64 32#64,
           .i64 msgPtr, .i64 (BitVec.ofNat 64 msg.length)] 1 rv ∗
          VDec.IR.allocasUninit ab signalMsgComputeMacIR.allocas 0)
        26 [.i64 (msgPtr + 62#64), .i64 (BitVec.ofNat 64 (64 * q)), .i64 (BitVec.ofNat 64 r), .i64 sretPtr]
        (IdentityKeyAt senderIkPtr dqS senderIk ∗ IdentityKeyAt receiverIkPtr dqR receiverIk ∗
          ptsTo macKeyPtr dqKey key ∗ ptsTo msgPtr dqMsg (msg.take 62) ∗
          ptsTo (msgPtr + 62#64) dqMsg (tail.take (64 * q)) ∗
          ptsTo (msgPtr + 62#64 + BitVec.ofNat 64 (64 * q)) dqMsg (tail.drop (64 * q)) ∗
          ptsToUninit sretPtr 48 ∗
          ptsTo sp .full (blk1.take 63) ∗ ptsToU8 (sp + 63#64) .full 0#8 ∗
          ptsTo (sp + 64#64) .full (shaStateBytes ((chunks64 (tail.take (64 * q))).foldl F stAfterBlk1)) ∗
          ptsToU64 (sp + 96#64) .full (3#64 + BitVec.ofNat 64 q) ∗
          ptsTo (sp + 104#64) .full (shaStateBytes (F sha256IV (hmacOpadBlock F key))) ∗
          ptsToU64 (sp + 136#64) .full 1#64 ∗
          ptsToUninit (sp + 144#64) 256 ∗
          m.Heap (computeMacPhysAfter physAvail) (computeMacSlotsAfter slotsAvail))
        (tailPost := VDec.Lift.abiCallPost spec
          [.i64 sretPtr, .i64 senderIkPtr, .i64 receiverIkPtr, .i64 macKeyPtr, .i64 32#64,
           .i64 msgPtr, .i64 (BitVec.ofNat 64 msg.length)] 1) := by
      have hr64 : r < 64 := Nat.mod_lt _ (by decide)
      have hq64 : 64 * q ≤ tail.length := Nat.mul_div_le _ _
      have hqr : 64 * q + r = tail.length := Nat.div_add_mod _ _
      have hrl : (BitVec.ofNat 64 r).toNat = r := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by pm_omega)
      ir_sep_rw [demote_take_at sp (blk1.take 63) r (by simp [hblk1_64]; pm_omega) (by simp [hblk1_64])]
      ir_sep_rw [Entails.of_eq (congrArg (ptsToUninit sp) hrl.symm)]
      ir_blk signalMsgComputeMac_ir_26
      ir_call (memcpyUninitSpec dqMsg (tail.drop (64 * q))) with _r_mc6
      swap
      · exact ⟨by rw [List.length_drop, hrl]; pm_omega,
          by have := h0_f.2.1; rw [hrl]; pm_omega,
          by
            by_cases hr0 : r = 0
            · rw [hrl, hr0]; exact Nat.le_of_lt (BitVec.isLt _)
            · have h1 : (msgPtr + 62#64).toNat = msgPtr.toNat + 62 := by
                rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega : 62 < 2 ^ 64),
                  Nat.mod_eq_of_lt (by pm_omega)]
              have h62q : (msgPtr + 62#64 + BitVec.ofNat 64 (64 * q)).toNat = msgPtr.toNat + 62 + 64 * q := by
                rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega : 64 * q < 2 ^ 64),
                  Nat.mod_eq_of_lt (by pm_omega)]
              rw [h62q, hrl]; pm_omega⟩
      ir_steps
      have hpos_r : BitVec.truncate 8 ((BitVec.ofNat 64 r).truncate 32) = BitVec.ofNat 8 r := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.truncate_eq_setWidth, BitVec.toNat_ofNat]
      rw [hpos_r]
      -- Rejoin `msg` from `msg.take 62`, `tail.take (64 * q)`, `tail.drop (64 * q)`
      have hrejoin_tail : (ptsTo (msgPtr + 62#64) dqMsg (tail.take (64 * q)) ∗
          ptsTo (msgPtr + 62#64 + BitVec.ofNat 64 (64 * q)) dqMsg (tail.drop (64 * q))) =
          ptsTo (msgPtr + 62#64) dqMsg tail := by
        rw [ptsTo_merge_at (msgPtr + 62#64) dqMsg _ _ (64 * q)
          (by rw [List.length_take_of_le hq64]) (by rw [List.length_drop]; pm_omega),
          List.take_append_drop]
      ir_sep_rw [Entails.of_eq hrejoin_tail]
      ir_sep_rw [Entails.of_eq hmsgSplit.symm]
      set padRem := (blk1.take 63).drop r
      have hpadRem : padRem.length = 63 - r := by simp [padRem, hblk1_64]
      have hm_ge62 := merge_hmac_parts7 sp (sp + BitVec.ofNat 64 r) (sp + 63#64) (sp + 64#64) (sp + 96#64)
        (sp + 104#64) (sp + 136#64) (tail.drop (64 * q)) padRem (BitVec.ofNat 8 r)
        ((chunks64 (tail.take (64 * q))).foldl F stAfterBlk1) (3#64 + BitVec.ofNat 64 q)
        (F sha256IV (hmacOpadBlock F key))
        (hmacSha256Bytes F key (ids66 ++ msg) padRem)
        (by rw [List.length_drop]; exact congrArg (fun k => sp + BitVec.ofNat 64 k) (by pm_omega))
        (by rw [hpadRem, List.length_drop]; pm_omega)
        rfl rfl rfl rfl rfl
        (by simpa using h0_f.2.1)
        (by rw [← hmacSha256Bytes_ge62 F key ids66 msg padRem hids66_len hge62]
            dsimp only [stAfterBlk1, blk1]
            rw [← hids66_drop, ← hids66_take, chunks64_exact_one (ids66.take 64) (by simp [hids66_len])]
            simp only [List.foldl_cons, List.foldl_nil]; rfl)
      ir_sep_rw [Entails.of_eq hm_ge62]
      refine IRReaches.conseq ?_ (hfin padRem (by rw [hpadRem]; simp [hids66_len, r, htailLen]; pm_omega))
      sep_frame
    have htailSplit := ptsTo_split_64mul (msgPtr + 62#64) dqMsg tail (by pm_omega)
    by_cases hq_zero : q = 0
    · have hqz : (BitVec.ofNat 64 q == 0#64) = true := by rw [hq_zero]; decide
      rw [hqz]; ir_branch_bv hbrq; swap; · exact Bool.noConfusion hbrq
      ir_sep_rw [Entails.of_eq htailSplit]
      refine IRReaches.conseq ?_ hb26
      have hch_nil : chunks64 (tail.take (64 * q)) = [] := by simp [hq_zero, chunks64]
      rw [hch_nil, List.foldl_nil, show tail.length / 64 = q from rfl, hq_zero,
          show (3#64 + BitVec.ofNat 64 0 : BitVec 64) = 3#64 by decide]
      dsimp only [IdentityKeyAt]; sep_frame
    · have hqnz : (BitVec.ofNat 64 q == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega : q < 2 ^ 64),
          show (0#64 : BitVec 64).toNat = 0 from rfl] at this; pm_omega
      rw [hqnz]; ir_branch_bv hbrq; · exact Bool.noConfusion hbrq
      ir_sep_rw [Entails.of_eq htailSplit]
      ir_blk signalMsgComputeMac_ir_25
      ir_call (sha256CompressBlocksCallSpec F 4096
        (m.Heap (computeMacPhysAfter physAvail) (computeMacSlotsAfter slotsAvail))
        (sp + 64#64) (msgPtr + 62#64) dqMsg stAfterBlk1 q (tail.take (64 * q))) with _r_cq
      swap
      · exact ⟨rfl, rfl, rfl, by pm_omega, by pm_omega, by rw [List.length_take_of_le (by pm_omega)],
          h64_f.2.2 (by decide), h64_f.2.1, by
            rw [List.length_take_of_le (by pm_omega)]
            have h62 : (msgPtr + 62#64).toNat = msgPtr.toNat + 62 := by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega), Nat.mod_eq_of_lt (by pm_omega)]
            pm_omega⟩
      ir_steps
      refine IRReaches.conseq ?_ hb26
      dsimp only [IdentityKeyAt]; sep_frame

/-- `P036`: `SignalMessage::compute_mac` satisfies `computeMacSpec` (`0-sorry`). -/
theorem compute_mac_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (sretPtr senderIkPtr receiverIkPtr macKeyPtr msgPtr : BitVec 64)
    (dqS dqR dqKey dqMsg : Dfrac)
    (senderIk receiverIk : IdentityKey) (macKey : BitVec 256) (msg : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsha256 : ∀ pa sa stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr computeMacAtom.id) ctx
      (computeMacSpec F m sretPtr senderIkPtr receiverIkPtr macKeyPtr msgPtr
        dqS dqR dqKey dqMsg senderIk receiverIk macKey msg physAvail slotsAvail) :=
  compute_mac_atom_of_code_ok F m sretPtr senderIkPtr receiverIkPtr macKeyPtr msgPtr
    dqS dqR dqKey dqMsg senderIk receiverIk macKey msg physAvail slotsAvail
    hpl rt hcore hcrypto (Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel))
    hrt hm hsha256 hmemcpy hmemset

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg3

