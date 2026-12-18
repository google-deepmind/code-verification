/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import Lean
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.RatchetDefs
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
/-!
# `message_decrypt_prekey` Stage A Part 2a (`Cli.HandshakeDecryptPrekeyFront2a`)
Proves `mdp_ppi_ok_at_1600` (`+0x1600 -> +0x16b4`), string error bridges (`+0x09b8`, `+0x12c4`),
and `promote_matching_session` + `remote_identity_key` (`+0x0830..+0x108c`) for
`messageDecryptPrekeyClosureAtom` in [LibsignalBinary](../../../README.md).
-/
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved StackBelow Reaches emp regsOwn ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit emp_sepConj sepConj_emp sepConj_assoc sepConj_mono_left sepConj_mono_right sepExists_elim sepExists_intro sepExists_sepConj_left pure_sepConj_elim_left pure_sepConj_intro_left sepImp_intro ptsTo_append)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress PublicKey IdentityKey SignalProtocolError)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (lanon_f338034f43cf1bed19add95adef97012_83Atom lanon_f338034f43cf1bed19add95adef97012_86Atom)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord resultOkNeg2Word speTagBaseWord isSpeCopyTag SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn RustVecU8Own PublicKeyAt IdentityKeyAt ProtoSessionData SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PreKeySignalMessageOwn PollReadyVecResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (signedPreKeyStoreVtAtom)
open LibsignalBinary.Proofs.Cli.ParseAlloc (strToOwnedSpec_frameX16 strToOwnedSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (decodeIdentityKey BoxSliceRegsOwn RemoteIkResultOwn PromoteMatchingResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (publicKeyEqSpec_frameX16 publicKeyEqSpec_frameX30 publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (sessionStateRemoteIkSpec_frameX16 sessionStateRemoteIkSpec_frameX30 sessionRecordPromoteMatchingSpec_frameX16 sessionRecordPromoteMatchingSpec_frameX30)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (checkSubCodeAtom shiftAtomPl shiftAtomAddr)
open LibsignalBinary.Proofs.Cli.RatchetDefs (mallocPhysCost_le_linear mallocSlotsCost_le_const)
open LibsignalBinary.Proofs.Cli.HandshakeBase (messageDecryptPrekeyClosureAtom str_to_owned_hrm_ok dropGlueProcessPrekeyImplNoopSpec_frameX16 dropGlueProcessPrekeyImplNoopSpec_frameX30 drop_glue_process_prekey_impl_noop_ok)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_hrm_ctx reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (split_ptsTo_word64)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_u8)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (MdpSavedRegs SimdV10To15Eq simdV10To15Eq_step hrm_ctx_lanon_83 hrm_ctx_lanon_86)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (MdpFrontArgs MdpFrontArgsValid MdpArgsBlock MdpPpiEnv MdpErr3558Pre MdpPpiFutErrOwn MdpPpiStackErrOwn regs_eq_of_fields simdV10To15Eq_upd sepImp_mp_swap reaches_pers_extract liftMdpSymOk liftMdpAtomOk reaches_with_mdpSub exit_mdpSub neg1_add1_ne_zero evalBitfield_bfi_8_56 evalBitfield_bfi_32_32 orr_lo32_hi32 split_ptsTo_word32 ptsToU32_pair_u64 word64_append_left spe_withString_sret_wand spe_withString_tail40_words reaches_forget_argsBlock split_uninit mdpWin15b0Atom mdpWin15b0Atom_ok mdp_ppi_err_at_1600)
attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  strToOwnedSpec_frameX16 strToOwnedSpec_frameX30
  dropGlueProcessPrekeyImplNoopSpec_frameX16 dropGlueProcessPrekeyImplNoopSpec_frameX30
  publicKeyEqSpec_frameX16 publicKeyEqSpec_frameX30
  publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30
  sessionStateRemoteIkSpec_frameX16 sessionStateRemoteIkSpec_frameX30
  sessionRecordPromoteMatchingSpec_frameX16 sessionRecordPromoteMatchingSpec_frameX30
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
      if s == "onExit" || s == "pl" || s == "ctx" || s == "F" || s == "K" || s == "m" || s == "B" || s == "R" || s == "ab" || s == "retQ" || s == "abortPre" || s == "callocStack" || s == "hk" || s == "block" || s == "heap" || s == "bs" || s == "deps" || s == "mode" || s == "dq" || s == "tailPost" || s == "curM" || s == "curF" || s == "cur" || s == "rest" || s == "rest0" || s == "bp" || s == "sp" || s == "dp" || s == "mp" || s == "bl" || s == "msgPtr" || s == "bufPtrPtr" || s == "slicePtr" || s == "dataPtr" || s == "sretPtr" || s == "srcPtr" || s == "sd" || s == "Frame" || s == "post" || s == "rb" || s == "rb0" || s == "hpl" || s == "hctx" || s == "hrt" || s == "hm" || s == "spF" || s == "storesPtr" || s == "sessPtr" || s == "msgPtr" || s == "addrPtr" || s == "nextPtr" || s == "dqTape" || s == "dqIn" || s == "dqFs" || s == "tape" || s == "entries" || s == "st" || s == "sess" || s == "msg" || s == "addr" || s == "tr" || s == "fp" || s == "abortEnv" || s == "Q" || s == "R" || s == "P" || s == "post" || s == "Frame" then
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
    let lim := min t1aSorted.size 5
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

/-! ## 1. Sub-Atom Windows (`0x0830`, `0x09b8`, `0x100c`, `0x12c4`) & Stage-B Interface -/
@[expose] def mdpWin0830Atom : CodeAtom :=
  { id := { unit := "__mdp_front2", idx := 0x830 }, align := 4
    bytes := [ 0x3943c139#32, 0x94000000#32, 0xaa0003f5#32, 0xaa0103fa#32, 0x910fc3e8#32, 0xaa1703e0#32, 0x2a1903e1#32, 0xaa1503e2#32, 0xaa1a03e3#32, 0x94000000#32, 0xf941fbf7#32, 0xf9004bfb#32, 0xb40002f7#32, 0xf941ffea#32, 0xd28000c8#32, 0xd360fef6#32, 0xf2f00008#32, 0xd360fd58#32, 0x9100390b#32, 0xb400017a#32, 0xaa1503e0#32, 0xaa1a03e1#32, 0x52800022#32, 0xaa1403f5#32, 0xaa0a03f4#32, 0xaa0b03f9#32, 0x94000000#32, 0xaa1903eb#32, 0xaa1403ea#32, 0xaa1503f4#32, 0xf94057f9#32, 0xaa1f03fb#32, 0xaa1f03f5#32, 0x910e03fa#32, 0x14000352#32, 0x394fe3e8#32, 0x360007c8#32, 0xf94057f9#32, 0xb40000ba#32, 0xaa1503e0#32, 0xaa1a03e1#32, 0x52800022#32, 0x94000000#32, 0xf9424260#32, 0xf8418c08#32, 0xb100051f#32, 0x54016ce0#32, 0x910fc3e8#32, 0x94000000#32, 0x394fc3e8#32, 0x910e03fa#32, 0x36003888#32, 0xf94203ea#32, 0xd28000c8#32, 0xb943fff6#32, 0xf2f00008#32, 0xb943fbf7#32, 0xaa1f03fb#32, 0xd360fd58#32, 0x9100390b#32, 0xaa1f03f5#32, 0x14000337#32 ].flatMap leBytes32
    relocs := [ { offset := 0x4, kind := .call26, target := .sym "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize" false, addend := 0 }, { offset := 0x24, kind := .call26, target := .sym "_RNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord24promote_matching_session" false, addend := 0 }, { offset := 0x68, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0xa8, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0xc0, kind := .call26, target := .sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState19remote_identity_key" false, addend := 0 } ] }
set_option maxRecDepth 200000 in
theorem mdpWin0830Atom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpWin0830Atom 0x830 = true := rfl
private #derive_code_word_tree mdpWin0830Atom
@[expose] def mdpWin09b8Atom : CodeAtom :=
  { id := { unit := "__mdp_front2", idx := 0x9b8 }, align := 4
    bytes := [ 0xf94057f9#32, 0xb40000ba#32, 0xaa1503e0#32, 0xaa1a03e1#32, 0x52800022#32, 0x94000000#32, 0xf9423668#32, 0x3943c109#32, 0x71000d3f#32, 0x54002721#32, 0x90000001#32, 0x91000021#32, 0x910fc3e0#32, 0x52800302#32, 0x94000000#32, 0xf94203e8#32, 0xf941ffea#32, 0xaa1f03f5#32, 0xb943f7f6#32, 0xb943f3f7#32, 0x5280007b#32, 0xf9006be8#32, 0xd28000c8#32, 0xd360fd58#32, 0xf2f00008#32, 0x910e03fa#32, 0x9100490b#32, 0x140002f7#32 ].flatMap leBytes32
    relocs := [ { offset := 0x14, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0x28, kind := .adrpHi21, target := .atom { unit := "libsignal_cli_handshake", idx := 101 } 0, addend := 0 }, { offset := 0x2c, kind := .addLo12, target := .atom { unit := "libsignal_cli_handshake", idx := 101 } 0, addend := 0 }, { offset := 0x38, kind := .call26, target := .atom { unit := "libsignal_cli_handshake", idx := 34 } 0, addend := 0 } ] }
set_option maxRecDepth 200000 in
theorem mdpWin09b8Atom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpWin09b8Atom 0x9b8 = true := rfl
private #derive_code_word_tree mdpWin09b8Atom
@[expose] def mdpWin100cAtom : CodeAtom :=
  { id := { unit := "__mdp_front2", idx := 0x100c }, align := 4
    bytes := [ 0xb8472348#32, 0x7947efe9#32, 0xf94207ea#32, 0x394fc7eb#32, 0x794823ec#32, 0xb90933e8#32, 0xf94203e8#32, 0x79126be9#32, 0xf941ffe9#32, 0xf90553ea#32, 0x791553ec#32, 0x3600146b#32, 0xb94933ea#32, 0x79526beb#32, 0x910fc3e1#32, 0xf8076349#32, 0xf94553e9#32, 0xb903f3ea#32, 0xf942366a#32, 0xf807e348#32, 0x795553e8#32, 0x91032140#32, 0x7907ebeb#32, 0xf8086349#32, 0x79081fe8#32, 0x94000000#32, 0x36001280#32, 0xaa1f03fb#32, 0xaa1f03f5#32, 0xaa1f03ea#32, 0x52800057#32, 0x9280002b#32, 0x1400015d#32 ].flatMap leBytes32
    relocs := [ { offset := 0x64, kind := .call26, target := .sym "_RNvXs6_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKeyNtNtCs2kXltWtc1W_4core3cmp9PartialEq2eq" false, addend := 0 } ] }
set_option maxRecDepth 200000 in
theorem mdpWin100cAtom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpWin100cAtom 0x100c = true := rfl
private #derive_code_word_tree mdpWin100cAtom
@[expose] def mdpWin12c4Atom : CodeAtom :=
  { id := { unit := "__mdp_front2", idx := 0x12c4 }, align := 4
    bytes := [ 0x90000001#32, 0x91000021#32, 0x910fc3e0#32, 0x528008c2#32, 0x94000000#32, 0xf94203e8#32, 0xf941ffea#32, 0xaa1f03f5#32, 0xb943f7f6#32, 0xb943f3f7#32, 0x5280007b#32, 0xf9006be8#32, 0xd28000c8#32, 0xd360fd58#32, 0xf2f00008#32, 0x9100490b#32, 0x140000bf#32 ].flatMap leBytes32
    relocs := [ { offset := 0x0, kind := .adrpHi21, target := .atom { unit := "libsignal_cli_handshake", idx := 104 } 0, addend := 0 }, { offset := 0x4, kind := .addLo12, target := .atom { unit := "libsignal_cli_handshake", idx := 104 } 0, addend := 0 }, { offset := 0x10, kind := .call26, target := .atom { unit := "libsignal_cli_handshake", idx := 34 } 0, addend := 0 } ] }
set_option maxRecDepth 200000 in
theorem mdpWin12c4Atom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpWin12c4Atom 0x12c4 = true := rfl
private #derive_code_word_tree mdpWin12c4Atom
/-- `rfl`-aligned with `HandshakeDecryptPrekey3a1.MdpPkoValid`: relates the 20-byte `PreKeyOffsets` payload at `a.futPtr + 0x258` (`+0x16b4`) to `(kyberUsedOpt, opkUsedOpt)`. -/
@[expose] def MdpPko20Match
    (kyberUsedOpt : Option (BitVec 32 × BitVec 32))
    (opkUsedOpt : Option (BitVec 32))
    (pko20 : List (BitVec 8)) : Prop :=
  pko20.length = 20 ∧
  match kyberUsedOpt with
  | none => word32OfBytesLE pko20 0 = 2#32
  | some (kpkId, spkId) =>
    (match opkUsedOpt with
     | none => word32OfBytesLE pko20 0 = 0#32
     | some opkId =>
       word32OfBytesLE pko20 0 = 1#32 ∧ word32OfBytesLE (pko20.drop 4) 0 = opkId) ∧
    word32OfBytesLE (pko20.drop 8) 0 = 1#32 ∧
    word32OfBytesLE (pko20.drop 12) 0 = kpkId ∧
    word32OfBytesLE (pko20.drop 16) 0 = spkId
/-- Stage-B entry spatial state at `+0x16b4#64` matching `HandshakeDecryptPrekey2.mdp_clone_session_from_16b4`. -/
@[expose] def MdpStageBEntryPre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (a : MdpFrontArgs) (rb0 rb : MachineRegs)
    (rem pa sa : Nat) (dqCt : Dfrac) (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (prev : List (List (BitVec 8))) (sd : ProtoSessionData) (pko20 : List (BitVec 8))
    (ctx Frame : SepProp) : SepProp :=
  let spF := rb0.sp - 0xcf0#64
  ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
  ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
  SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd) ∗
  ptsToUninit (a.futPtr + 0x250#64) 8 ∗ ptsTo (a.futPtr + 0x258#64) .full pko20 ∗
  ptsToUninit (a.futPtr + 0x26c#64) 20 ∗ ptsToUninit (a.futPtr + 0x280#64) 24 ∗
  ptsToUninit (a.futPtr + 0x298#64) 20 ∗ ptsToUninit (a.futPtr + 0x2ac#64) 20 ∗
  ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
  PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
  ptsToUninit spF 0xb0 ∗ ptsToU64 (spF + 0xb0#64) .full (a.ctPtr + 0xc8#64) ∗
  ptsToUninit (spF + 0xb8#64) 0xbc8 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
  m.Heap pa sa ∗ Frame
/-! ## 2. Byte / Word Helpers & `mdp_ppi_ok_at_1600` (`+0x1600 -> +0x16b4`) -/
macro "exit_mdp2_to " c:term:max targetOff:term : tactic =>
  `(tactic| (apply exit_mdpSub $c $targetOff; on_goal 1 => (dsimp only [shiftAtomPl, shiftAtomAddr]; simp only [BEq.rfl, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]; try rfl)))
theorem word32_append_left (w : BitVec 32) (rest : List (BitVec 8)) : word32OfBytesLE (leBytes32 w ++ rest) 0 = w := by
  have h : leBytes32 (word32OfBytesLE (leBytes32 w ++ rest) 0) = leBytes32 w := by rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp), List.drop_zero, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  simpa only [AtomSep.Pure.word32OfBytesLE_leBytes32] using congrArg (fun bs => word32OfBytesLE bs 0) h
theorem pair32_word64_bytes (lo hi : BitVec 32) : let w := lo.zeroExtend 64 ||| (hi.zeroExtend 64 <<< 32); w.truncate 32 = lo ∧ (w >>> 32).truncate 32 = hi ∧ leBytes64 w = leBytes32 lo ++ leBytes32 hi := by
  dsimp only
  have hlo : (lo.zeroExtend 64 ||| (hi.zeroExtend 64 <<< 32)).truncate 32 = lo := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi32
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi32,
      show i < 64 by pm_omega, decide_true, Bool.true_and]
    cases lo.getLsbD i <;> rfl
  have hhi : ((lo.zeroExtend 64 ||| (hi.zeroExtend 64 <<< 32)) >>> 32).truncate 32 = hi := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi32
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, hi32, show 32 + i < 64 by pm_omega, show ¬(32 + i < 32) by pm_omega,
      show 32 + i - 32 = i by pm_omega, decide_true, decide_false,
      Bool.true_and, Bool.not_false]
    rw [BitVec.getLsbD_of_ge lo (32 + i) (by pm_omega)]
    simp only [show i < 64 by pm_omega, decide_true, Bool.true_and, Bool.false_or]
  refine ⟨hlo, hhi, ?_⟩
  set w := lo.zeroExtend 64 ||| (hi.zeroExtend 64 <<< 32)
  have hb : leBytes32 (w.truncate 32) ++ leBytes32 ((w >>> 32).truncate 32) = leBytes64 w := by
    unfold leBytes32 leBytes64; simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (apply BitVec.eq_of_getLsbD_eq; intro i hi8;
       simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
         hi8, show i < 32 by pm_omega, show 8 + i < 32 by pm_omega, show 16 + i < 32 by pm_omega,
         show 24 + i < 32 by pm_omega, Nat.zero_add, decide_true, Bool.true_and];
       try (congr 1; pm_omega))
  rw [← hb, hlo, hhi]
theorem pko20_words (d0 d1 d2 d3 d4 : BitVec 32) : let pko := leBytes32 d0 ++ (leBytes32 d1 ++ (leBytes32 d2 ++ (leBytes32 d3 ++ leBytes32 d4))); pko.length = 20 ∧ word32OfBytesLE pko 0 = d0 ∧ word32OfBytesLE (pko.drop 4) 0 = d1 ∧ word32OfBytesLE (pko.drop 8) 0 = d2 ∧ word32OfBytesLE (pko.drop 12) 0 = d3 ∧ word32OfBytesLE (pko.drop 16) 0 = d4 := by
  have hd4 : ∀ (x : BitVec 32) (r : List (BitVec 8)), (leBytes32 x ++ r).drop 4 = r := fun x r => @List.drop_left _ (leBytes32 x) r
  dsimp only; refine ⟨by simp, word32_append_left _ _, ?_, ?_, ?_, ?_⟩
  · rw [hd4]; exact word32_append_left _ _
  · rw [← @List.drop_drop _ 4 4, hd4, hd4]; exact word32_append_left _ _
  · rw [← @List.drop_drop _ 8 4, hd4, ← @List.drop_drop _ 4 4, hd4, hd4]; exact word32_append_left _ _
  · rw [← @List.drop_drop _ 12 4, hd4, ← @List.drop_drop _ 8 4, hd4, ← @List.drop_drop _ 4 4, hd4, hd4]
    simpa only [List.append_nil] using word32_append_left d4 []
theorem spe_copy20_sret_wand (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64) (tail40 : List (BitVec 8)) (hsret : sretPtr.toNat + 48 ≤ 2 ^ 64) (hlen : tail40.length = 40) : emp ⊢ ((ptsToU64 sretPtr .full (speTagBaseWord + 20#64) ∗ ptsTo (sretPtr + 8#64) .full tail40) -∗ PollReadyVecResultOwn block sretPtr none) := by
  refine sepImp_intro ?_
  rw [emp_sepConj]
  dsimp only [PollReadyVecResultOwn, SignalProtocolErrorAnyOwn]
  refine Entails.trans ?_ (sepExists_intro _ (.copy 20 tail40))
  dsimp only [SignalProtocolErrorValOwn]
  have htag : isSpeCopyTag 20 = true := by decide
  rw [pure_eq_emp ⟨hsret, htag, hlen⟩, emp_sepConj]; exact Entails.rfl
theorem spe_copy_tail40_words (w0 w1 w2 w3 w4 : BitVec 64) : let t40 := leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ (leBytes64 w3 ++ leBytes64 w4))); t40.length = 40 ∧ word64OfBytesLE t40 0 = w0 ∧ word64OfBytesLE (t40.drop 8) 0 = w1 ∧ word64OfBytesLE (t40.drop 16) 0 = w2 ∧ word64OfBytesLE (t40.drop 24) 0 = w3 ∧ word64OfBytesLE (t40.drop 32) 0 = w4 := by
  have hd8 : ∀ (x : BitVec 64) (r : List (BitVec 8)), (leBytes64 x ++ r).drop 8 = r := fun x r => @List.drop_left _ (leBytes64 x) r
  dsimp only; refine ⟨by simp, word64_append_left _ _, ?_, ?_, ?_, ?_⟩
  · rw [hd8]; exact word64_append_left _ _
  · rw [← @List.drop_drop _ 8 8, hd8, hd8]; exact word64_append_left _ _
  · rw [← @List.drop_drop _ 16 8, hd8, ← @List.drop_drop _ 8 8, hd8, hd8]; exact word64_append_left _ _
  · rw [← @List.drop_drop _ 24 8, hd8, ← @List.drop_drop _ 16 8, hd8, ← @List.drop_drop _ 8 8, hd8, hd8]
    simpa only [List.append_nil] using word64_append_left w4 []
theorem leBytes16_word16_exact {xs : List (BitVec 8)} (h : xs.length = 2) : leBytes16 (word16OfBytesLE xs 0) = xs := by
  rw [AtomSep.Pure.leBytes16_word16OfBytesLE (by pm_omega)]; simp [h]
theorem split_ptsTo_word16 (p : BitVec 64) {bs : List (BitVec 8)} {n : Nat} (hlen : bs.length = 2 + n) (hbnd : 2 + n ≤ 2 ^ 64 := by decide) : ptsTo p .full bs = (ptsToU16 p .full (word16OfBytesLE bs 0) ∗ ptsTo (p + 2#64) .full (bs.drop 2)) := by
  have htake : bs = bs.take 2 ++ bs.drop 2 := (List.take_append_drop 2 bs).symm
  have htlen : (bs.take 2).length = 2 := by simp [hlen]
  have hdlen : (bs.drop 2).length = n := by simp [hlen]
  conv_lhs => rw [htake]
  rw [ptsTo_append (by rw [htlen, hdlen]; exact hbnd), htlen]
  have hw : word16OfBytesLE (bs.take 2) 0 = word16OfBytesLE bs 0 := by
    have h1 := leBytes16_word16_exact htlen
    have h2 : leBytes16 (word16OfBytesLE bs 0) = bs.take 2 := by rw [AtomSep.Pure.leBytes16_word16OfBytesLE (by pm_omega), List.drop_zero]
    simpa [AtomSep.Pure.word16OfBytesLE_leBytes16] using congrArg (fun l => word16OfBytesLE l 0) (h1.trans h2.symm)
  rw [show p + BitVec.ofNat 64 2 = p + 2#64 from rfl, ← leBytes16_word16_exact htlen, hw]; rfl
theorem split_ptsTo_32_4_2_8_8_8_2 (p : BitVec 64) {bs : List (BitVec 8)} (hlen : bs.length = 32) : ptsTo p .full bs = (ptsToU32 p .full (word32OfBytesLE bs 0) ∗ ptsToU16 (p + 4#64) .full (word16OfBytesLE (bs.drop 4) 0) ∗ ptsToU64 (p + 6#64) .full (word64OfBytesLE (bs.drop 6) 0) ∗ ptsToU64 (p + 14#64) .full (word64OfBytesLE (bs.drop 14) 0) ∗ ptsToU64 (p + 22#64) .full (word64OfBytesLE (bs.drop 22) 0) ∗ ptsToU16 (p + 30#64) .full (word16OfBytesLE (bs.drop 30) 0)) := by
  rw [split_ptsTo_word32 p (n := 28) (by pm_omega), split_ptsTo_word16 (p + 4#64) (n := 26) (by simp [hlen]), split_ptsTo_word64 ((p + 4#64) + 2#64) (n := 18) (by simp [hlen]), split_ptsTo_word64 (((p + 4#64) + 2#64) + 8#64) (n := 10) (by simp [hlen]), split_ptsTo_word64 ((((p + 4#64) + 2#64) + 8#64) + 8#64) (n := 2) (by simp [hlen]), split_ptsTo_word16 (((((p + 4#64) + 2#64) + 8#64) + 8#64) + 8#64) (n := 0) (by simp [hlen])]
  have hnil : List.drop 2 (List.drop 8 (List.drop 8 (List.drop 8 (List.drop 2 (List.drop 4 bs))))) = [] := by simp [hlen]
  rw [hnil, AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
theorem reaches_forget_u32 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) (v : BitVec 32) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToU32 addr .full v ∗ R) (hk : Reaches onExit pc (ptsToUninit addr 4 ∗ R) post) :
    Reaches onExit pc P post :=
  reaches_forget_ptsTo_len addr (bs := leBytes32 v) 4 rfl (by dsimp only [ptsToU32] at hperm; exact hperm) hk
theorem reaches_forget_u16 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) (v : BitVec 16) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToU16 addr .full v ∗ R) (hk : Reaches onExit pc (ptsToUninit addr 2 ∗ R) post) :
    Reaches onExit pc P post :=
  reaches_forget_ptsTo_len addr (bs := leBytes16 v) 2 rfl (by dsimp only [ptsToU16] at hperm; exact hperm) hk
theorem reaches_bind_framed {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P A R : SepProp} {mid post : BitVec 64 → SepProp}
    (hperm : P ⊢ A ∗ R) (h1 : Reaches onExit pc A mid)
    (h2 : ∀ pc', Reaches onExit pc' (mid pc' ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm (Reaches.bind (Reaches.frame R h1) h2)
private theorem reaches_forget_ok_fut_tail {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} (a : MdpFrontArgs) {w3f8 w400 w408 w410 w418 w420 w468 w470 w478 w480 : BitVec 64} {post : BitVec 64 → SepProp} (hperm : P ⊢ (ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗ ptsToUninit (a.futPtr + 0x2c8#64) 0x68 ∗ ptsToU64 (a.futPtr + 0x330#64) .full a.remoteAddrPtr ∗ ptsToUninit (a.futPtr + 0x338#64) 0x50 ∗ ptsToU64 (a.futPtr + 0x388#64) .full (a.ctPtr + 200#64) ∗ ptsToU8 (a.futPtr + 0x390#64) .full 1#8 ∗ ptsToUninit (a.futPtr + 0x391#64) 7 ∗ ptsToUninit (a.futPtr + 0x398#64) 0x60 ∗ ptsToU64 (a.futPtr + 0x3f8#64) .full w3f8 ∗ ptsToU64 (a.futPtr + 0x400#64) .full w400 ∗ ptsToU64 (a.futPtr + 0x408#64) .full w408 ∗ ptsToU64 (a.futPtr + 0x410#64) .full w410 ∗ ptsToU64 (a.futPtr + 0x418#64) .full w418 ∗ ptsToU64 (a.futPtr + 0x420#64) .full w420 ∗ ptsToUninit (a.futPtr + 0x428#64) 0x40 ∗ ptsToU64 (a.futPtr + 0x468#64) .full w468 ∗ ptsToU64 (a.futPtr + 0x470#64) .full w470 ∗ ptsToU64 (a.futPtr + 0x478#64) .full w478 ∗ ptsToU64 (a.futPtr + 0x480#64) .full w480 ∗ ptsToUninit (a.futPtr + 0x488#64) 0x6a ∗ ptsToU8 (a.futPtr + 0x4f2#64) .full 1#8 ∗ ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5) ∗ R) (hk : Reaches onExit pc (ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; refine reaches_forget_u64 (a.futPtr + 0x330#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (a.futPtr + 0x388#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u8 (a.futPtr + 0x390#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (a.futPtr + 0x3f8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (a.futPtr + 0x400#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x408#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (a.futPtr + 0x410#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (a.futPtr + 0x418#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (a.futPtr + 0x420#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (a.futPtr + 0x468#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (a.futPtr + 0x470#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x478#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (a.futPtr + 0x480#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u8 (a.futPtr + 0x4f2#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x2c1#64) 7 0x68 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x2c1#64) 0x6f 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x2c1#64) 0x77 0x50 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x2c1#64) 0xc7 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x2c1#64) 0xcf 1 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x2c1#64) 0xd0 7 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x2c1#64) 0xd7 0x60 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x2c1#64) 0x137 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x2c1#64) 0x13f 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x2c1#64) 0x147 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x2c1#64) 0x14f 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x2c1#64) 0x157 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x2c1#64) 0x15f 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x2c1#64) 0x167 0x40 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x2c1#64) 0x1a7 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x2c1#64) 0x1af 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x2c1#64) 0x1b7 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x2c1#64) 0x1bf 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x2c1#64) 0x1c7 0x6a (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x2c1#64) 0x231 1 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x2c1#64) 0x232 0x2e5 (by decide) (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by sep_perm) hk
set_option maxHeartbeats 400000 in
/-- Bridges `+0x1600 -> +0x16b4` on the `Ok` path (`x11 = resultOkNeg2Word`), assembling the 20-byte `pko20` payload at `a.futPtr + 0x258#64` and `MdpStageBEntryPre` at `+0x16b4#64`. -/
theorem mdp_ppi_ok_at_1600 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpFrontArgs) {rb0 rb : MachineRegs} {rem pa sa : Nat} {dqCt : Dfrac} {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))} {prevFinal : List (List (BitVec 8))} {sd : ProtoSessionData} {d0 d1 d2 d3 : BitVec 32} {wD0 : BitVec 64} {Frame : SepProp} {post : BitVec 64 → SepProp} (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat) (hrem : 48 ≤ rem) (hsp : rb.sp = rb0.sp - 0xcf0#64) (hx11 : rb.x11 = resultOkNeg2Word) (hx19 : rb.x19 = a.futPtr) (hx20 : rb.x20 = a.pollSretPtr) (hx25 : rb.x25 = a.futPtr + 0x4f2#64) (hx26 : rb.x26 = (rb0.sp - 0xcf0#64) + 0x380#64) (hx28 : rb.x28 = a.cxPtr) (hx29 : rb.x29 = rb0.sp - 0x60#64) (hd0 : rb.x23.truncate 32 = d0) (hd1 : rb.x22.truncate 32 = d1) (hd2 : rb.x10.truncate 32 = d2) (hd3 : rb.x24.truncate 32 = d3) (hsimd : SimdV10To15Eq rb0 rb) (hok : ∀ rOut, let pko20 := leBytes32 d0 ++ (leBytes32 d1 ++ (leBytes32 d2 ++ (leBytes32 d3 ++ leBytes32 (wD0.truncate 32)))); rOut.sp = rb0.sp - 0xcf0#64 → rOut.x19 = a.futPtr → rOut.x25 = a.pollSretPtr → rOut.x26 = (rb0.sp - 0xcf0#64) + 0x380#64 → rOut.x27 = a.remoteAddrPtr → rOut.x28 = a.cxPtr → rOut.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rOut → Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x16b4#64) (MdpStageBEntryPre m a rb0 rOut rem pa sa dqCt pm innerAddrs prevFinal sd pko20 ctx Frame) post) : let spF := rb0.sp - 0xcf0#64; Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1600#64) (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗ SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prevFinal (some sd) ∗ ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗ MdpPpiEnv pl a ∗ ptsToUninit (a.futPtr + 0x398#64) 0x60 ∗ ptsToUninit (a.futPtr + 0x488#64) 0x6a ∗ ptsToUninit (a.futPtr + 0x4f2#64) 1 ∗ ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5 ∗ PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ ptsToUninit spF 0x90 ∗ ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗ ptsToUninit (spF + 0x98#64) 0x18 ∗ ptsToUninit (spF + 0xb0#64) 8 ∗ ptsToUninit (spF + 0xb8#64) 0x18 ∗ ptsToU64 (spF + 0xd0#64) .full wD0 ∗ ptsToUninit (spF + 0xd8#64) 0xba8 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa sa ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcf0#64
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; fast_bv
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; fast_bv
  have h250 : ptsToUninit (a.futPtr + 0x250#64) 0x70 = (ptsToUninit (a.futPtr + 0x250#64) 8 ∗ ptsToUninit (a.futPtr + 0x258#64) 8 ∗ ptsToUninit (a.futPtr + 0x260#64) 8 ∗ ptsToUninit (a.futPtr + 0x268#64) 4 ∗ ptsToUninit (a.futPtr + 0x26c#64) 4 ∗ ptsToUninit (a.futPtr + 0x270#64) 8 ∗ ptsToUninit (a.futPtr + 0x278#64) 8 ∗ ptsToUninit (a.futPtr + 0x280#64) 24 ∗ ptsToUninit (a.futPtr + 0x298#64) 20 ∗ ptsToUninit (a.futPtr + 0x2ac#64) 20) := by rw [split_uninit (a.futPtr + 0x250#64) 8 0x68 0x70, show (a.futPtr + 0x250#64) + 8#64 = a.futPtr + 0x258#64 by fast_bv, split_uninit (a.futPtr + 0x258#64) 8 0x60 0x68, show (a.futPtr + 0x258#64) + 8#64 = a.futPtr + 0x260#64 by fast_bv, split_uninit (a.futPtr + 0x260#64) 8 0x58 0x60, show (a.futPtr + 0x260#64) + 8#64 = a.futPtr + 0x268#64 by fast_bv, split_uninit (a.futPtr + 0x268#64) 4 0x54 0x58, show (a.futPtr + 0x268#64) + 4#64 = a.futPtr + 0x26c#64 by fast_bv, split_uninit (a.futPtr + 0x26c#64) 4 0x50 0x54, show (a.futPtr + 0x26c#64) + 4#64 = a.futPtr + 0x270#64 by fast_bv, split_uninit (a.futPtr + 0x270#64) 8 0x48 0x50, show (a.futPtr + 0x270#64) + 8#64 = a.futPtr + 0x278#64 by fast_bv, split_uninit (a.futPtr + 0x278#64) 8 0x40 0x48, show (a.futPtr + 0x278#64) + 8#64 = a.futPtr + 0x280#64 by fast_bv, split_uninit (a.futPtr + 0x280#64) 24 40 0x40, show (a.futPtr + 0x280#64) + 24#64 = a.futPtr + 0x298#64 by fast_bv, split_uninit (a.futPtr + 0x298#64) 20 20 40, show (a.futPtr + 0x298#64) + 20#64 = a.futPtr + 0x2ac#64 by fast_bv]
  sep_rw [Entails.of_eq h250]; dsimp only [MdpPpiEnv]
  refine reaches_with_mdpSub mdpWin15b0Atom 0x15b0 0x50 hpl hctx mdpWin15b0Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode hven => ?_
  have _ := hcode; have hv9c := hven mdpWin15b0Atom.id 0x9c; have _ := hv9c
  rw [regs_eq_of_fields rb { rb with sp := spF, x11 := resultOkNeg2Word, x19 := a.futPtr, x20 := a.pollSretPtr, x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 } (hsp := hsp) (h11 := hx11) (h19 := hx19) (h20 := hx20) (h25 := hx25) (h26 := hx26) (h28 := hx28) (h29 := hx29)]
  sym_steps
  have hst1 : (1#8 : BitVec 8).toNat ≤ 2 := by decide
  have h4f2_eq : ptsTo (a.futPtr + 1266#64) .full [BitVec.truncate 8 1#64] = ptsToU8 (a.futPtr + 1266#64) .full 1#8 := rfl
  sep_rw [Entails.of_eq h4f2_eq]
  sym_call (liftMdpAtomOk mdpWin15b0Atom 0x15b0 (drop_glue_process_prekey_impl_noop_ok (a.futPtr + 0x398#64) .full 1#8 hctx))
  sym_bind_regs rD; have hcsD := ‹CalleeSavedPreserved _ _›
  have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_upd (simdV10To15Eq_step hsimd hcsD)
  have h20D : rD.x20 = d2.zeroExtend 64 ||| (d3.zeroExtend 64 <<< 32) := by
    have hp1 := pair32_word64_bytes d2 d3
    dsimp only [rD]; exact evalBitfield_bfi_32_32 (hd2.trans hp1.1.symm) (by simpa [hp1.2.1] using hd3)
  have h24D : rD.x24 = d0.zeroExtend 64 ||| (d1.zeroExtend 64 <<< 32) := by
    have hp0 := pair32_word64_bytes d0 d1
    dsimp only [rD]; exact orr_lo32_hi32 (by simpa [hp0.1] using hd0) (hd1.trans hp0.2.1.symm)
  rw [regs_eq_of_fields rD { rD with x20 := d2.zeroExtend 64 ||| (d3.zeroExtend 64 <<< 32), x24 := d0.zeroExtend 64 ||| (d1.zeroExtend 64 <<< 32) } (h20 := h20D) (h24 := h24D)]
  sym_steps to 0x104
  sym_bind_regs rOut
  have hsimdOut : SimdV10To15Eq rb0 rOut := simdV10To15Eq_upd hsimdD
  exit_mdp2_to ctx 0x16b4#64
  have hp0 := pair32_word64_bytes d0 d1; have hp1 := pair32_word64_bytes d2 d3
  have hx23_lo8 : rb.x23.truncate 8 = (d0.zeroExtend 64 ||| (d1.zeroExtend 64 <<< 32)).truncate 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi8
    have h1 := congrArg (fun v : BitVec 32 => v.getLsbD i) (hd0.trans hp0.1.symm)
    simpa only [BitVec.getLsbD_setWidth, hi8, show i < 32 by pm_omega, decide_true, Bool.true_and] using h1
  have hx23_out : rOut.x23 = d0.zeroExtend 64 ||| (d1.zeroExtend 64 <<< 32) := evalBitfield_bfi_8_56 hx23_lo8 rfl
  have hpko_join : (ptsTo (a.futPtr + 600#64) .full (leBytes64 rOut.x23) ∗ ptsTo (a.futPtr + 608#64) .full (leBytes64 (d2.zeroExtend 64 ||| (d3.zeroExtend 64 <<< 32))) ∗ ptsTo (a.futPtr + 616#64) .full (leBytes32 (wD0.truncate 32))) = ptsTo (a.futPtr + 0x258#64) .full (leBytes32 d0 ++ (leBytes32 d1 ++ (leBytes32 d2 ++ (leBytes32 d3 ++ leBytes32 (wD0.truncate 32))))) := by
    rw [hx23_out, hp0.2.2, hp1.2.2]
    have h12 := ptsTo_append (addr := a.futPtr + 608#64) (dq := .full) (bs1 := leBytes32 d2 ++ leBytes32 d3) (bs2 := leBytes32 (wD0.truncate 32)) (by simp)
    rw [show (leBytes32 d2 ++ leBytes32 d3).length = 8 by simp, show (a.futPtr + 608#64) + BitVec.ofNat 64 8 = a.futPtr + 616#64 by fast_bv] at h12
    have h01 := ptsTo_append (addr := a.futPtr + 0x258#64) (dq := .full) (bs1 := leBytes32 d0 ++ leBytes32 d1) (bs2 := (leBytes32 d2 ++ leBytes32 d3) ++ leBytes32 (wD0.truncate 32)) (by simp)
    rw [show (leBytes32 d0 ++ leBytes32 d1).length = 8 by simp, show (a.futPtr + 0x258#64) + BitVec.ofNat 64 8 = a.futPtr + 608#64 by fast_bv] at h01
    rw [← h12, show a.futPtr + 600#64 = a.futPtr + 0x258#64 from rfl, ← h01]; simp only [List.append_assoc]
  sep_rw [Entails.of_eq hpko_join]
  refine reaches_forget_u64 (a.futPtr + 0x250#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u32 (a.futPtr + 0x26c#64) _ (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (a.futPtr + 0x270#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (a.futPtr + 0x278#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x26c#64) 4 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x26c#64) 12 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ok_fut_tail a (by dsimp only [ptsToU8, ptsToU64]; sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x90#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x90 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x98 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xd0#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xb8#64) 0x18 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xb8#64) 0x20 0xba8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  have hb0_eq : ptsTo (spF + 176#64) .full (leBytes64 (a.ctPtr + 200#64)) = ptsToU64 (spF + 0xb0#64) .full (a.ctPtr + 0xc8#64) := rfl
  sep_rw [Entails.of_eq hb0_eq]
  exact Reaches.mono_pre (by dsimp only [MdpStageBEntryPre, spF]; sep_perm)
    (hok rOut rfl rfl rfl rfl rfl rfl rfl hsimdOut)
/-! ## 3. String Error Bridges (`+0x12c4`, `+0x09b8`) -/
set_option maxHeartbeats 400000 in
/-- Bridges `+0x12c4 -> +0x1600 -> +0x3558` (`InvalidMessage` with `lanon_..._86Atom` 70-byte string). -/
theorem mdp_err_str_12c4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpFrontArgs) {rb0 rb : MachineRegs} {rem pa sa : Nat} {wB0 wD0 : BitVec 64} {prev : List (List (BitVec 8))} {curr : Option ProtoSessionData} {Frame : SepProp} {post : BitVec 64 → SepProp} (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hrt : RuntimeSatisfiesModule pl) (hlog : ctx ⊢ MaxLogOffCtx pl) (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat) (hrem : 48 + m.mallocStackNeed ≤ rem) (hpa : mallocPhysCost 70 ≤ pa) (hsa : mallocSlotsCost 70 ≤ sa) (hsp : rb.sp = rb0.sp - 0xcf0#64) (hx19 : rb.x19 = a.futPtr) (hx20 : rb.x20 = a.pollSretPtr) (hx25 : rb.x25 = a.futPtr + 0x4f2#64) (hx26 : rb.x26 = (rb0.sp - 0xcf0#64) + 0x380#64) (hsimd : SimdV10To15Eq rb0 rb) (hcont_err : ∀ paE saE w0 tail40 rErr, pa - mallocPhysCost 70 ≤ paE → sa - mallocSlotsCost 70 ≤ saE → tail40.length = 40 → rErr.sp = rb0.sp - 0xcf0#64 → rErr.x19 = a.futPtr → rErr.x20 = a.pollSretPtr → rErr.x27 = (rb0.sp - 0xcf0#64) + 0x220#64 → rErr.x23 = w0 → rErr.x22.truncate 32 = word32OfBytesLE tail40 0 → SimdV10To15Eq rb0 rErr → Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x3558#64) (MdpErr3558Pre m a rb0 rErr rem paE saE w0 tail40 prev curr ctx Frame) post) : let spF := rb0.sp - 0xcf0#64; Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x12c4#64) (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗ MdpPpiFutErrOwn m a prev curr ∗ ptsToUninit spF 0x90 ∗ ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗ ptsToUninit (spF + 0x98#64) 0x18 ∗ ptsToU64 (spF + 0xb0#64) .full wB0 ∗ ptsToUninit (spF + 0xb8#64) 0x18 ∗ ptsToU64 (spF + 0xd0#64) .full wD0 ∗ ptsToUninit (spF + 0xd8#64) 0x318 ∗ ptsToUninit (spF + 0x3f0#64) 24 ∗ ptsToUninit (spF + 0x408#64) 0x878 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa sa ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcf0#64
  have hsret_48 : a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 := ha.2.2.1
  have hsp_lt : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; fast_bv
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; fast_bv
  have h3f0_24 : (spF + 0x3f0#64).toNat + 24 ≤ 2 ^ 64 := by fast_bv
  have h86_len : lanon_f338034f43cf1bed19add95adef97012_86Atom.bytes.length = 70 := by decide
  refine reaches_pers_extract (hrm_ctx_lanon_86 hctx) (hk := ?_)
  refine RatchetEncrypt1.reaches_ptsTo_lt_pow64 (ptr := pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_86Atom.id) (dq := .discarded) (bs := lanon_f338034f43cf1bed19add95adef97012_86Atom.bytes) (by sep_frame; exact Entails.rfl) fun hsrc_lt => ?_
  have hsrc_bnd : (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_86Atom.id).toNat + lanon_f338034f43cf1bed19add95adef97012_86Atom.bytes.length ≤ 2 ^ 64 := Nat.le_of_lt hsrc_lt
  refine reaches_with_mdpSub mdpWin12c4Atom 0x12c4 0 hpl hctx mdpWin12c4Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode hven => ?_
  have _ := hcode; have hv10 := hven mdpWin12c4Atom.id 0x10; have _ := hv10
  rw [regs_eq_of_fields rb { rb with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64 } (hsp := hsp) (h19 := hx19) (h20 := hx20) (h25 := hx25) (h26 := hx26)]
  sym_steps; sym_bind_regs rPreS
  rw [regs_eq_of_fields rPreS { rPreS with x1 := pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_86Atom.id } (h1 := by dsimp only [rPreS, shiftAtomPl, shiftAtomAddr]; rfl)]
  have h1_le : 1 ≤ lanon_f338034f43cf1bed19add95adef97012_86Atom.bytes.length := by rw [h86_len]; decide
  have hmax : lanon_f338034f43cf1bed19add95adef97012_86Atom.bytes.length ≤ MAX_MALLOC_REQ := by rw [h86_len]; decide
  have hx2_len : (BitVec.zeroExtend 64 70#32) = BitVec.ofNat 64 lanon_f338034f43cf1bed19add95adef97012_86Atom.bytes.length := by rw [h86_len]; rfl
  have hpa70 : mallocPhysCost lanon_f338034f43cf1bed19add95adef97012_86Atom.bytes.length ≤ pa := by rw [h86_len]; exact hpa
  have hsa70 : mallocSlotsCost lanon_f338034f43cf1bed19add95adef97012_86Atom.bytes.length ≤ sa := by rw [h86_len]; exact hsa
  sym_call (liftMdpAtomOk mdpWin12c4Atom 0x12c4 (str_to_owned_hrm_ok m (spF + 1008#64) (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_86Atom.id) .discarded lanon_f338034f43cf1bed19add95adef97012_86Atom.bytes pa sa hpl hctx hrt_ctx hm hrt))
  sym_bind_regs rS; have hcsS := ‹CalleeSavedPreserved _ _›
  have hsimdS : SimdV10To15Eq rb0 rS := simdV10To15Eq_upd (simdV10To15Eq_step hsimd hcsS)
  rw [h86_len]
  refine reaches_apply_sub (spe_withString_sret_wand m.Block (spF + 1008#64) a.pollSretPtr 24 lanon_f338034f43cf1bed19add95adef97012_86Atom.bytes (leBytes64 3#64 ++ leBytes64 wB0) hsret_48 (by decide) (by simp)) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨tw0, vt16, hvt16⟩
  have htw0_sp := (ptsToU32_pair_u64 (spF + 1008#64) tw0).symm
  have hvt_sp : ptsTo ((spF + 1008#64) + 8#64) .full vt16 = (ptsToU64 (spF + 1016#64) .full (word64OfBytesLE vt16 0) ∗ ptsToU64 (spF + 1024#64) .full (word64OfBytesLE (vt16.drop 8) 0)) := by
    rw [split_ptsTo_word64 ((spF + 1008#64) + 8#64) (n := 8) (by pm_omega), split_ptsTo_word64 (((spF + 1008#64) + 8#64) + 8#64) (n := 0) (by simp [hvt16]), show List.drop 8 (List.drop 8 vt16) = [] by simp [hvt16], AtomSep.ptsTo_nil, sepConj_emp]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [Entails.of_eq htw0_sp]; sep_rw [Entails.of_eq hvt_sp]
  sym_steps; sym_bind_regs rE; have hsimdE : SimdV10To15Eq rb0 rE := simdV10To15Eq_upd hsimdS
  exit_mdp2_to ctx 0x1600#64
  let tail40 := leBytes64 tw0 ++ vt16 ++ (leBytes64 3#64 ++ leBytes64 wB0)
  have htl40 : tail40.length = 40 := by simp [tail40, hvt16]
  have htws := spe_withString_tail40_words tw0 3#64 wB0 hvt16
  have hw0_ne : speTagBaseWord + 24#64 ≠ resultOkNeg2Word ∧ speTagBaseWord + 24#64 ≠ (-3#64 : BitVec 64) := by decide
  have hx11_e : rE.x11 = speTagBaseWord + 24#64 := by dsimp only [rE, speTagBaseWord]; decide
  refine reaches_forget_u32 (spF + 1008#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u32 ((spF + 1008#64) + 4#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 1016#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 1024#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x318 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x31c 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xd8#64) 0x320 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x328 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x330 0x878 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  have hd0_eq : ptsTo (spF + 208#64) .full (leBytes64 (word64OfBytesLE (vt16.drop 8) 0)) = ptsToU64 (spF + 0xd0#64) .full (word64OfBytesLE (tail40.drop 16) 0) := by dsimp only [ptsToU64, tail40]; rw [htws.2.2.1]
  have hb0_eq : ptsToU64 (spF + 0xb0#64) .full wB0 = ptsToU64 (spF + 0xb0#64) .full (word64OfBytesLE (tail40.drop 32) 0) := by rw [← htws.2.2.2.2]
  sep_rw [Entails.of_eq hd0_eq]; sep_rw [Entails.of_eq hb0_eq]
  refine Reaches.mono_pre ?_ (mdp_ppi_err_at_1600 (rb := rE) (w0 := speTagBaseWord + 24#64) (tail40 := tail40) (prev := prev) (curr := curr) (Frame := Frame) m a hpl hctx hlog ha hsp0 hf_le (by pm_omega) hw0_ne htl40 rfl rfl rfl rfl rfl hx11_e (by dsimp only [rE]; rw [htws.1]; simp) (by dsimp only [rE]; rw [htws.1]; simp) (by dsimp only [rE]; rw [htws.2.1]) (by dsimp only [rE]; rw [htws.2.1]; exact rfl) (by dsimp only [rE]; rw [htws.2.2.2.1]; decide) (by dsimp only [rE]; rw [htws.2.2.2.1]; decide) hsimdE (hcont_err (pa - mallocPhysCost 70) (sa - mallocSlotsCost 70) (speTagBaseWord + 24#64) tail40 · (Nat.le_refl _) (Nat.le_refl _) htl40))
  dsimp only [MdpPpiStackErrOwn, spF]; sep_perm
set_option maxHeartbeats 400000 in
/-- Handles `+0x09b8..+0x0a24` after `promote_matching_session` returns `Some(false)`: deallocates the 33-byte `pm.baseKey.serialize` slice, branches to `+0x0ec0` when `pm.messageVersion != 3#8`, or builds the 24-byte `lanon_..._83Atom` `InvalidMessage` error (`+0x1600 -> +0x3558`) when `== 3#8`. -/
theorem mdp_branch_or_err_09b8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpFrontArgs) {rb0 rb : MachineRegs} {rem pa sa : Nat} {bkPtr wB0 wD0 : BitVec 64} {dqCt : Dfrac} {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))} {curr' : Option ProtoSessionData} {Frame : SepProp} {post : BitVec 64 → SepProp} (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hrt : RuntimeSatisfiesModule pl) (hlog : ctx ⊢ MaxLogOffCtx pl) (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat) (hrem : 48 + m.mallocStackNeed + m.freeStackNeed ≤ rem) (hpa : mallocPhysCost 24 ≤ pa) (hsa : mallocSlotsCost 24 ≤ sa) (hbk_ne : bkPtr ≠ 0#64) (_hbk_lt : bkPtr.toNat + 33 ≤ 2 ^ 64) (hsp : rb.sp = rb0.sp - 0xcf0#64) (hx19 : rb.x19 = a.futPtr) (hx20 : rb.x20 = a.pollSretPtr) (hx21 : rb.x21 = bkPtr) (hx22 : rb.x22 = a.signedPreKeyStorePtr) (hx24 : rb.x24 = pl.atomAddr signedPreKeyStoreVtAtom.id) (hx26 : rb.x26 = 33#64) (hx27 : rb.x27 = a.futPtr + 0x398#64) (hx28 : rb.x28 = a.cxPtr) (hx29 : rb.x29 = rb0.sp - 0x60#64) (hsimd : SimdV10To15Eq rb0 rb) (hcont_err : pm.messageVersion = 3#8 → ∀ paE saE w0 tail40 rErr, pa - mallocPhysCost 24 ≤ paE → sa - mallocSlotsCost 24 ≤ saE → tail40.length = 40 → rErr.sp = rb0.sp - 0xcf0#64 → rErr.x19 = a.futPtr → rErr.x20 = a.pollSretPtr → rErr.x27 = (rb0.sp - 0xcf0#64) + 0x220#64 → rErr.x23 = w0 → rErr.x22.truncate 32 = word32OfBytesLE tail40 0 → SimdV10To15Eq rb0 rErr → Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x3558#64) (MdpErr3558Pre m a rb0 rErr rem paE saE w0 tail40 [] curr' ctx (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ Frame)) post) (hcont_ppi : pm.messageVersion ≠ 3#8 → ∀ rPpi, rPpi.sp = rb0.sp - 0xcf0#64 → rPpi.x8 = a.ctPtr → rPpi.x19 = a.futPtr → rPpi.x20 = a.pollSretPtr → rPpi.x22 = a.signedPreKeyStorePtr → rPpi.x24 = pl.atomAddr signedPreKeyStoreVtAtom.id → rPpi.x25 = a.futPtr + 0x4f2#64 → rPpi.x27 = a.futPtr + 0x398#64 → rPpi.x28 = a.cxPtr → rPpi.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rPpi → let spF := rb0.sp - 0xcf0#64; Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0ec0#64) (ctx ∗ regsOwn rPpi ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗ SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗ ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗ MdpPpiEnv pl a ∗ ptsToUninit (a.futPtr + 0x398#64) 0x60 ∗ ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗ ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗ ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5 ∗ PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ ptsToUninit spF 0x90 ∗ ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗ ptsToUninit (spF + 0x98#64) 0x10 ∗ ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗ ptsToU64 (spF + 0xb0#64) .full wB0 ∗ ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗ ptsToU64 (spF + 0xd0#64) .full wD0 ∗ ptsToUninit (spF + 0xd8#64) 0xba8 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa sa ∗ Frame) post) : let spF := rb0.sp - 0xcf0#64; Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x09b8#64) (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗ SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗ ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗ MdpPpiEnv pl a ∗ ptsToUninit (a.futPtr + 0x398#64) 0x60 ∗ ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗ ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗ ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5 ∗ PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ ptsToUninit bkPtr 33 ∗ m.Block bkPtr 33 ∗ ptsToUninit spF 0x90 ∗ ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗ ptsToUninit (spF + 0x98#64) 0x10 ∗ ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗ ptsToU64 (spF + 0xb0#64) .full wB0 ∗ ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗ ptsToU64 (spF + 0xd0#64) .full wD0 ∗ ptsToUninit (spF + 0xd8#64) 0x318 ∗ ptsToUninit (spF + 0x3f0#64) 24 ∗ ptsToUninit (spF + 0x408#64) 0x878 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa sa ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcf0#64
  have hsret_48 : a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 := ha.2.2.1
  have hsp_lt : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; fast_bv
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; fast_bv
  have h3f0_24 : (spF + 0x3f0#64).toNat + 24 ≤ 2 ^ 64 := by fast_bv
  have h83_len : lanon_f338034f43cf1bed19add95adef97012_83Atom.bytes.length = 24 := by decide
  refine reaches_pers_extract (hrm_ctx_lanon_83 hctx) (hk := ?_)
  refine RatchetEncrypt1.reaches_ptsTo_lt_pow64 (ptr := pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_83Atom.id) (dq := .discarded) (bs := lanon_f338034f43cf1bed19add95adef97012_83Atom.bytes) (by sep_frame; exact Entails.rfl) fun hsrc_lt => ?_
  have hsrc_bnd : (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_83Atom.id).toNat + lanon_f338034f43cf1bed19add95adef97012_83Atom.bytes.length ≤ 2 ^ 64 := Nat.le_of_lt hsrc_lt
  dsimp only [PreKeySignalMessageOwn, MdpPpiEnv]
  sym_open_inv as ⟨pad7Pm, hct_248, hpad7Pm⟩
  have hrepack_pm : (LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn m.Block a.ctPtr dqCt pm.message innerAddrs ∗ LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId ∗ LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗ LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗ PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗ IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗ ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗ ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗ ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗ ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm) ⊢ PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs := by
    unfold PreKeySignalMessageOwn
    refine Entails.trans ?_ (sepExists_intro _ pad7Pm)
    rw [pure_eq_emp ⟨hct_248, hpad7Pm⟩, emp_sepConj]; exact Entails.rfl
  refine reaches_with_mdpSub mdpWin09b8Atom 0x09b8 0 hpl hctx mdpWin09b8Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode hven => ?_
  have _ := hcode; have hv14 := hven mdpWin09b8Atom.id 0x14; have hv38 := hven mdpWin09b8Atom.id 0x38; have _ := hv14; have _ := hv38
  rw [regs_eq_of_fields rb { rb with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := bkPtr, x22 := a.signedPreKeyStorePtr, x24 := pl.atomAddr signedPreKeyStoreVtAtom.id, x26 := 33#64, x27 := a.futPtr + 0x398#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 } (hsp := hsp) (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22) (h24 := hx24) (h26 := hx26) (h27 := hx27) (h28 := hx28) (h29 := hx29)]
  have hfree_rem : m.freeStackNeed ≤ rem := by pm_omega
  sym_steps
  sym_call (liftMdpSymOk mdpWin09b8Atom 0x09b8 (dealloc_no_refund_in_hrm_ctx m bkPtr 33 pa sa hpl hrt_ctx hm))
  sym_bind_regs rD; have hcsD := ‹CalleeSavedPreserved _ _›
  have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_upd (simdV10To15Eq_step hsimd hcsD)
  sym_steps; sym_branch hbr_v3
  · -- `pm.messageVersion != 3#8` -> `+0x0ec0`
    sym_bind_regs rPpi; have hsimdPpi : SimdV10To15Eq rb0 rPpi := simdV10To15Eq_upd hsimdD
    have hv3_ne : pm.messageVersion ≠ 3#8 := fun hv3 => by rw [hv3] at hbr_v3; revert hbr_v3; decide
    exit_mdp2_to ctx 0x0ec0#64
    refine reaches_apply_sub hrepack_pm (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x318 24 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x330 0x878 (by decide) (by sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by dsimp only [MdpPpiEnv, spF]; sep_perm)
      (hcont_ppi hv3_ne rPpi rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimdPpi)
  · -- `pm.messageVersion == 3#8` -> `str_to_owned` (24 B) -> `+0x1600`
    have hv3_eq : pm.messageVersion = 3#8 := by
      have hz : BitVec.zeroExtend 32 pm.messageVersion = 3#32 := bne_eq_false_iff_eq.mp hbr_v3
      apply BitVec.eq_of_toNat_eq; have ht := congrArg BitVec.toNat hz
      have hlt32 : pm.messageVersion.toNat < 2 ^ 32 := by have := pm.messageVersion.isLt; pm_omega
      simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt32] at ht; simpa using ht
    sym_steps; sym_bind_regs rPreS
    rw [regs_eq_of_fields rPreS { rPreS with x1 := pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_83Atom.id } (h1 := by dsimp only [rPreS, shiftAtomPl, shiftAtomAddr]; rfl)]
    have h1_le : 1 ≤ lanon_f338034f43cf1bed19add95adef97012_83Atom.bytes.length := by rw [h83_len]; decide
    have hmax : lanon_f338034f43cf1bed19add95adef97012_83Atom.bytes.length ≤ MAX_MALLOC_REQ := by rw [h83_len]; decide
    have hx2_len : (BitVec.zeroExtend 64 24#32) = BitVec.ofNat 64 lanon_f338034f43cf1bed19add95adef97012_83Atom.bytes.length := by rw [h83_len]; rfl
    have hpa24 : mallocPhysCost lanon_f338034f43cf1bed19add95adef97012_83Atom.bytes.length ≤ pa := by rw [h83_len]; exact hpa
    have hsa24 : mallocSlotsCost lanon_f338034f43cf1bed19add95adef97012_83Atom.bytes.length ≤ sa := by rw [h83_len]; exact hsa
    sym_call (liftMdpAtomOk mdpWin09b8Atom 0x09b8 (str_to_owned_hrm_ok m (spF + 1008#64) (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_83Atom.id) .discarded lanon_f338034f43cf1bed19add95adef97012_83Atom.bytes pa sa hpl hctx hrt_ctx hm hrt))
    sym_bind_regs rS; have hcsS := ‹CalleeSavedPreserved _ _›
    have hsimdS : SimdV10To15Eq rb0 rS := simdV10To15Eq_upd (simdV10To15Eq_step hsimdD hcsS)
    rw [h83_len]
    refine reaches_apply_sub (spe_withString_sret_wand m.Block (spF + 1008#64) a.pollSretPtr 24 lanon_f338034f43cf1bed19add95adef97012_83Atom.bytes (leBytes64 3#64 ++ leBytes64 wB0) hsret_48 (by decide) (by simp)) (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨tw0, vt16, hvt16⟩
    have htw0_sp := (ptsToU32_pair_u64 (spF + 1008#64) tw0).symm
    have hvt_sp : ptsTo ((spF + 1008#64) + 8#64) .full vt16 = (ptsToU64 (spF + 1016#64) .full (word64OfBytesLE vt16 0) ∗ ptsToU64 (spF + 1024#64) .full (word64OfBytesLE (vt16.drop 8) 0)) := by
      rw [split_ptsTo_word64 ((spF + 1008#64) + 8#64) (n := 8) (by pm_omega), split_ptsTo_word64 (((spF + 1008#64) + 8#64) + 8#64) (n := 0) (by simp [hvt16]), show List.drop 8 (List.drop 8 vt16) = [] by simp [hvt16], AtomSep.ptsTo_nil, sepConj_emp]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sep_rw [Entails.of_eq htw0_sp]; sep_rw [Entails.of_eq hvt_sp]
    sym_steps; sym_bind_regs rE; have hsimdE : SimdV10To15Eq rb0 rE := simdV10To15Eq_upd hsimdS
    exit_mdp2_to ctx 0x1600#64
    refine reaches_apply_sub hrepack_pm (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
    let tail40 := leBytes64 tw0 ++ vt16 ++ (leBytes64 3#64 ++ leBytes64 wB0)
    have htl40 : tail40.length = 40 := by simp [tail40, hvt16]
    have htws := spe_withString_tail40_words tw0 3#64 wB0 hvt16
    have hw0_ne : speTagBaseWord + 24#64 ≠ resultOkNeg2Word ∧ speTagBaseWord + 24#64 ≠ (-3#64 : BitVec 64) := by decide
    have hx11_e : rE.x11 = speTagBaseWord + 24#64 := by dsimp only [rE, speTagBaseWord]; decide
    refine reaches_forget_u8 (a.futPtr + 0x4f1#64) 0#8 (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u8 (a.futPtr + 0x4f2#64) 0#8 (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x488#64) 0x69 1 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xa8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x98#64) 0x10 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xb8#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0xc0#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xc8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xb8#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xb8#64) 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u32 (spF + 1008#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u32 ((spF + 1008#64) + 4#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 1016#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 1024#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x318 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x31c 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x320 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x328 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xd8#64) 0x330 0x878 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    have hd0_eq : ptsTo (spF + 208#64) .full (leBytes64 (word64OfBytesLE (vt16.drop 8) 0)) = ptsToU64 (spF + 0xd0#64) .full (word64OfBytesLE (tail40.drop 16) 0) := by dsimp only [ptsToU64, tail40]; rw [htws.2.2.1]
    have hb0_eq : ptsToU64 (spF + 0xb0#64) .full wB0 = ptsToU64 (spF + 0xb0#64) .full (word64OfBytesLE (tail40.drop 32) 0) := by rw [← htws.2.2.2.2]
    sep_rw [Entails.of_eq hd0_eq]; sep_rw [Entails.of_eq hb0_eq]
    refine Reaches.mono_pre ?_ (mdp_ppi_err_at_1600 (rb := rE) (w0 := speTagBaseWord + 24#64) (tail40 := tail40) (prev := []) (curr := curr') (Frame := PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ Frame) m a hpl hctx hlog ha hsp0 hf_le (by pm_omega) hw0_ne htl40 rfl rfl rfl rfl rfl hx11_e (by dsimp only [rE]; rw [htws.1]; simp) (by dsimp only [rE]; rw [htws.1]; simp) (by dsimp only [rE]; rw [htws.2.1]) (by dsimp only [rE]; rw [htws.2.1]; exact rfl) (by dsimp only [rE]; rw [htws.2.2.2.1]; decide) (by dsimp only [rE]; rw [htws.2.2.2.1]; decide) hsimdE (hcont_err hv3_eq (pa - mallocPhysCost 24) (sa - mallocSlotsCost 24) (speTagBaseWord + 24#64) tail40 · (Nat.le_refl _) (Nat.le_refl _) htl40))
    dsimp only [MdpPpiFutErrOwn, MdpPpiEnv, MdpPpiStackErrOwn, spF]; sep_perm
/-! ## 4. `remote_identity_key` `Ok` (`+0x100c..+0x108c`) & `mdp_front_promote_matching` (`+0x0830`) -/
private theorem rustVecU8_len_lt63 (block : BitVec 64 → Nat → SepProp) (q : BitVec 64) (bs : List (BitVec 8)) :
    RustVecU8Own block q .full bs ⊢ ⌜bs.length < 2 ^ 63⌝ ∗ RustVecU8Own block q .full bs := by
  unfold RustVecU8Own
  refine sepExists_elim fun cap => sepExists_elim fun buf => pure_sepConj_elim_left fun hp => ?_
  refine pure_sepConj_intro_left (Nat.lt_of_le_of_lt hp.2.1 hp.2.2.1) ?_
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ buf)
  exact pure_sepConj_intro_left hp Entails.rfl

private theorem rustVecU8_head_cap (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (bs : List (BitVec 8)) :
    RustVecU8Own block p .full bs ⊢ ∃ₛ wCap : BitVec 64, ⌜wCap ≠ vecNoneNicheWord⌝ ∗ ptsToU64 p .full wCap ∗ (ptsToU64 p .full wCap -∗ RustVecU8Own block p .full bs) := by
  unfold RustVecU8Own
  refine sepExists_elim fun cap => sepExists_elim fun buf => pure_sepConj_elim_left fun hp => ?_
  have hw_ne : BitVec.ofNat 64 cap ≠ vecNoneNicheWord := by
    intro heq; have ht := congrArg BitVec.toNat heq
    have hc63 := hp.2.2.1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega), show vecNoneNicheWord.toNat = 2 ^ 64 - 1 by decide] at ht; pm_omega
  refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 cap))
  refine pure_sepConj_intro_left hw_ne ?_
  refine sepConj_mono_right (ptsToU64 p .full (BitVec.ofNat 64 cap)) (sepImp_intro ?_)
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ buf)
  refine pure_sepConj_intro_left hp ?_; sep_perm

private theorem extract_head_and_second_pure {R : Prop} {P : BitVec 64 → Prop} {Q : Prop} {U : BitVec 64 → SepProp} {A B C : SepProp}
    (hA : A ⊢ ∃ₛ w : BitVec 64, ⌜P w⌝ ∗ U w ∗ (U w -∗ A)) (hB : B ⊢ ⌜Q⌝ ∗ B) :
    (⌜R⌝ ∗ A ∗ B ∗ C) ⊢ ∃ₛ w : BitVec 64, ⌜P w ∧ Q⌝ ∗ U w ∗ (U w -∗ (⌜R⌝ ∗ A ∗ B ∗ C)) := by
  refine pure_sepConj_elim_left fun hR => ?_
  refine Entails.trans (AtomSep.sepConj_mono hA (sepConj_mono_left C hB)) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun w => ?_
  simp only [sepConj_assoc]
  refine pure_sepConj_elim_left fun hPw => ?_
  have hpullQ : (U w ∗ (U w -∗ A) ∗ ⌜Q⌝ ∗ B ∗ C) ⊢ ⌜Q⌝ ∗ (U w ∗ (U w -∗ A) ∗ B ∗ C) := by sep_perm
  refine Entails.trans hpullQ (pure_sepConj_elim_left fun hQ => ?_)
  refine Entails.trans ?_ (sepExists_intro _ w)
  refine pure_sepConj_intro_left ⟨hPw, hQ⟩ ?_
  refine sepConj_mono_right (U w) (sepImp_intro ?_)
  refine pure_sepConj_intro_left hR ?_
  exact Entails.trans (by sep_perm) (sepConj_mono_left (B ∗ C) (sepImp_mp_swap (U w) A))

private theorem sessionStructure_head_and_rem_lt (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (sd : ProtoSessionData) : SessionStructureOwn block p .full sd ⊢ ∃ₛ wCap : BitVec 64, ⌜wCap ≠ vecNoneNicheWord ∧ sd.remoteIdentityPublic.length < 2 ^ 63⌝ ∗ ptsToU64 p .full wCap ∗ (ptsToU64 p .full wCap -∗ SessionStructureOwn block p .full sd) := by
  unfold SessionStructureOwn
  exact extract_head_and_second_pure (rustVecU8_head_cap block p sd.localIdentityPublic) (rustVecU8_len_lt63 block (p + 0x18#64) sd.remoteIdentityPublic)
set_option maxHeartbeats 400000 in
/-- Verifies `+0x100c..+0x108c` after `remote_identity_key` returns `Ok(remIkOpt)`: branches to `+0x12c4` on `none` or key mismatch, and to `mdp_ppi_ok_at_1600` (`-> +0x16b4`) when `remIkOpt = some remIk` and `pm.identityKey.publicKey == remIk.publicKey`. -/
private theorem mdp_remote_ik_100c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpFrontArgs) {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {rb0 rb : MachineRegs} {rem pa sa : Nat} {wB0 wD0 : BitVec 64} {dqCt : Dfrac} {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))} {sd : ProtoSessionData} {remIkOpt : Option IdentityKey} {Frame : SepProp} {post : BitVec 64 → SepProp} (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hrt : RuntimeSatisfiesModule pl) (hlog : ctx ⊢ MaxLogOffCtx pl) {abortPre : SepProp} (hp : CliExtProtocol onExit pl ctx m F K pops abortPre) (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat) (hrem : 80 + m.mallocStackNeed ≤ rem) (hpa : mallocPhysCost 70 ≤ pa) (hsa : mallocSlotsCost 70 ≤ sa) (hsp : rb.sp = rb0.sp - 0xcf0#64) (hx19 : rb.x19 = a.futPtr) (hx20 : rb.x20 = a.pollSretPtr) (hx25 : rb.x25 = a.futPtr + 0x4f2#64) (hx26 : rb.x26 = (rb0.sp - 0xcf0#64) + 0x380#64) (hx28 : rb.x28 = a.cxPtr) (hx29 : rb.x29 = rb0.sp - 0x60#64) (hsimd : SimdV10To15Eq rb0 rb) (hcont_err : (remIkOpt = none ∨ ∃ remIk, remIkOpt = some remIk ∧ (pm.identityKey.publicKey == remIk.publicKey) = false) → ∀ paE saE w0 tail40 rErr, pa - mallocPhysCost 70 ≤ paE → sa - mallocSlotsCost 70 ≤ saE → tail40.length = 40 → rErr.sp = rb0.sp - 0xcf0#64 → rErr.x19 = a.futPtr → rErr.x20 = a.pollSretPtr → rErr.x27 = (rb0.sp - 0xcf0#64) + 0x220#64 → rErr.x23 = w0 → rErr.x22.truncate 32 = word32OfBytesLE tail40 0 → SimdV10To15Eq rb0 rErr → Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x3558#64) (MdpErr3558Pre m a rb0 rErr rem paE saE w0 tail40 [] (some sd) ctx (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ Frame)) post) (hok : ∀ remIk pko20 rOut, remIkOpt = some remIk → (pm.identityKey.publicKey == remIk.publicKey) = true → MdpPko20Match none none pko20 → rOut.sp = rb0.sp - 0xcf0#64 → rOut.x19 = a.futPtr → rOut.x25 = a.pollSretPtr → rOut.x26 = (rb0.sp - 0xcf0#64) + 0x380#64 → rOut.x27 = a.remoteAddrPtr → rOut.x28 = a.cxPtr → rOut.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rOut → Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x16b4#64) (MdpStageBEntryPre m a rb0 rOut rem pa sa dqCt pm innerAddrs [] sd pko20 ctx Frame) post) : let spF := rb0.sp - 0xcf0#64; Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x100c#64) (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗ MdpPpiFutErrOwn m a [] (some sd) ∗ PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ RemoteIkResultOwn m.Block (spF + 0x3f0#64) .full (.ok remIkOpt) ∗ ptsToUninit spF 0x90 ∗ ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗ ptsToUninit (spF + 0x98#64) 0x18 ∗ ptsToU64 (spF + 0xb0#64) .full wB0 ∗ ptsToUninit (spF + 0xb8#64) 0x18 ∗ ptsToU64 (spF + 0xd0#64) .full wD0 ∗ ptsToUninit (spF + 0xd8#64) 0x318 ∗ ptsToUninit (spF + 0x428#64) 0x858 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa sa ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcf0#64
  have hsp_lt : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; fast_bv
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; fast_bv
  have h428 : ptsToUninit (spF + 0x428#64) 0x858 = (ptsToUninit (spF + 0x428#64) 0x508 ∗ ptsToUninit (spF + 0x930#64) 4 ∗ ptsToUninit (spF + 0x934#64) 2 ∗ ptsToUninit (spF + 0x936#64) 0x16a ∗ ptsToUninit (spF + 0xaa0#64) 8 ∗ ptsToUninit (spF + 0xaa8#64) 2 ∗ ptsToUninit (spF + 0xaaa#64) 0x1d6) := by rw [split_uninit (spF + 0x428#64) 0x508 0x350 0x858, show (spF + 0x428#64) + 0x508#64 = spF + 0x930#64 by fast_bv, split_uninit (spF + 0x930#64) 4 0x34c 0x350, show (spF + 0x930#64) + 4#64 = spF + 0x934#64 by fast_bv, split_uninit (spF + 0x934#64) 2 0x34a 0x34c, show (spF + 0x934#64) + 2#64 = spF + 0x936#64 by fast_bv, split_uninit (spF + 0x936#64) 0x16a 0x1e0 0x34a, show (spF + 0x936#64) + 0x16a#64 = spF + 0xaa0#64 by fast_bv, split_uninit (spF + 0xaa0#64) 8 0x1d8 0x1e0, show (spF + 0xaa0#64) + 8#64 = spF + 0xaa8#64 by fast_bv, split_uninit (spF + 0xaa8#64) 2 0x1d6 0x1d8, show (spF + 0xaa8#64) + 2#64 = spF + 0xaaa#64 by fast_bv]
  sep_rw [Entails.of_eq h428]
  cases remIkOpt with
  | none =>
    dsimp only [RemoteIkResultOwn]; sym_open_inv as ⟨pad54, _, hpad54⟩
    have hp54 : ptsTo ((spF + 0x3f0#64) + 2#64) .full pad54 = (ptsTo (spF + 0x3f2#64) .full (pad54.take 32) ∗ ptsTo (spF + 0x412#64) .full (pad54.drop 32)) := by
      conv_lhs => rw [← List.take_append_drop 32 pad54]
      rw [ptsTo_append (by simp [hpad54]), show (pad54.take 32).length = 32 by simp [hpad54]]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have ht32 := split_ptsTo_32_4_2_8_8_8_2 (spF + 0x3f2#64) (bs := pad54.take 32) (by simp [hpad54])
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at ht32
    sep_rw [Entails.of_eq hp54]; sep_rw [Entails.of_eq ht32]
    refine reaches_with_mdpSub mdpWin100cAtom 0x100c 0 hpl hctx mdpWin100cAtom_ok rfl
      (by sep_frame; exact Entails.rfl) fun [_] hcode _ => ?_
    have _ := hcode
    rw [regs_eq_of_fields rb { rb with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64 } (hsp := hsp) (h19 := hx19) (h20 := hx20) (h25 := hx25) (h26 := hx26)]
    sym_steps; sym_bind_regs rN; exit_mdp2_to ctx 0x12c4#64
    have hrem22 : (pad54.drop 32).length = 22 := by simp [hpad54]
    refine reaches_forget_u8 (spF + 0x3f0#64) 0#8 (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u8 ((spF + 0x3f0#64) + 1#64) 0#8 (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u32 (spF + 0x3f2#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u16 (spF + 0x3f6#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x3f8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x400#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x408#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u16 (spF + 0x410#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len (spF + 0x412#64) 22 hrem22 (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u32 (spF + 0x930#64) _ (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u16 (spF + 0x934#64) _ (by dsimp only [ptsToU16]; sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xaa0#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u16 (spF + 0xaa8#64) _ (by dsimp only [ptsToU16]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x3f0#64) 1 1 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x3f0#64) 2 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x3f0#64) 6 2 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x3f0#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x3f0#64) 16 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x408#64) 8 2 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x408#64) 10 22 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x408#64) 32 0x508 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x408#64) 0x528 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x408#64) 0x52c 2 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x408#64) 0x52e 0x16a (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x408#64) 0x698 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x408#64) 0x6a0 2 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x408#64) 0x6a2 0x1d6 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by dsimp only [ptsToU64, spF]; simp only [Nat.reduceAdd]; sep_perm)
      (mdp_err_str_12c4 (rb := rN) (wB0 := wB0) (wD0 := wD0) m a hpl hctx hrt_ctx hm hrt hlog ha hsp0 hf_le (by pm_omega) hpa hsa
        rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimd) (hcont_err (Or.inl rfl)))
  | some remIk =>
    dsimp only [RemoteIkResultOwn, IdentityKeyAt, PublicKeyAt]
    sym_open_inv as ⟨pad22, _, hpad22, _⟩
    have hbs32 : remIk.publicKey.bytes.toList.length = 32 := remIk.publicKey.bytes.property; have ht32 := split_ptsTo_32_4_2_8_8_8_2 ((spF + 0x3f0#64) + 2#64) hbs32
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at ht32
    sep_rw [Entails.of_eq ht32]
    dsimp only [PreKeySignalMessageOwn, IdentityKeyAt, MdpPpiFutErrOwn, MdpPpiEnv]
    sym_open_inv as ⟨pad7Pm, hct_248, hpad7Pm⟩
    have hrepack_pm : (LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn m.Block a.ctPtr dqCt pm.message innerAddrs ∗ LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId ∗ LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗ LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗ PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗ PublicKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey.publicKey ∗ ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗ ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗ ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗ ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm) ⊢ PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs := by
      unfold PreKeySignalMessageOwn IdentityKeyAt
      refine Entails.trans ?_ (sepExists_intro _ pad7Pm)
      rw [pure_eq_emp ⟨hct_248, hpad7Pm⟩, emp_sepConj]; exact Entails.rfl
    refine reaches_with_mdpSub mdpWin100cAtom 0x100c 0 hpl hctx mdpWin100cAtom_ok rfl
      (by sep_frame; exact Entails.rfl) fun [_] hcode hven => ?_
    have _ := hcode; have hv64 := hven mdpWin100cAtom.id 0x64; have _ := hv64
    rw [regs_eq_of_fields rb { rb with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 } (hsp := hsp) (h19 := hx19) (h20 := hx20) (h25 := hx25) (h26 := hx26) (h28 := hx28) (h29 := hx29)]
    sym_steps to 0x30
    refine reaches_forget_u8 (spF + 0x3f0#64) 0#8 (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u8 ((spF + 0x3f0#64) + 1#64) 1#8 (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u32 (spF + 0x3f2#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u16 (spF + 0x3f6#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x3f8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x400#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x408#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u16 (spF + 0x410#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x3f0#64) 1 1 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x3f0#64) 2 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x3f0#64) 6 2 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x3f0#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x3f0#64) 16 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x3f0#64) 24 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    have h3f0_dst : ptsToUninit (spF + 0x3f0#64) 32 = (ptsToUninit (spF + 0x3f0#64) 4 ∗ ptsToUninit (spF + 0x3f4#64) 2 ∗ ptsToUninit (spF + 0x3f6#64) 8 ∗ ptsToUninit (spF + 0x3fe#64) 8 ∗ ptsToUninit (spF + 0x406#64) 8 ∗ ptsToUninit (spF + 0x40e#64) 2) := by rw [split_uninit (spF + 0x3f0#64) 4 28 32, show (spF + 0x3f0#64) + 4#64 = spF + 0x3f4#64 by fast_bv, split_uninit (spF + 0x3f4#64) 2 26 28, show (spF + 0x3f4#64) + 2#64 = spF + 0x3f6#64 by fast_bv, split_uninit (spF + 0x3f6#64) 8 18 26, show (spF + 0x3f6#64) + 8#64 = spF + 0x3fe#64 by fast_bv, split_uninit (spF + 0x3fe#64) 8 10 18, show (spF + 0x3fe#64) + 8#64 = spF + 0x406#64 by fast_bv, split_uninit (spF + 0x406#64) 8 2 10, show (spF + 0x406#64) + 8#64 = spF + 0x40e#64 by fast_bv]
    sep_rw [Entails.of_eq h3f0_dst]
    sym_steps to 0x64
    have hjoin_rem : (ptsTo (spF + 1008#64) .full (leBytes32 (word32OfBytesLE remIk.publicKey.bytes.toList 0)) ∗ ptsTo (spF + 1012#64) .full (leBytes16 (word16OfBytesLE (remIk.publicKey.bytes.toList.drop 4) 0)) ∗ ptsTo ((spF + 0x380#64) + 118#64) .full (leBytes64 (word64OfBytesLE (remIk.publicKey.bytes.toList.drop 6) 0)) ∗ ptsTo ((spF + 0x380#64) + 126#64) .full (leBytes64 (word64OfBytesLE (remIk.publicKey.bytes.toList.drop 14) 0)) ∗ ptsTo ((spF + 0x380#64) + 134#64) .full (leBytes64 (word64OfBytesLE (remIk.publicKey.bytes.toList.drop 22) 0)) ∗ ptsTo (spF + 1038#64) .full (leBytes16 (word16OfBytesLE (remIk.publicKey.bytes.toList.drop 30) 0))) ⊢ PublicKeyAt (spF + 1008#64) .full remIk.publicKey := by
      have hj := (split_ptsTo_32_4_2_8_8_8_2 (spF + 1008#64) hbs32).symm
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hj ⊢
      dsimp only [PublicKeyAt]
      rw [pure_eq_emp (by fast_bv : (spF + 1008#64).toNat + 32 ≤ 2 ^ 64), emp_sepConj, ← hj]
      dsimp only [ptsToU16, ptsToU32, ptsToU64]; exact Entails.rfl
    refine reaches_apply_sub hjoin_rem (by sep_frame; exact Entails.rfl) ?_
    sym_call (liftMdpSymOk mdpWin100cAtom 0x100c (hp.public_key_eq_ok (a.ctPtr + 200#64) (spF + 1008#64) dqCt .full pm.identityKey.publicKey remIk.publicKey))
    sym_bind_regs rEq; have hcsEq := ‹CalleeSavedPreserved _ _›
    have hsimdEq : SimdV10To15Eq rb0 rEq := simdV10To15Eq_upd (simdV10To15Eq_step hsimd hcsEq)
    sym_open_inv as ⟨hx0_ret⟩
    by_cases heq_pk : (pm.identityKey.publicKey == remIk.publicKey) = true
    · have hx0_1 : rEq.x0 = 1#64 := by simpa [heq_pk] using hx0_ret
      rw [regs_eq_of_fields rEq { rEq with x0 := 1#64 } (h0 := hx0_1)]
      sym_steps; sym_bind_regs rOk2; have hsimdOk2 : SimdV10To15Eq rb0 rOk2 := simdV10To15Eq_upd hsimdEq
      exit_mdp2_to ctx 0x1600#64
      refine reaches_apply_sub hrepack_pm (by sep_frame; exact Entails.rfl) ?_
      dsimp only [PublicKeyAt]; sym_open_inv as ⟨_⟩
      refine reaches_forget_ptsTo_len (spF + 1008#64) 32 hbs32 (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len ((spF + 0x3f0#64) + 0x22#64) 22 hpad22 (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u32 (spF + 0x930#64) _ (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u16 (spF + 0x934#64) _ (by dsimp only [ptsToU16]; sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xaa0#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u16 (spF + 0xaa8#64) _ (by dsimp only [ptsToU16]; sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xb0#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x318 32 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x338 2 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x33a 22 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x350 0x508 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0xd8#64) 0x858 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x85c 2 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x85e 0x16a (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x9c8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x9d0 2 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x9d2 0x1d6 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      have hpko_match : MdpPko20Match none none (leBytes32 2#32 ++ (leBytes32 (rEq.x22.truncate 32) ++ (leBytes32 0#32 ++ (leBytes32 (rEq.x24.truncate 32) ++ leBytes32 (wD0.truncate 32))))) := by
        have hw := pko20_words 2#32 (rEq.x22.truncate 32) 0#32 (rEq.x24.truncate 32) (wD0.truncate 32)
        exact ⟨hw.1, hw.2.1⟩
      exact Reaches.mono_pre (by dsimp only [ptsToU64, MdpPpiEnv, spF]; simp only [Nat.reduceAdd]; sep_perm)
        (mdp_ppi_ok_at_1600 (rb := rOk2) m a hpl hctx ha hsp0 hf_le (by pm_omega)
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimdOk2
          (hok remIk _ · rfl heq_pk hpko_match))
    · have heq_f : (pm.identityKey.publicKey == remIk.publicKey) = false := Bool.eq_false_iff.mpr heq_pk
      have hx0_0 : rEq.x0 = 0#64 := by simpa [heq_f] using hx0_ret
      rw [regs_eq_of_fields rEq { rEq with x0 := 0#64 } (h0 := hx0_0)]
      sym_steps; sym_bind_regs rMis; have hsimdMis : SimdV10To15Eq rb0 rMis := simdV10To15Eq_upd hsimdEq
      exit_mdp2_to ctx 0x12c4#64
      refine reaches_apply_sub hrepack_pm (by sep_frame; exact Entails.rfl) ?_
      dsimp only [PublicKeyAt]; sym_open_inv as ⟨_⟩
      refine reaches_forget_ptsTo_len (spF + 1008#64) 32 hbs32 (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len ((spF + 0x3f0#64) + 0x22#64) 22 hpad22 (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u32 (spF + 0x930#64) _ (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u16 (spF + 0x934#64) _ (by dsimp only [ptsToU16]; sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xaa0#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u16 (spF + 0xaa8#64) _ (by dsimp only [ptsToU16]; sep_frame; exact Entails.rfl) ?_
      have h32_sp : ptsToUninit (spF + 1008#64) 32 = (ptsToUninit (spF + 0x3f0#64) 24 ∗ ptsToUninit (spF + 0x408#64) 8) := by rw [show spF + 1008#64 = spF + 0x3f0#64 from rfl, split_uninit (spF + 0x3f0#64) 24 8 32, show (spF + 0x3f0#64) + 24#64 = spF + 0x408#64 by fast_bv]
      sep_rw [Entails.of_eq h32_sp]
      refine reaches_merge_uninit (spF + 0x408#64) 8 2 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x408#64) 10 22 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x408#64) 32 0x508 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x408#64) 0x528 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x408#64) 0x52c 2 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x408#64) 0x52e 0x16a (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x408#64) 0x698 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x408#64) 0x6a0 2 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x408#64) 0x6a2 0x1d6 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      exact Reaches.mono_pre (by dsimp only [ptsToU64, MdpPpiFutErrOwn, MdpPpiEnv, spF]; simp only [Nat.reduceAdd]; sep_perm)
        (mdp_err_str_12c4 (rb := rMis) (wB0 := wB0) (wD0 := wD0) m a hpl hctx hrt_ctx hm hrt hlog ha hsp0 hf_le (by pm_omega) hpa hsa
          rfl rfl rfl rfl rfl hsimdMis (hcont_err (Or.inr ⟨remIk, rfl, heq_f⟩)))
set_option maxHeartbeats 400000 in
private theorem mdp_front_promote_matched_08dc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpFrontArgs) {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {rb0 rb : MachineRegs} {rem paP saP : Nat} {wB0 wD0 : BitVec 64} {dqCt : Dfrac} {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))} {sd : ProtoSessionData} {Frame : SepProp} {post : BitVec 64 → SepProp} (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hrt : RuntimeSatisfiesModule pl) (hlog : ctx ⊢ MaxLogOffCtx pl) {abortPre : SepProp} (hp : CliExtProtocol onExit pl ctx m F K pops abortPre) (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat) (hrem : 80 + m.mallocStackNeed + pops.callStack ≤ rem) (hpa70 : mallocPhysCost 70 ≤ paP) (hsa70 : mallocSlotsCost 70 ≤ saP) (hsp : rb.sp = rb0.sp - 0xcf0#64) (hx19 : rb.x19 = a.futPtr) (hx20 : rb.x20 = a.pollSretPtr) (hx25 : rb.x25 = a.futPtr + 0x4f2#64) (hx28 : rb.x28 = a.cxPtr) (hx29 : rb.x29 = rb0.sp - 0x60#64) (hsimd : SimdV10To15Eq rb0 rb) (hcont_err : (let remIkRes : Except SignalProtocolError (Option IdentityKey) := if sd.remoteIdentityPublic.isEmpty then .ok none else (decodeIdentityKey sd.remoteIdentityPublic).map some; (∃ e, remIkRes = .error e) ∨ remIkRes = .ok none ∨ (∃ remIk, remIkRes = .ok (some remIk) ∧ (pm.identityKey.publicKey == remIk.publicKey) = false)) → ∀ paE saE w0 tail40 rErr, paP - mallocPhysCost 70 ≤ paE → saP - mallocSlotsCost 70 ≤ saE → tail40.length = 40 → rErr.sp = rb0.sp - 0xcf0#64 → rErr.x19 = a.futPtr → rErr.x20 = a.pollSretPtr → rErr.x27 = (rb0.sp - 0xcf0#64) + 0x220#64 → rErr.x23 = w0 → rErr.x22.truncate 32 = word32OfBytesLE tail40 0 → SimdV10To15Eq rb0 rErr → Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x3558#64) (MdpErr3558Pre m a rb0 rErr rem paE saE w0 tail40 [] (some sd) ctx (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ Frame)) post) (hok_promoted : ∀ remIk pko20 rOut, (if sd.remoteIdentityPublic.isEmpty then .ok none else (decodeIdentityKey sd.remoteIdentityPublic).map some) = .ok (some remIk) → (pm.identityKey.publicKey == remIk.publicKey) = true → MdpPko20Match none none pko20 → rOut.sp = rb0.sp - 0xcf0#64 → rOut.x19 = a.futPtr → rOut.x25 = a.pollSretPtr → rOut.x26 = (rb0.sp - 0xcf0#64) + 0x380#64 → rOut.x27 = a.remoteAddrPtr → rOut.x28 = a.cxPtr → rOut.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rOut → Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x16b4#64) (MdpStageBEntryPre m a rb0 rOut rem paP saP dqCt pm innerAddrs [] sd pko20 ctx Frame) post) : let spF := rb0.sp - 0xcf0#64; Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x08dc#64) (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗ SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) ∗ ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗ MdpPpiEnv pl a ∗ ptsToUninit (a.futPtr + 0x398#64) 0x60 ∗ ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗ ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗ ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5 ∗ PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ ptsToUninit spF 0x90 ∗ ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗ ptsToUninit (spF + 0x98#64) 0x10 ∗ ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗ ptsToU64 (spF + 0xb0#64) .full wB0 ∗ ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗ ptsToU64 (spF + 0xd0#64) .full wD0 ∗ ptsToUninit (spF + 0xd8#64) 0x318 ∗ ptsToUninit (spF + 0x3f0#64) 56 ∗ ptsToUninit (spF + 0x428#64) 0x858 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paP saP ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcf0#64
  have hsret_48 : a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 := ha.2.2.1; have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; fast_bv
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; fast_bv
  have h3f0_al : (spF + 0x3f0#64).toNat % 8 = 0 := by dsimp only [spF]; fast_bv
  have h3f0_56 : (spF + 1008#64).toNat + 56 ≤ 2 ^ 64 := by fast_bv
  have hst_rik : pops.callStack ≤ rem := by pm_omega
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn, MdpPpiEnv]
  sym_open_inv as ⟨hrec_368⟩
  have hf8_eq : (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 := by fast_bv
  rw [hf8_eq]
  refine reaches_apply_sub (sessionStructure_head_and_rem_lt m.Block (a.futPtr + 0xf8#64) sd)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨wCap, hwCap_ne, hrem_lt63⟩
  refine reaches_with_mdpSub mdpWin0830Atom 0x0830 0xac hpl hctx mdpWin0830Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode hven => ?_
  have _ := hcode; have hvc0 := hven mdpWin0830Atom.id 0xc0; have _ := hvc0
  rw [regs_eq_of_fields rb { rb with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x25 := a.futPtr + 0x4f2#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 } (hsp := hsp) (h19 := hx19) (h20 := hx20) (h25 := hx25) (h28 := hx28) (h29 := hx29)]
  sym_steps; sym_branch hbr_niche
  · exact False.elim (neg1_add1_ne_zero hwCap_ne (by simpa using hbr_niche))
  · refine reaches_apply_sub (sepImp_mp_swap (ptsToU64 (a.futPtr + 0xf8#64) .full wCap) (SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd)) (by sep_frame; exact Entails.rfl) ?_
    have h1008_al : (spF + 1008#64).toNat % 8 = 0 := h3f0_al
    sym_steps
    sym_call (liftMdpSymOk mdpWin0830Atom 0x0830 (hp.session_state_remote_ik_ok (spF + 1008#64) (a.futPtr + 0xf8#64) .full sd))
    sym_bind_regs rRik; have hcsRik := ‹CalleeSavedPreserved _ _›
    have hsimdRik : SimdV10To15Eq rb0 rRik := simdV10To15Eq_upd (simdV10To15Eq_step hsimd hcsRik)
    have hrepack_rec : (LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full [] ∗ SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd) ⊢ SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) := by
      unfold SessionRecordRawOwn OptSessionStructureOwn
      rw [hf8_eq, pure_eq_emp hrec_368, emp_sepConj]; exact Entails.rfl
    set remIkRes : Except SignalProtocolError (Option IdentityKey) :=
      if sd.remoteIdentityPublic.isEmpty then .ok none else (decodeIdentityKey sd.remoteIdentityPublic).map some with hremIkRes
    cases hrik : remIkRes with
    | error err =>
      dsimp only [RemoteIkResultOwn]
      sym_open_inv as ⟨pad7E, tail32E, wSpe0, wSpe1, _, hpad7E, htail32E⟩
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hw0_sp := (ptsToU32_pair_u64 (spF + 1016#64) wSpe0).symm
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hw0_sp
      sep_rw [Entails.of_eq hw0_sp]
      sym_steps; sym_bind_regs rE; have hsimdE : SimdV10To15Eq rb0 rE := simdV10To15Eq_upd hsimdRik
      exit_mdp2_to ctx 0x1600#64
      refine reaches_apply_sub hrepack_rec (by sep_frame; exact Entails.rfl) ?_
      let tail40 := leBytes64 wSpe0 ++ (leBytes64 wSpe1 ++ (leBytes64 wD0 ++ (leBytes64 0#64 ++ leBytes64 wB0))); have htws := spe_copy_tail40_words wSpe0 wSpe1 wD0 0#64 wB0
      have hw0_ne : speTagBaseWord + 20#64 ≠ resultOkNeg2Word ∧ speTagBaseWord + 20#64 ≠ (-3#64 : BitVec 64) := by decide
      have hx11_e : rE.x11 = speTagBaseWord + 20#64 := by dsimp only [rE, speTagBaseWord]; decide
      refine reaches_apply_sub (spe_copy20_sret_wand m.Block a.pollSretPtr tail40 hsret_48 htws.1)
        (by rw [emp_sepConj]; exact Entails.rfl) ?_
      refine reaches_forget_u8 (a.futPtr + 0x4f1#64) 0#8 (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u8 (a.futPtr + 0x4f2#64) 0#8 (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x488#64) 0x69 1 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xa8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x98#64) 0x10 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xb8#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0xc0#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xc8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xb8#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xb8#64) 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u8 (spF + 1008#64) 1#8 (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len (spF + 1009#64) 7 hpad7E (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u32 (spF + 1016#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u32 (spF + 1020#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 1024#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len (spF + 1032#64) (bs := tail32E) 32 htail32E (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x318 1 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x319 7 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0xd8#64) 0x320 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x324 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x328 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x330 32 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x350 0x858 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      have hd0_sp : ptsToU64 (spF + 0xd0#64) .full wD0 = ptsToU64 (spF + 0xd0#64) .full (word64OfBytesLE (tail40.drop 16) 0) := by rw [← htws.2.2.2.1]
      have hb0_sp : ptsToU64 (spF + 0xb0#64) .full wB0 = ptsToU64 (spF + 0xb0#64) .full (word64OfBytesLE (tail40.drop 32) 0) := by rw [← htws.2.2.2.2.2]
      sep_rw [Entails.of_eq hd0_sp]; sep_rw [Entails.of_eq hb0_sp]
      refine Reaches.mono_pre ?_ (mdp_ppi_err_at_1600 (rb := rE) (w0 := speTagBaseWord + 20#64) (tail40 := tail40) (prev := []) (curr := some sd) (Frame := PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ Frame) m a hpl hctx hlog ha hsp0 hf_le (by pm_omega) hw0_ne htws.1 rfl rfl rfl rfl rfl hx11_e (by dsimp only [rE]; rw [htws.2.1]; simp) (by dsimp only [rE]; rw [htws.2.1]; simp) (by dsimp only [rE]; rw [htws.2.2.1]) (by dsimp only [rE]; rw [htws.2.2.1]; exact rfl) (by dsimp only [rE]; rw [htws.2.2.2.2.1]) (by dsimp only [rE]; rw [htws.2.2.2.2.1]; decide) hsimdE (hcont_err (Or.inl ⟨err, hrik⟩) paP saP (speTagBaseWord + 20#64) tail40 · (by pm_omega) (by pm_omega) htws.1))
      dsimp only [MdpPpiFutErrOwn, MdpPpiEnv, MdpPpiStackErrOwn, spF]; sep_perm
    | ok remIkOpt =>
      have hstep_100c : Reaches onExit ((shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0830Atom.id 0x0830).atomAddr mdpWin0830Atom.id + 0xc4#64) ((CodeAtomLoaded mdpWin0830Atom (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0830Atom.id 0x0830) ∗ ctx) ∗ regsOwn rRik ∗ StackBelow spF rem ∗ RemoteIkResultOwn m.Block (spF + 1008#64) .full (.ok remIkOpt)) (fun pc' => ⌜pc' = pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x100c#64⌝ ∗ ∃ₛ r100c, ⌜r100c.sp = spF ∧ r100c.x19 = a.futPtr ∧ r100c.x20 = a.pollSretPtr ∧ r100c.x25 = a.futPtr + 0x4f2#64 ∧ r100c.x26 = spF + 0x380#64 ∧ r100c.x28 = a.cxPtr ∧ r100c.x29 = rb0.sp - 0x60#64 ∧ SimdV10To15Eq rb0 r100c⌝ ∗ ctx ∗ regsOwn r100c ∗ StackBelow spF rem ∗ RemoteIkResultOwn m.Block (spF + 0x3f0#64) .full (.ok remIkOpt)) := by
        cases remIkOpt with
        | none =>
          dsimp only [RemoteIkResultOwn]; sym_open_inv as ⟨p54, hp56, hl54⟩
          sym_steps; sym_bind_regs rN; exit_mdp2_to ctx 0x100c#64; refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
          refine Entails.trans ?_ (sepExists_intro _ rN)
          refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, simdV10To15Eq_upd hsimdRik⟩ ?_
          have hre : (ptsToU8 (spF + 1008#64) .full 0#8 ∗ ptsToU8 ((spF + 1008#64) + 1#64) .full 0#8 ∗ ptsTo ((spF + 1008#64) + 2#64) .full p54) ⊢ RemoteIkResultOwn m.Block (spF + 0x3f0#64) .full (.ok none) := by
            unfold RemoteIkResultOwn; refine Entails.trans ?_ (sepExists_intro _ p54)
            rw [show spF + 1008#64 = spF + 0x3f0#64 from rfl, pure_eq_emp ⟨hp56, hl54⟩, emp_sepConj]; exact Entails.rfl
          exact Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hre)))
        | some ik =>
          dsimp only [RemoteIkResultOwn]; sym_open_inv as ⟨p22, hp56, hl22⟩
          sym_steps; sym_bind_regs rN; exit_mdp2_to ctx 0x100c#64; refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
          refine Entails.trans ?_ (sepExists_intro _ rN)
          refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, simdV10To15Eq_upd hsimdRik⟩ ?_
          have hre : (ptsToU8 (spF + 1008#64) .full 0#8 ∗ ptsToU8 ((spF + 1008#64) + 1#64) .full 1#8 ∗ IdentityKeyAt ((spF + 1008#64) + 2#64) .full ik ∗ ptsTo ((spF + 1008#64) + 0x22#64) .full p22) ⊢ RemoteIkResultOwn m.Block (spF + 0x3f0#64) .full (.ok (some ik)) := by
            unfold RemoteIkResultOwn; refine Entails.trans ?_ (sepExists_intro _ p22)
            rw [show spF + 1008#64 = spF + 0x3f0#64 from rfl, pure_eq_emp ⟨hp56, hl22⟩, emp_sepConj]; exact Entails.rfl
          exact Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hre)))
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hstep_100c fun pc' => ?_
      sym_open_inv as ⟨r100c, hpc', hsp1, h19_1, h20_1, h25_1, h26_1, h28_1, h29_1, hs1⟩; rw [hpc']
      refine reaches_apply_sub hrepack_rec (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u8 (a.futPtr + 0x4f1#64) 0#8 (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u8 (a.futPtr + 0x4f2#64) 0#8 (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x488#64) 0x69 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0xa8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x98#64) 0x10 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xb8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xc0#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xc8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xb8#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0xb8#64) 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      exact Reaches.mono_pre (by dsimp only [MdpPpiFutErrOwn, MdpPpiEnv, spF]; sep_perm)
        (mdp_remote_ik_100c (rb := r100c) (wB0 := wB0) (wD0 := wD0) m a hpl hctx hrt_ctx hm hrt hlog hp ha hsp0 hf_le
          (by pm_omega) hpa70 hsa70 hsp1 h19_1 h20_1 h25_1 h26_1 h28_1 h29_1 hs1
          (fun herr paE saE w0 t40 rErr hpE hsE ht40 =>
            hcont_err (match herr with
              | Or.inl hnone => Or.inr (Or.inl (hrik.trans (congrArg Except.ok hnone)))
              | Or.inr ⟨remIk, hsome, hneq⟩ => Or.inr (Or.inr ⟨remIk, hrik.trans (congrArg Except.ok hsome), hneq⟩))
              paE saE w0 t40 rErr hpE hsE ht40)
          (fun remIk pko20 rOut hsome heq hpko =>
            hok_promoted remIk pko20 rOut (hrik.trans (congrArg Except.ok hsome)) heq hpko))

set_option maxHeartbeats 400000 in
/-- Verifies `promote_matching_session` and the promoted-session `remote_identity_key` check (`+0x0830 -> +0x0ec0` / `+0x16b4` / `+0x3558`). -/
theorem mdp_front_promote_matching {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpFrontArgs) {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {rb0 rb : MachineRegs} {rem pa sa : Nat} {wB0 wD0 : BitVec 64} {dqCt : Dfrac} {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))} {curr : Option ProtoSessionData} {Frame : SepProp} {post : BitVec 64 → SepProp} (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hrt : RuntimeSatisfiesModule pl) (hlog : ctx ⊢ MaxLogOffCtx pl) {abortPre : SepProp} (hp : CliExtProtocol onExit pl ctx m F K pops abortPre) (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat) (hrem : 80 + m.mallocStackNeed + m.freeStackNeed + pops.callStack ≤ rem) (hpa : 2200000 + pops.callPhys ≤ pa) (hsa : 128 + pops.callSlots ≤ sa) (hpm_bnd : pops.promoteMatchingBounded [] curr) (hdom_pm : ∀ matched prev' curr', pops.promoteMatch [] curr pm.messageVersion.toNat pm.baseKey.serialize = some (matched, prev', curr') → prev' = [] ∧ (matched = true → ∃ sd, curr' = some sd)) (hsp : rb.sp = rb0.sp - 0xcf0#64) (hx0 : rb.x0 = a.ctPtr + 168#64) (hx9 : rb.x9 = a.ctPtr) (hx19 : rb.x19 = a.futPtr) (hx20 : rb.x20 = a.pollSretPtr) (hx22 : rb.x22 = a.signedPreKeyStorePtr) (hx23 : rb.x23 = a.futPtr + 0xe0#64) (hx24 : rb.x24 = pl.atomAddr signedPreKeyStoreVtAtom.id) (hx27 : rb.x27 = a.futPtr + 0x398#64) (hx28 : rb.x28 = a.cxPtr) (hx29 : rb.x29 = rb0.sp - 0x60#64) (hsimd : SimdV10To15Eq rb0 rb) (hcont_err : (pops.promoteMatch [] curr pm.messageVersion.toNat pm.baseKey.serialize = none ∨ (∃ curr', pops.promoteMatch [] curr pm.messageVersion.toNat pm.baseKey.serialize = some (false, [], curr') ∧ pm.messageVersion = 3#8) ∨ (∃ sd, pops.promoteMatch [] curr pm.messageVersion.toNat pm.baseKey.serialize = some (true, [], some sd) ∧ (let remIkRes : Except SignalProtocolError (Option IdentityKey) := if sd.remoteIdentityPublic.isEmpty then .ok none else (decodeIdentityKey sd.remoteIdentityPublic).map some; (∃ e, remIkRes = .error e) ∨ remIkRes = .ok none ∨ (∃ remIk, remIkRes = .ok (some remIk) ∧ (pm.identityKey.publicKey == remIk.publicKey) = false)))) → ∀ prevE currE paE saE w0 tail40 rErr, pa - (2200000 + pops.callPhys) ≤ paE → sa - (128 + pops.callSlots) ≤ saE → tail40.length = 40 → rErr.sp = rb0.sp - 0xcf0#64 → rErr.x19 = a.futPtr → rErr.x20 = a.pollSretPtr → rErr.x27 = (rb0.sp - 0xcf0#64) + 0x220#64 → rErr.x23 = w0 → rErr.x22.truncate 32 = word32OfBytesLE tail40 0 → SimdV10To15Eq rb0 rErr → Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x3558#64) (MdpErr3558Pre m a rb0 rErr rem paE saE w0 tail40 prevE currE ctx (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ Frame)) post) (hok_promoted : ∀ sd remIk paOk saOk pko20 rOut, pops.promoteMatch [] curr pm.messageVersion.toNat pm.baseKey.serialize = some (true, [], some sd) → (if sd.remoteIdentityPublic.isEmpty then .ok none else (decodeIdentityKey sd.remoteIdentityPublic).map some) = .ok (some remIk) → (pm.identityKey.publicKey == remIk.publicKey) = true → MdpPko20Match none none pko20 → pa - (1100000 + pops.callPhys) ≤ paOk → sa - (64 + pops.callSlots) ≤ saOk → rOut.sp = rb0.sp - 0xcf0#64 → rOut.x19 = a.futPtr → rOut.x25 = a.pollSretPtr → rOut.x26 = (rb0.sp - 0xcf0#64) + 0x380#64 → rOut.x27 = a.remoteAddrPtr → rOut.x28 = a.cxPtr → rOut.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rOut → Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x16b4#64) (MdpStageBEntryPre m a rb0 rOut rem paOk saOk dqCt pm innerAddrs [] sd pko20 ctx Frame) post) (hcont_ppi : ∀ curr' pa3 sa3 rPpi, pops.promoteMatch [] curr pm.messageVersion.toNat pm.baseKey.serialize = some (false, [], curr') → pm.messageVersion ≠ 3#8 → pa - (1100000 + pops.callPhys) ≤ pa3 → sa - (64 + pops.callSlots) ≤ sa3 → rPpi.sp = rb0.sp - 0xcf0#64 → rPpi.x8 = a.ctPtr → rPpi.x19 = a.futPtr → rPpi.x20 = a.pollSretPtr → rPpi.x22 = a.signedPreKeyStorePtr → rPpi.x24 = pl.atomAddr signedPreKeyStoreVtAtom.id → rPpi.x25 = a.futPtr + 0x4f2#64 → rPpi.x27 = a.futPtr + 0x398#64 → rPpi.x28 = a.cxPtr → rPpi.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rPpi → let spF := rb0.sp - 0xcf0#64; Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0ec0#64) (ctx ∗ regsOwn rPpi ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗ SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗ ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗ MdpPpiEnv pl a ∗ ptsToUninit (a.futPtr + 0x398#64) 0x60 ∗ ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗ ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗ ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5 ∗ PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ ptsToUninit spF 0x90 ∗ ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗ ptsToUninit (spF + 0x98#64) 0x10 ∗ ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗ ptsToU64 (spF + 0xb0#64) .full wB0 ∗ ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗ ptsToU64 (spF + 0xd0#64) .full wD0 ∗ ptsToUninit (spF + 0xd8#64) 0xba8 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa3 sa3 ∗ Frame) post) : let spF := rb0.sp - 0xcf0#64; Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0830#64) (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗ SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr ∗ ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗ MdpPpiEnv pl a ∗ ptsToUninit (a.futPtr + 0x398#64) 0x60 ∗ ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗ ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗ ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5 ∗ PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ ptsToUninit spF 0xa8 ∗ ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗ ptsToU64 (spF + 0xb0#64) .full wB0 ∗ ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗ ptsToU64 (spF + 0xd0#64) .full wD0 ∗ ptsToUninit (spF + 0xd8#64) 0xba8 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa sa ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcf0#64
  have hsret_48 : a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 := ha.2.2.1; have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; fast_bv
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; fast_bv
  have h3f0_al : (spF + 0x3f0#64).toNat % 8 = 0 := by dsimp only [spF]; fast_bv
  have hpa33_val : mallocPhysCost 33 ≤ 1081400 := Nat.le_trans (mallocPhysCost_le_linear 33) (by decide); have hsa33_val := mallocSlotsCost_le_const 33; have hpa70_val : mallocPhysCost 70 ≤ 1081450 := Nat.le_trans (mallocPhysCost_le_linear 70) (by decide); have hsa70_val := mallocSlotsCost_le_const 70
  have hpa24_val : mallocPhysCost 24 ≤ 1081400 := Nat.le_trans (mallocPhysCost_le_linear 24) (by decide); have hsa24_val := mallocSlotsCost_le_const 24
  have ha8_sp : ptsToUninit spF 0xa8 = (ptsToUninit spF 0x90 ∗ ptsToUninit (spF + 0x90#64) 8 ∗ ptsToUninit (spF + 0x98#64) 0x10) := by rw [split_uninit spF 0x90 0x18 0xa8, split_uninit (spF + 0x90#64) 8 0x10 0x18, show (spF + 0x90#64) + 8#64 = spF + 0x98#64 by fast_bv]
  have hd8_sp : ptsToUninit (spF + 0xd8#64) 0xba8 = (ptsToUninit (spF + 0xd8#64) 0x318 ∗ ptsToUninit (spF + 0x3f0#64) 16 ∗ ptsToUninit (spF + 0x400#64) 40 ∗ ptsToUninit (spF + 0x428#64) 0x858) := by rw [split_uninit (spF + 0xd8#64) 0x318 0x890 0xba8, show (spF + 0xd8#64) + 0x318#64 = spF + 0x3f0#64 by fast_bv, split_uninit (spF + 0x3f0#64) 16 0x880 0x890, show (spF + 0x3f0#64) + 16#64 = spF + 0x400#64 by fast_bv, split_uninit (spF + 0x400#64) 40 0x858 0x880, show (spF + 0x400#64) + 40#64 = spF + 0x428#64 by fast_bv]
  sep_rw [Entails.of_eq ha8_sp]; sep_rw [Entails.of_eq hd8_sp]
  dsimp only [PreKeySignalMessageOwn]
  sym_open_inv as ⟨pad7Pm, hct_248, hpad7Pm⟩
  have hrepack_pm : (LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn m.Block a.ctPtr dqCt pm.message innerAddrs ∗ LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId ∗ LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗ LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗ PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗ IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗ ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗ ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗ ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗ ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm) ⊢ PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs := by
    unfold PreKeySignalMessageOwn
    refine Entails.trans ?_ (sepExists_intro _ pad7Pm)
    rw [pure_eq_emp ⟨hct_248, hpad7Pm⟩, emp_sepConj]; exact Entails.rfl
  refine reaches_with_mdpSub mdpWin0830Atom 0x0830 0 hpl hctx mdpWin0830Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode hven => ?_
  have _ := hcode; have hv4 := hven mdpWin0830Atom.id 0x4; have hv24 := hven mdpWin0830Atom.id 0x24; have hv68 := hven mdpWin0830Atom.id 0x68; have hva8 := hven mdpWin0830Atom.id 0xa8; have hvc0 := hven mdpWin0830Atom.id 0xc0
  have _ := hv4; have _ := hv24; have _ := hv68; have _ := hva8; have _ := hvc0
  rw [regs_eq_of_fields rb { rb with sp := spF, x0 := a.ctPtr + 168#64, x9 := a.ctPtr, x19 := a.futPtr, x20 := a.pollSretPtr, x22 := a.signedPreKeyStorePtr, x23 := a.futPtr + 0xe0#64, x24 := pl.atomAddr signedPreKeyStoreVtAtom.id, x27 := a.futPtr + 0x398#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 } (hsp := hsp) (h0 := hx0) (h9 := hx9) (h19 := hx19) (h20 := hx20) (h22 := hx22) (h23 := hx23) (h24 := hx24) (h27 := hx27) (h28 := hx28) (h29 := hx29)]
  have hser_len : pm.baseKey.serialize.length = 33 := by simp [PublicKey.serialize]
  have hpa_ser : mallocPhysCost 33 ≤ pa := by pm_omega
  have hsa_ser : mallocSlotsCost 33 ≤ sa := by pm_omega
  have hst_ser : 32 + m.mallocStackNeed ≤ rem := by pm_omega
  sym_steps
  sym_call (liftMdpSymOk mdpWin0830Atom 0x0830 (hp.public_key_serialize_ok (a.ctPtr + 0xa8#64) dqCt pm.baseKey pa sa))
  sym_bind_regs rSer; have hcsSer := ‹CalleeSavedPreserved _ _›
  have hsimdSer : SimdV10To15Eq rb0 rSer := simdV10To15Eq_upd (simdV10To15Eq_step hsimd hcsSer)
  dsimp only [BoxSliceRegsOwn]
  sym_open_inv as ⟨_, hbk_ne, hbk_lt, hbk_len_reg⟩
  simp only [hser_len, show ¬(33 = 0) by decide, ↓reduceIte] at hbk_lt hbk_len_reg ⊢
  rw [regs_eq_of_fields rSer { rSer with x1 := 33#64 } (h1 := hbk_len_reg)]
  sym_steps
  have hw1_ver : ((pm.messageVersion.zeroExtend 64).truncate 32).zeroExtend 64 = BitVec.ofNat 64 pm.messageVersion.toNat := by
    apply BitVec.eq_of_toNat_eq
    have hlt : pm.messageVersion.toNat < 256 := pm.messageVersion.isLt
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by pm_omega : pm.messageVersion.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by pm_omega : pm.messageVersion.toNat < 2 ^ 32)]
  have hver_lt63 : pm.messageVersion.toNat < 2 ^ 63 := Nat.lt_trans pm.messageVersion.isLt (by decide)
  have hbk_lt63 : pm.baseKey.serialize.length < 2 ^ 63 := by rw [hser_len]; decide
  have h3f0_16 : (spF + 1008#64).toNat + 16 ≤ 2 ^ 64 := by fast_bv
  have hpa_pm : pops.callPhys ≤ pa - mallocPhysCost 33 := by pm_omega
  have hsa_pm : pops.callSlots ≤ sa - mallocSlotsCost 33 := by pm_omega
  have hst_pm : pops.callStack ≤ rem := by pm_omega
  have h1008_al : (spF + 1008#64).toNat % 8 = 0 := h3f0_al
  have hrec_ne : a.futPtr + 0xe0#64 ≠ 0#64 := by fast_bv
  have hrec_al : (a.futPtr + 0xe0#64).toNat % 8 = 0 := by have := ha.2.2.2.2.1; fast_bv
  have hx3_ser : (33#64 : BitVec 64) = BitVec.ofNat 64 pm.baseKey.serialize.length := by rw [hser_len]
  sym_call (liftMdpSymOk mdpWin0830Atom 0x0830 (hp.session_record_promote_matching_ok (spF + 1008#64) (a.futPtr + 0xe0#64) rSer.x0 .full [] curr pm.messageVersion.toNat pm.baseKey.serialize (pa - mallocPhysCost 33) (sa - mallocSlotsCost 33)))
  sym_bind_regs rPm; have hcsPm := ‹CalleeSavedPreserved _ _›
  have hsimdPm : SimdV10To15Eq rb0 rPm := simdV10To15Eq_upd (simdV10To15Eq_step hsimdSer hcsPm)
  sym_open_inv as ⟨paP, saP, hpaP, hsaP⟩
  refine reaches_forget_ptsTo_len rSer.x0 (bs := pm.baseKey.serialize) 33 hser_len
    (by sep_frame; exact Entails.rfl) ?_
  cases hpm_res : pops.promoteMatch [] curr pm.messageVersion.toNat pm.baseKey.serialize with
  | none =>
    dsimp only [PromoteMatchingResultOwn]
    sym_open_inv as ⟨prevE, currE, sPtr, sBs, _, hsPtr_ne, _, _⟩
    have hfree_rem : m.freeStackNeed ≤ rem := by pm_omega
    sym_steps; sym_branch hbr_z
    · exact False.elim (hsPtr_ne (by simpa using hbr_z))
    · sym_steps
      sym_call (liftMdpSymOk mdpWin0830Atom 0x0830 (dealloc_no_refund_in_hrm_ctx m rSer.x0 33 paP saP hpl hrt_ctx hm))
      sym_bind_regs rD; have hcsD := ‹CalleeSavedPreserved _ _›
      have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_upd (simdV10To15Eq_step hsimdPm hcsD)
      rw [regs_eq_of_fields rD { rD with x25 := speTagBaseWord + 20#64 } (h25 := by dsimp only [rD, speTagBaseWord]; decide)]
      sym_steps; sym_bind_regs rE; have hsimdE : SimdV10To15Eq rb0 rE := simdV10To15Eq_upd hsimdD
      exit_mdp2_to ctx 0x1600#64
      refine reaches_apply_sub hrepack_pm (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
      let tail40 := leBytes64 sPtr ++ (leBytes64 (BitVec.ofNat 64 sBs.length) ++ (leBytes64 wD0 ++ (leBytes64 0#64 ++ leBytes64 wB0))); have htws := spe_copy_tail40_words sPtr (BitVec.ofNat 64 sBs.length) wD0 0#64 wB0
      have hw0_ne : speTagBaseWord + 20#64 ≠ resultOkNeg2Word ∧ speTagBaseWord + 20#64 ≠ (-3#64 : BitVec 64) := by decide
      refine reaches_apply_sub (spe_copy20_sret_wand m.Block a.pollSretPtr tail40 hsret_48 htws.1)
        (by rw [emp_sepConj]; exact Entails.rfl) ?_
      refine reaches_forget_u8 (a.futPtr + 0x4f1#64) 0#8 (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u8 (a.futPtr + 0x4f2#64) 0#8 (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x488#64) 0x69 1 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xa8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x98#64) 0x10 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xb8#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0xc0#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xc8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xb8#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xb8#64) 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 1008#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 ((spF + 1008#64) + 8#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0xd8#64) 0x318 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x320 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x328 40 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x350 0x858 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      have h90_eq : ptsTo (spF + 144#64) .full (leBytes64 (a.futPtr + 0x398#64)) = ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) := rfl
      have hd0_sp : ptsToU64 (spF + 0xd0#64) .full wD0 = ptsToU64 (spF + 0xd0#64) .full (word64OfBytesLE (tail40.drop 16) 0) := by rw [← htws.2.2.2.1]
      have hb0_sp : ptsToU64 (spF + 0xb0#64) .full wB0 = ptsToU64 (spF + 0xb0#64) .full (word64OfBytesLE (tail40.drop 32) 0) := by rw [← htws.2.2.2.2.2]
      sep_rw [Entails.of_eq h90_eq]; sep_rw [Entails.of_eq hd0_sp]; sep_rw [Entails.of_eq hb0_sp]
      have hx11_e : rE.x11 = speTagBaseWord + 20#64 := rfl
      refine Reaches.mono_pre ?_ (mdp_ppi_err_at_1600 (rb := rE) (w0 := speTagBaseWord + 20#64) (tail40 := tail40) (prev := prevE) (curr := currE) (Frame := PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ Frame) m a hpl hctx hlog ha hsp0 hf_le (by pm_omega) hw0_ne htws.1 rfl rfl rfl rfl rfl hx11_e (by dsimp only [rE]; rw [htws.2.1]) (by dsimp only [rE]; rw [htws.2.1]; exact rfl) (by dsimp only [rE]; rw [htws.2.2.1]) (by dsimp only [rE]; rw [htws.2.2.1]; exact rfl) (by dsimp only [rE]; rw [htws.2.2.2.2.1]) (by dsimp only [rE]; rw [htws.2.2.2.2.1]; decide) hsimdE (hcont_err (Or.inl hpm_res) prevE currE paP saP (speTagBaseWord + 20#64) tail40 · (by pm_omega) (by pm_omega) htws.1))
      dsimp only [MdpPpiFutErrOwn, MdpPpiStackErrOwn, spF]; sep_perm
  | some triple =>
    rcases triple with ⟨matched, prev', curr'⟩
    have ⟨hprev_nil, hsd_some⟩ := hdom_pm matched prev' curr' hpm_res
    subst hprev_nil
    cases matched with
    | false =>
      dsimp only [PromoteMatchingResultOwn, Bool.false_eq_true, ↓reduceIte]
      sym_open_inv as ⟨pad7M, _, hpad7M⟩
      sym_steps; sym_bind_regs rBr
      exit_mdp2_to ctx 0x09b8#64
      refine reaches_apply_sub hrepack_pm (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 1008#64) 0#64 (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u8 ((spF + 1008#64) + 8#64) 0#8 (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len ((spF + 1008#64) + 9#64) 7 hpad7M (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x3f0#64) 8 1 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x3f0#64) 9 7 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      have h400_sp : ptsToUninit (spF + 0x400#64) 40 = (ptsToUninit (spF + 0x400#64) 8 ∗ ptsToUninit (spF + 0x408#64) 32) := by rw [split_uninit (spF + 0x400#64) 8 32 40, show (spF + 0x400#64) + 8#64 = spF + 0x408#64 by fast_bv]
      sep_rw [Entails.of_eq h400_sp]
      refine reaches_merge_uninit (spF + 0x3f0#64) 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x408#64) 32 0x858 (by decide) (by sep_frame; exact Entails.rfl) ?_
      have h90_eq : ptsTo (spF + 144#64) .full (leBytes64 (a.futPtr + 0x398#64)) = ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) := rfl
      sep_rw [Entails.of_eq h90_eq]
      exact Reaches.mono_pre (by dsimp only [spF]; sep_perm)
        (mdp_branch_or_err_09b8 (rb := rBr) (wB0 := wB0) (wD0 := wD0) m a hpl hctx hrt_ctx hm hrt hlog ha hsp0 hf_le
          (by pm_omega) (by pm_omega) (by pm_omega) hbk_ne hbk_lt rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (simdV10To15Eq_upd hsimdPm)
          (fun hv3 paE saE w0 t40 rErr hpE hsE ht40 =>
            hcont_err (Or.inr (Or.inl ⟨curr', hpm_res, hv3⟩)) [] curr' paE saE w0 t40 rErr (by pm_omega) (by pm_omega) ht40)
          (fun hv3_ne rPpi => hcont_ppi curr' paP saP rPpi hpm_res hv3_ne (by pm_omega) (by pm_omega)))
    | true =>
      obtain ⟨sd, rfl⟩ := hsd_some rfl
      dsimp only [PromoteMatchingResultOwn, ↓reduceIte]
      sym_open_inv as ⟨pad7M, _, hpad7M⟩
      have hfree_rem : m.freeStackNeed ≤ rem := by pm_omega
      sym_steps
      sym_call (liftMdpSymOk mdpWin0830Atom 0x0830 (dealloc_no_refund_in_hrm_ctx m rSer.x0 33 paP saP hpl hrt_ctx hm))
      sym_bind_regs rD; have hcsD := ‹CalleeSavedPreserved _ _›
      have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_upd (simdV10To15Eq_step hsimdPm hcsD)
      exit_mdp2_to ctx 0x08dc#64
      refine reaches_apply_sub hrepack_pm (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 1008#64) 0#64 (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u8 ((spF + 1008#64) + 8#64) 1#8 (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len ((spF + 1008#64) + 9#64) 7 hpad7M (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x3f0#64) 8 1 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x3f0#64) 9 7 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x3f0#64) 16 40 (by decide) (by sep_frame; exact Entails.rfl) ?_
      have h90_eq : ptsTo (spF + 144#64) .full (leBytes64 (a.futPtr + 0x398#64)) = ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) := rfl
      sep_rw [Entails.of_eq h90_eq]
      exact Reaches.mono_pre (by dsimp only [spF]; sep_perm)
        (mdp_front_promote_matched_08dc (rb := rD) (wB0 := wB0) (wD0 := wD0) m a hpl hctx hrt_ctx hm hrt hlog hp ha hsp0 hf_le
          (by pm_omega) (by pm_omega) (by pm_omega) rfl rfl rfl rfl rfl rfl hsimdD
          (fun herr paE saE w0 t40 rErr hpE hsE ht40 =>
            hcont_err (Or.inr (Or.inr ⟨sd, hpm_res, herr⟩)) [] (some sd) paE saE w0 t40 rErr (by pm_omega) (by pm_omega) ht40)
          (fun remIk pko20 rOut hsome heq hpko =>
            hok_promoted sd remIk paP saP pko20 rOut hpm_res hsome heq hpko (by pm_omega) (by pm_omega)))

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a
