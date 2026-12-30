/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import Lean
public import ProofLib.Arm64
public import ProofLib.Arm64.V5
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendChainPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendRelocStates -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendVDecBase -- proof-setup: allow-public-import
import ProofLib.Arm64.V4.Arm64ShallowBridges
import GeneratedLean.VDec.CliV5SpqrSendCoinsDecomp
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs
import LibsignalBinary.Proofs.Cli.SpqrSend1a
import LibsignalBinary.Proofs.Cli.SpqrSendReloc
import LibsignalBinary.Proofs.Cli.SpqrSendVDecChainTail
import LibsignalBinary.Proofs.Common.FastSep

/-!
# V5 Chain Dispatch & Top-Level Entry Points (`B51..B57`, `B61..B64`, `B66`, `B72..B73`, `B104`) (`Cli.SpqrSendVDecChain`)

Proves the shared post-`States::send` chain blocks (`b51_chain_ok` and `b51_chain_panic`) of
`cliSpqrSendCoins_l2` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxRecDepth 4096

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendVDecChain
open scoped LibsignalBinary.Proofs.Common.FastSep

attribute [local irreducible] LibsignalBinary.Proofs.Cli.SpqrSendOwn.StatesOwn

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Entails emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_emp emp_sepConj
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_intro bupd_mono bupd_trans bupd_frame_r bupd_sepConj
)
open AtomSep.ObjLink (LinkPlacement)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrErrorOwn)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Version Error Chain ChainPB EpochSecret VersionNegotiationPB
  PqRatchetState Send States Message Chunk V1Send spqrPolyApi spqrAuthApi
  spqrHkdfWith spqrDeps pqRatchetStateToPb chainFromVersionNegotiation sendAfterStates
)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeState)
open CryptoVerification.SpqrV1Sync.SendTotal (BOkTight)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (spqrSendCoinsJtAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (
  SpqrByteVecOwn ChainOwn ChainPBOwn OptChainPBOwn
  VersionNegotiationPBOwn OptVersionNegotiationPBOwn
  EpochSecretOwn ChainResultOwn SendKeyResultOwn ChunkOwn MessageOwn SpqrErrorBytesMatch
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (StatesOwn SendResultOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (
  optAllocPhysCost optAllocSlotsCost
  chainFromPbSpec chainFromVnCallSpec chainAddEpochCallSpec
  chainSendKeyCallSpec
)
open LibsignalBinary.Proofs.Cli.SpqrSend1a (chainSendKeyPanicSpec)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (CliSpqrSendBudgets)
open LibsignalBinary.Proofs.Cli.SpqrSendChainPure (
  sendAfterChain0Cost sendChainPhysNeed sendChainSlotsNeed
  Chain0Reached chainFromVn_links_len
  addEpoch_ok_of_chain0 sendKey_step_of_chain1
  sendAfterStates_missing_chain_vn sendAfterStates_vn_le_zero
  sendAfterStates_chainFromVn_err sendAfterStates_chainFromPb_err
)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (
  MsgSlotAt0c00 OptEsSlotAt0c00
)
open LibsignalBinary.Proofs.Cli.SpqrSendReloc (relocatable_optChainPBOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendRelocStates (
  statesTagWord StatesBodyOwn relocatable_statesBodyOwn statesOwn_iff_tag_and_body
)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecBase (
  cliSpqrSendEnvCtx listAt regsOfGpr
  call_sret call_gpr1 call_void frame_pure_pre
  ptsTo_split2 ptsTo_join2 ptsToUninit_split2 ptsToUninit_join2
  ptsTo_full_to_uninit_len ptsToU64_to_uninit ptsToU8_to_uninit
  q16_roundtrip w64_roundtrip v4_w128_rt v4_w64_rt
  spqrByteVecOwn_unfold pack_spqrByteVecOwn ptsTo_join_5x16
)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecChainTail (
  ptsToU64_eq_ptsTo errPayloadProp spqrErrorOwn_eq
  chainPB_reloc_with_word0 chainOwn_reloc_with_word0
  b100_finish_chain b67_err_drop_to_b100 b69_chain_not_avail_to_b100
  b58_send_key_err_to_b100 b74_serialize_encode_drop_ok b65_into_pb_to_b74
)
open GeneratedLean.VDec.CliV5SpqrSendCoinsDecomp (cliSpqrSendCoins_l2)
open ProofLib.V4 (AllocaId Val wpBlockTerm wpOps)
open ProofLib.Arm64.V4 (arm64V4Arch Arm64EnvCtx Arm64CallCfg)

/-! ## 1. Local Pure & Spatial Helpers -/

private theorem bv64_canon_bnd {a r : BitVec 64} {n off m : Nat}
    (ha : a = r + BitVec.ofNat 64 off) (hr : r.toNat + n ≤ 2 ^ 64)
    (hk : off + m ≤ n) : a.toNat + m ≤ 2 ^ 64 := by
  subst ha; have := r.isLt; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem bv64_canon_al {a r : BitVec 64} {n off d d' : Nat}
    (ha : a = r + BitVec.ofNat 64 off) (hal : r.toNat % d' = 0)
    (hr : r.toNat + n ≤ 2 ^ 64)
    (hd : 0 < d ∧ d' % d = 0 ∧ off % d = 0 ∧ off ≤ n) : a.toNat % d = 0 := by
  subst ha; have := r.isLt; rcases hd with ⟨hd0, hdd, hoff, hle⟩
  have h1 : r.toNat % d = 0 := by
    have hq : r.toNat = d' * (r.toNat / d') := by have := Nat.div_add_mod r.toNat d'; omega
    have hq2 : d' = d * (d' / d) := by have := Nat.div_add_mod d' d; omega
    rw [hq, hq2, Nat.mul_assoc]; exact Nat.mul_mod_right d _
  by_cases hoff_lt : off < 2 ^ 64
  · by_cases hsum : r.toNat + off < 2 ^ 64
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff_lt, Nat.mod_eq_of_lt hsum,
          Nat.add_mod, h1, hoff]; simp
    · have heq : r.toNat + off = 2 ^ 64 := by omega
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff_lt, heq, Nat.mod_self, Nat.zero_mod]
  · have hEq : off = 2 ^ 64 := by omega
    have hr0 : r.toNat = 0 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hEq, hr0]; simp

private theorem bv64_canon_nz {a r : BitVec 64} {n off : Nat}
    (ha : a = r + BitVec.ofNat 64 off) (hr : r.toNat + n ≤ 2 ^ 64)
    (hk : 0 < off ∧ off < n) : a ≠ 0#64 := by
  subst ha; intro h
  have ht : (r + BitVec.ofNat 64 off).toNat = 0 := by rw [h]; rfl
  have := r.isLt; rw [BitVec.toNat_add, BitVec.toNat_ofNat] at ht; omega

private theorem bv64_canon_nz_of_ne {a r : BitVec 64}
    (ha : a = r + BitVec.ofNat 64 0) (hr : r ≠ 0#64) : a ≠ 0#64 := by
  rw [ha, BitVec.add_zero]; exact hr

private theorem sep_pull_here_r {x a : SepProp} : x ∗ a = a ∗ x :=
  AtomSep.sepConj_comm x a

private theorem sep_pull_right {x Q a R : SepProp} (h : Q = a ∗ R) : x ∗ Q = a ∗ (x ∗ R) := by
  rw [h, ← sepConj_assoc, AtomSep.sepConj_comm x a, sepConj_assoc]

private theorem sep_pull_left {Q y a R : SepProp} (h : Q = a ∗ R) : Q ∗ y = a ∗ (R ∗ y) := by
  rw [h, sepConj_assoc]

private theorem sep_congr_r {a P Q : SepProp} (h : P = Q) : a ∗ P = a ∗ Q :=
  congrArg (AtomSep.sepConj a) h

private inductive FastSepTree where
  | leaf (p : SepProp)
  | node (l r : FastSepTree)

private def FastSepTree.eval : FastSepTree → SepProp
  | .leaf p => p
  | .node l r => l.eval ∗ r.eval

private def FastSepTree.flatAcc : FastSepTree → List SepProp → List SepProp
  | .leaf p, acc => p :: acc
  | .node l r, acc => l.flatAcc (r.flatAcc acc)

private def fastSepListEval : List SepProp → SepProp
  | [] => emp
  | [p] => p
  | p :: ps => p ∗ fastSepListEval ps

private theorem fastSepListEval_cons (p : SepProp) (ps : List SepProp) :
    fastSepListEval (p :: ps) = p ∗ fastSepListEval ps := by
  cases ps with
  | nil => exact (sepConj_emp p).symm
  | cons _ _ => rfl

private theorem fastSepTree_eval_flatAcc (t : FastSepTree) (acc : List SepProp) :
    fastSepListEval (t.flatAcc acc) = t.eval ∗ fastSepListEval acc := by
  induction t generalizing acc with
  | leaf p => exact fastSepListEval_cons p acc
  | node l r ihl ihr =>
    dsimp only [FastSepTree.flatAcc, FastSepTree.eval]
    rw [ihl, ihr, sepConj_assoc]

private theorem fastSepTree_reassoc {t1 t2 : FastSepTree}
    (h : t1.flatAcc [] = t2.flatAcc []) : t1.eval = t2.eval := by
  have h1 := fastSepTree_eval_flatAcc t1 []
  have h2 := fastSepTree_eval_flatAcc t2 []
  rw [h] at h1
  have h3 : t1.eval ∗ emp = t2.eval ∗ emp := h1.symm.trans h2
  rwa [sepConj_emp, sepConj_emp] at h3

section FastLocalTactics
open Lean Meta Elab Tactic

private meta def bv64Ty : Expr := mkApp (mkConst ``BitVec) (mkNatLit 64)
private meta def sepPropTy : Expr := mkConst ``AtomSep.SepProp
private meta def mkSepConj (a b : Expr) : Expr := mkApp2 (mkConst ``AtomSep.sepConj) a b
private meta def mkBv64OfNat (n : Nat) : Expr := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit n)
private meta def mkEqRefl (ty e : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [Level.one]) ty e
private meta def mkEqTrans (ty a b c hab hbc : Expr) : Expr :=
  mkApp6 (mkConst ``Eq.trans [Level.one]) ty a b c hab hbc

private meta partial def getNatLit? (e : Expr) : MetaM (Option Nat) := do
  let e := e.cleanupAnnotations
  match e with
  | .lit (.natVal n) => return some n
  | _ =>
    if e.isConstOf ``Nat.zero then return some 0
    else if e.isAppOfArity ``Nat.succ 1 then return (← getNatLit? e.appArg!).map (· + 1)
    else if e.isAppOfArity ``OfNat.ofNat 3 then getNatLit? (e.getArg! 1)
    else if e.isAppOfArity ``HAdd.hAdd 6 then
      match ← getNatLit? (e.getArg! 4), ← getNatLit? (e.getArg! 5) with
      | some a, some b => return some (a + b)
      | _, _ => return none
    else if e.isAppOfArity ``Nat.add 2 then
      match ← getNatLit? (e.getArg! 0), ← getNatLit? (e.getArg! 1) with
      | some a, some b => return some (a + b)
      | _, _ => return none
    else if e.isAppOfArity ``HSub.hSub 6 then
      match ← getNatLit? (e.getArg! 4), ← getNatLit? (e.getArg! 5) with
      | some a, some b => return some (a - b)
      | _, _ => return none
    else if e.isAppOfArity ``Nat.sub 2 then
      match ← getNatLit? (e.getArg! 0), ← getNatLit? (e.getArg! 1) with
      | some a, some b => return some (a - b)
      | _, _ => return none
    else if e.isAppOfArity ``HMul.hMul 6 then
      match ← getNatLit? (e.getArg! 4), ← getNatLit? (e.getArg! 5) with
      | some a, some b => return some (a * b)
      | _, _ => return none
    else if e.isAppOfArity ``HPow.hPow 6 then
      match ← getNatLit? (e.getArg! 4), ← getNatLit? (e.getArg! 5) with
      | some a, some b => if b ≤ 64 then return some (a ^ b) else return none
      | _, _ => return none
    else return none

private meta def getBv64Lit? (e : Expr) : MetaM (Option UInt64) := do
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``BitVec.ofNat 2 || e.isAppOfArity ``OfNat.ofNat 3 then
    return (← getNatLit? (e.getArg! 1)).map UInt64.ofNat
  else if e.isAppOfArity ``BitVec.ofInt 2 then
    let i := (e.getArg! 1).cleanupAnnotations
    if i.isAppOfArity ``Int.ofNat 1 then return (← getNatLit? i.appArg!).map UInt64.ofNat
    else if i.isAppOfArity ``OfNat.ofNat 3 then return (← getNatLit? (i.getArg! 1)).map UInt64.ofNat
    else return none
  else return none

private meta partial def canonBv64 (e : Expr) (fuel : Nat := 16) :
    MetaM (Expr × UInt64 × Expr) := do
  let e := e.cleanupAnnotations
  if fuel == 0 then return (e, 0, mkApp (mkConst ``AtomSep.bv64_canon_zero) e)
  if e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HSub.hSub 6 then
    let isAdd := e.isAppOfArity ``HAdd.hAdd 6
    let lhs := e.getArg! 4; let rhs := e.getArg! 5
    if let some k ← getBv64Lit? rhs then
      let (root, k0, h1) ← canonBv64 lhs (fuel - 1)
      let kOut := if isAdd then k0 + k else k0 - k
      let hres := mkApp (mkConst ``AtomSep.bv64_rfl) (mkBv64OfNat kOut.toNat)
      let cname := if isAdd then ``AtomSep.bv64_canon_add else ``AtomSep.bv64_canon_sub
      return (root, kOut,
        mkApp7 (mkConst cname) lhs root (mkNatLit k0.toNat) rhs (mkNatLit kOut.toNat) h1 hres)
    else return (e, 0, mkApp (mkConst ``AtomSep.bv64_canon_zero) e)
  if let some fid := e.fvarId? then
    if let some decl := (← getLCtx).find? fid then
      if let some val := decl.value? then
        let (root, k0, hVal) ← canonBv64 val (fuel - 1)
        if k0 != 0 then return (root, k0, hVal)
  return (e, 0, mkApp (mkConst ``AtomSep.bv64_canon_zero) e)

private meta def matchToNatBound? (ty : Expr) : MetaM (Option (Expr × Nat)) := do
  let ty := ty.cleanupAnnotations
  if !ty.isAppOfArity ``LE.le 4 then return none
  let lhs := (ty.getArg! 2).cleanupAnnotations
  let rhs := (ty.getArg! 3).cleanupAnnotations
  let some rVal ← getNatLit? rhs | return none
  if rVal != (2 ^ 64 : Nat) then return none
  if !lhs.isAppOfArity ``HAdd.hAdd 6 then return none
  let a := (lhs.getArg! 4).cleanupAnnotations
  let mE := lhs.getArg! 5
  if !a.isAppOfArity ``BitVec.toNat 2 then return none
  let some m ← getNatLit? mE | return none
  return some (a.getArg! 1, m)

private meta def matchToNatMod0? (ty : Expr) : MetaM (Option (Expr × Nat)) := do
  let ty := ty.cleanupAnnotations
  if !ty.isAppOfArity ``Eq 3 then return none
  let lhs := (ty.getArg! 1).cleanupAnnotations
  let rhs := (ty.getArg! 2).cleanupAnnotations
  let some 0 ← getNatLit? rhs | return none
  if !lhs.isAppOfArity ``HMod.hMod 6 then return none
  let a := (lhs.getArg! 4).cleanupAnnotations
  let dE := lhs.getArg! 5
  if !a.isAppOfArity ``BitVec.toNat 2 then return none
  let some d ← getNatLit? dE | return none
  return some (a.getArg! 1, d)

private meta def matchBv64Ne0? (ty : Expr) : MetaM (Option Expr) := do
  let ty := ty.cleanupAnnotations
  if ty.isAppOfArity ``Ne 3 then
    let a := ty.getArg! 1; let b := ty.getArg! 2
    if let some 0 ← getBv64Lit? b then return some a
  else if ty.isAppOfArity ``Not 1 then
    let inner := (ty.getArg! 0).cleanupAnnotations
    if inner.isAppOfArity ``Eq 3 then
      let a := inner.getArg! 1; let b := inner.getArg! 2
      if let some 0 ← getBv64Lit? b then return some a
  return none

private meta def fastBvCore : TacticM Bool := withMainContext do
  let mvarId ← getMainGoal
  let ty := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
  if !ty.hasFVar then
    if let some prf ← try some <$> mkDecideProof ty catch _ => pure none then
      mvarId.assign prf; setGoals []; return true
  if ty.isAppOfArity ``Eq 3 then
    let eqTy := (ty.getArg! 0).cleanupAnnotations
    let lhs := ty.getArg! 1; let rhs := ty.getArg! 2
    if ← withReducible (isDefEq eqTy bv64Ty) then
      if lhs == rhs then
        mvarId.assign (mkEqRefl bv64Ty lhs); setGoals []; return true
      let (rL, oL, hL) ← canonBv64 lhs
      let (rR, oR, hR) ← canonBv64 rhs
      if oL == oR then
        if ← withReducible (isDefEq rL rR) then
          mvarId.assign (mkApp8 (mkConst ``AtomSep.bv64_canon_eq)
            lhs rhs rL rR (mkNatLit oL.toNat) hL hR (mkEqRefl bv64Ty rL))
          setGoals []; return true
      if ← withReducible (isDefEq lhs rhs) then
        mvarId.assign (mkEqRefl bv64Ty lhs); setGoals []; return true
  if let some (addr, m) ← matchToNatBound? ty then
    let (root, offBv, hCanon) ← canonBv64 addr
    let off := offBv.toNat
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      if let some (rHyp, n) ← matchToNatBound? (← instantiateMVars ldecl.type) then
        if off + m ≤ n then
          if ← withReducible (isDefEq rHyp root) then
            let hk ← mkDecideProof (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[mkNatLit off, mkNatLit m], mkNatLit n])
            mvarId.assign (mkAppN (mkConst ``bv64_canon_bnd)
              #[addr, rHyp, mkNatLit n, mkNatLit off, mkNatLit m, hCanon, ldecl.toExpr, hk])
            setGoals []; return true
  if let some (addr, d) ← matchToNatMod0? ty then
    if d > 0 then
      let (root, offBv, hCanon) ← canonBv64 addr
      let off := offBv.toNat
      if off % d == 0 then
        let mut hal? : Option (Expr × Nat × Expr) := none
        let mut hbnd? : Option (Expr × Nat × Expr) := none
        for ldecl in ← getLCtx do
          if ldecl.isImplementationDetail then continue
          let lty ← instantiateMVars ldecl.type
          if hal?.isNone then
            if let some (rHyp, d') ← matchToNatMod0? lty then
              if d' % d == 0 then
                if ← withReducible (isDefEq rHyp root) then
                  hal? := some (rHyp, d', ldecl.toExpr)
          if hbnd?.isNone then
            if let some (rHyp, n) ← matchToNatBound? lty then
              if off ≤ n then
                if ← withReducible (isDefEq rHyp root) then
                  hbnd? := some (rHyp, n, ldecl.toExpr)
        if let (some (rHyp, d', halE), some (_, n, hbndE)) := (hal?, hbnd?) then
          let p1 ← mkAppM ``LT.lt #[mkNatLit 0, mkNatLit d]
          let p2 ← mkEq (← mkAppM ``HMod.hMod #[mkNatLit d', mkNatLit d]) (mkNatLit 0)
          let p3 ← mkEq (← mkAppM ``HMod.hMod #[mkNatLit off, mkNatLit d]) (mkNatLit 0)
          let p4 ← mkAppM ``LE.le #[mkNatLit off, mkNatLit n]
          let hdProp ← mkAppM ``And #[p1, ← mkAppM ``And #[p2, ← mkAppM ``And #[p3, p4]]]
          let hdPrf ← mkDecideProof hdProp
          mvarId.assign (mkAppN (mkConst ``bv64_canon_al)
            #[addr, rHyp, mkNatLit n, mkNatLit off, mkNatLit d, mkNatLit d', hCanon, halE, hbndE, hdPrf])
          setGoals []; return true
  if let some addr ← matchBv64Ne0? ty then
    let (root, offBv, hCanon) ← canonBv64 addr
    let off := offBv.toNat
    if off > 0 then
      for ldecl in ← getLCtx do
        if ldecl.isImplementationDetail then continue
        if let some (rHyp, n) ← matchToNatBound? (← instantiateMVars ldecl.type) then
          if off < n then
            if ← withReducible (isDefEq rHyp root) then
              let p1 ← mkAppM ``LT.lt #[mkNatLit 0, mkNatLit off]
              let p2 ← mkAppM ``LT.lt #[mkNatLit off, mkNatLit n]
              let hkPrf ← mkDecideProof (← mkAppM ``And #[p1, p2])
              mvarId.assign (mkAppN (mkConst ``bv64_canon_nz)
                #[addr, rHyp, mkNatLit n, mkNatLit off, hCanon, ldecl.toExpr, hkPrf])
              setGoals []; return true
    else
      for ldecl in ← getLCtx do
        if ldecl.isImplementationDetail then continue
        if let some rHyp ← matchBv64Ne0? (← instantiateMVars ldecl.type) then
          if ← withReducible (isDefEq rHyp root) then
            mvarId.assign (mkAppN (mkConst ``bv64_canon_nz_of_ne) #[addr, rHyp, hCanon, ldecl.toExpr])
            setGoals []; return true
  return false

private meta def fastBvTac : TacticM Unit := do
  if ← fastBvCore then return
  evalTactic (← `(tactic| bv_omega))

private meta partial def collectSepAtoms (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``AtomSep.sepConj 2 then
    collectSepAtoms (e.getArg! 1) (collectSepAtoms (e.getArg! 0) acc)
  else acc.push e

private meta partial def sepDepth (e : Expr) : Nat :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``AtomSep.sepConj 2 then
    1 + Nat.max (sepDepth (e.getArg! 0)) (sepDepth (e.getArg! 1))
  else 0

private meta partial def rawFastSepTree (e : Expr) : Expr :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``AtomSep.sepConj 2 then
    mkApp2 (mkConst ``FastSepTree.node) (rawFastSepTree (e.getArg! 0)) (rawFastSepTree (e.getArg! 1))
  else mkApp (mkConst ``FastSepTree.leaf) e

private meta partial def balFastSepTree (atoms : Array Expr) (lo hi : Nat) : Expr × Expr :=
  if lo + 1 ≥ hi then
    let a := atoms[lo]!
    (mkApp (mkConst ``FastSepTree.leaf) a, a)
  else
    let mid := (lo + hi) / 2
    let (tl, el) := balFastSepTree atoms lo mid
    let (tr, er) := balFastSepTree atoms mid hi
    (mkApp2 (mkConst ``FastSepTree.node) tl tr, mkSepConj el er)

private meta def mkSepListExpr (atoms : Array Expr) : Expr :=
  atoms.foldr (fun a acc => mkApp3 (mkConst ``List.cons [Level.zero]) sepPropTy a acc)
    (mkApp (mkConst ``List.nil [Level.zero]) sepPropTy)

private meta def balanceSepTree (P : Expr) : Expr × Expr :=
  let atoms := collectSepAtoms P
  if atoms.size ≤ 1 then (P, mkEqRefl sepPropTy P)
  else
    let t1 := rawFastSepTree P
    let (t2, Pbal) := balFastSepTree atoms 0 atoms.size
    let listSepTy := mkApp (mkConst ``List [Level.zero]) sepPropTy
    let hEq := mkApp3 (mkConst ``fastSepTree_reassoc) t1 t2 (mkEqRefl listSepTy (mkSepListExpr atoms))
    (Pbal, hEq)

private meta partial def pullSingleAtomEqAux (useDefEq : Bool) (P target : Expr) :
    MetaM (Option (Option Expr × Expr)) := do
  let P := P.cleanupAnnotations
  if P == target then
    return some (none, mkEqRefl sepPropTy P)
  if P.isAppOfArity ``AtomSep.sepConj 2 then
    let l := P.getArg! 0; let r := P.getArg! 1
    match ← pullSingleAtomEqAux useDefEq l target with
    | some (none, _) => return some (some r, mkEqRefl sepPropTy P)
    | some (some lRem, hL) =>
      return some (some (mkSepConj lRem r),
        mkApp5 (mkConst ``sep_pull_left) l r target lRem hL)
    | none =>
      match ← pullSingleAtomEqAux useDefEq r target with
      | some (none, _) => return some (some l, mkApp2 (mkConst ``sep_pull_here_r) l r)
      | some (some rRem, hR) =>
        return some (some (mkSepConj l rRem),
          mkApp5 (mkConst ``sep_pull_right) l r target rRem hR)
      | none => return none
  else if useDefEq then
    if ← withReducible (isDefEq P target) then
      return some (none, mkEqRefl sepPropTy P)
    else return none
  else return none

private meta def pullSingleAtomEq (P target : Expr) : MetaM (Option (Option Expr × Expr)) := do
  if let some res ← pullSingleAtomEqAux false P target then return some res
  pullSingleAtomEqAux true P target

private meta def eqTransOpt (a b c : Expr) (hab? : Option Expr) (hbc : Expr) : Expr :=
  match hab? with
  | none => hbc
  | some hab =>
    if hbc.isAppOfArity ``Eq.refl 2 then hab
    else mkEqTrans sepPropTy a b c hab hbc

private meta partial def collectQTargets (e : Expr) (acc : Array Expr := #[]) :
    MetaM (Option (Array Expr × Option Expr)) := do
  let e := (← instantiateMVars e).cleanupAnnotations
  if e.isMVar then return some (acc, some e)
  if e.isAppOfArity ``AtomSep.sepConj 2 then
    let l := e.getArg! 0; let r := e.getArg! 1
    let some (acc1, mvL) ← collectQTargets l acc | return none
    if mvL.isSome then return none
    collectQTargets r acc1
  else return some (acc.push e, none)

private meta partial def rawFastSepTreeWithStop (e : Expr) (stopLeaf? : Option Expr) : Expr :=
  let e := e.cleanupAnnotations
  match stopLeaf? with
  | some s =>
    if e == s then mkApp (mkConst ``FastSepTree.leaf) e
    else if e.isAppOfArity ``AtomSep.sepConj 2 then
      mkApp2 (mkConst ``FastSepTree.node)
        (rawFastSepTreeWithStop (e.getArg! 0) stopLeaf?)
        (rawFastSepTreeWithStop (e.getArg! 1) stopLeaf?)
    else mkApp (mkConst ``FastSepTree.leaf) e
  | none => rawFastSepTree e

private meta partial def pullSeqEq (cur : Expr) (targets : List Expr) (tailMv? : Option Expr) :
    MetaM (Option (Expr × Expr × Option Expr)) := do
  match targets with
  | [] =>
    match tailMv? with
    | some mv =>
      if ← isDefEq mv cur then return some (cur, mkEqRefl sepPropTy cur, some cur)
      else return none
    | none => return none
  | [t] =>
    match tailMv? with
    | none =>
      let some (none, hEq) ← pullSingleAtomEq cur t | return none
      return some (t, hEq, none)
    | some mv =>
      let some (some rem, hEq) ← pullSingleAtomEq cur t | return none
      if ← isDefEq mv rem then return some (mkSepConj t rem, hEq, some rem)
      else return none
  | t :: rest =>
    let some (some rem, h1) ← pullSingleAtomEq cur t | return none
    let some (rhsRest, h2, remLeaf?) ← pullSeqEq rem rest tailMv? | return none
    let rhs := mkSepConj t rhsRest
    let hFull := if h2.isAppOfArity ``Eq.refl 2 then h1
      else mkEqTrans sepPropTy cur (mkSepConj t rem) rhs h1
        (mkApp4 (mkConst ``sep_congr_r) t rem rhsRest h2)
    return some (rhs, hFull, remLeaf?)

private meta def proveFastSepPermEq? (P Q : Expr) : MetaM (Option Expr) := do
  let P := (← instantiateMVars P).cleanupAnnotations
  let Q := (← instantiateMVars Q).cleanupAnnotations
  if P == Q then return some (mkEqRefl sepPropTy P)
  let some (qTargets, tailMv?) ← collectQTargets Q | return none
  if tailMv?.isNone then
    let pAtoms := collectSepAtoms P
    if pAtoms == qTargets && pAtoms.size > 0 then
      let listSepTy := mkApp (mkConst ``List [Level.zero]) sepPropTy
      return some (mkApp3 (mkConst ``fastSepTree_reassoc) (rawFastSepTree P) (rawFastSepTree Q)
        (mkEqRefl listSepTy (mkSepListExpr pAtoms)))
  let (P0, hBal?) := if sepDepth P > 12 && qTargets.size ≥ 2 then
    let (Pb, hb) := balanceSepTree P; (Pb, some hb)
  else (P, none)
  let some (rhsRA, hSeq, remLeaf?) ← pullSeqEq P0 qTargets.toList tailMv? | return none
  let h1 := eqTransOpt P P0 rhsRA hBal? hSeq
  let Q' := (← instantiateMVars Q).cleanupAnnotations
  if rhsRA == Q' then return some h1
  let flatArr := match remLeaf? with | some r => qTargets.push r | none => qTargets
  let listSepTy := mkApp (mkConst ``List [Level.zero]) sepPropTy
  let t1 := rawFastSepTreeWithStop rhsRA remLeaf?
  let t2 := rawFastSepTreeWithStop Q' remLeaf?
  let hRe := mkApp3 (mkConst ``fastSepTree_reassoc) t1 t2 (mkEqRefl listSepTy (mkSepListExpr flatArr))
  return some (mkEqTrans sepPropTy P rhsRA Q' h1 hRe)

private meta def fastSepPermTac : TacticM Unit := withMainContext do
  let mvarId ← getMainGoal
  let ty := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
  if ty.isAppOfArity ``AtomSep.Entails 2 then
    let P := ty.getArg! 0; let Q := ty.getArg! 1
    if let some hEq ← proveFastSepPermEq? P Q then
      let Q' ← instantiateMVars Q
      mvarId.assign (mkApp3 (mkConst ``AtomSep.Entails.of_eq) P Q' hEq)
      setGoals []
      return
  else if ty.isAppOfArity ``Eq 3 then
    let P := ty.getArg! 1; let Q := ty.getArg! 2
    if let some hEq ← proveFastSepPermEq? P Q then
      mvarId.assign hEq
      setGoals []
      return
  evalTactic (← `(tactic| sep_perm))

end FastLocalTactics

local elab "fast_bv" : tactic => fastBvTac
local elab "v5_fast_perm" : tactic => fastSepPermTac

private theorem apply_lhs {P Q R T S : SepProp}
    (hperm : P ⊢ Q ∗ R) (h : Q ⊢ T) (hk : (T ∗ R) ⊢ S) : P ⊢ S :=
  Entails.trans hperm (Entails.trans (sepConj_mono_left R h) hk)

private theorem bupd_pair {A B A' B' : SepProp} (hA : A ⊢ |==> A') (hB : B ⊢ |==> B') :
    (A ∗ B) ⊢ |==> (A' ∗ B') :=
  Entails.trans (sepConj_mono hA hB) (bupd_sepConj _ _)

private theorem bupd_elim_l {A B C : SepProp} (h : (A ∗ B) ⊢ |==> C) :
    ((|==> A) ∗ B) ⊢ |==> C :=
  Entails.trans (bupd_frame_r _ _) (Entails.trans (bupd_mono h) (Entails.of_eq (bupd_trans C)))

private theorem elim_bupd_wpOps_store {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : ProofLib.V4.MemW} {av vv : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp} {P Q : SepProp}
    (hUpd : P ⊢ |==> Q)
    (hk : Q ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w av vv :: rest) env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w av vv :: rest) env k :=
  ProofLib.Arm64.V4.Bridges.wpOps_bupd_left_erased hUpd hk
    (ProofLib.Arm64.V4.Bridges.instElimBupd_wpOps_store_erased _ _ _ _ _ _ _ _ _ _).elim_bupd

private theorem elim_bupd_wpOps_store_frame {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : ProofLib.V4.MemW} {av vv : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp} {P A B F : SepProp}
    (hUpd : A ⊢ |==> B) (hPerm : P ⊢ A ∗ F)
    (hk : (B ∗ F) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w av vv :: rest) env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w av vv :: rest) env k :=
  elim_bupd_wpOps_store (Entails.trans hPerm (Entails.trans (sepConj_mono_left F hUpd) (bupd_frame_r B F))) hk

private theorem elim_bupd_wpOps_load {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : ProofLib.V4.MemW} {av : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp} {P Q : SepProp}
    (hUpd : P ⊢ |==> Q)
    (hk : Q ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w av :: rest) env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w av :: rest) env k :=
  ProofLib.Arm64.V4.Bridges.wpOps_bupd_left_erased hUpd hk
    (ProofLib.Arm64.V5.instElimBupdArm64WpOpsLoad _ _ _ _ _ _ _ _ _).elim_bupd

private theorem elim_bupd_wpOps_load_frame {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : ProofLib.V4.MemW} {av : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp} {P A B F : SepProp}
    (hUpd : A ⊢ |==> B) (hPerm : P ⊢ A ∗ F)
    (hk : (B ∗ F) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w av :: rest) env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w av :: rest) env k :=
  elim_bupd_wpOps_load (Entails.trans hPerm (Entails.trans (sepConj_mono_left F hUpd) (bupd_frame_r B F))) hk

set_option hygiene false in
local macro "elim_ex" x:ident : tactic =>
  `(tactic| ((repeat rw [sepConj_assoc]); (try rw [sepExists_sepConj_left]); refine sepExists_elim fun $x => ?_))

set_option hygiene false in
local macro "elim_pure" h:term : tactic =>
  `(tactic| ((repeat rw [sepConj_assoc]); refine pure_sepConj_elim_left fun $h => ?_))

private theorem elim_uninit_wpOps_load {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : ProofLib.V4.MemW} {av : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp} {p : BitVec 64} {n : Nat} {R : SepProp}
    (hk : ∀ bs : List (BitVec 8), bs.length = n →
      (ptsTo p .full bs ∗ R) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w av :: rest) env k) :
    (ptsToUninit p n ∗ R) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w av :: rest) env k :=
  (ProofLib.Arm64.V5.instElimUninitArm64WpOpsLoad _ _ _ _ _ _ _ _ _).elim_uninit p n R hk

private theorem wp_if_split {P T F : SepProp} {b : Bool}
    (ht : b = true → P ⊢ T) (hf : b = false → P ⊢ F) :
    P ⊢ (if b = true then T else F) := by
  cases b with
  | true => simp only [↓reduceIte]; exact ht rfl
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hf rfl

private theorem v4_w16_pair_bytes : ∀ b0 : BitVec 8,
    Val.encodeLE .w16 (.int .w16 (ProofLib.V4.bvInsertBits 8 8 (b0.zeroExtend 16) 1#16)) =
      [b0, 1#8] := by
  decide

private def OptEsAt1bc0 (block : BitVec 64 → Nat → SepProp)
    (ab0 esCap x27 : BitVec 64) (optEs : Option EpochSecret) : SepProp :=
  match optEs with
  | none => ⌜esCap = vecNoneNicheWord⌝ ∗ (|==> ptsToUninit (ab0 + 0x1bc0#64) 16)
  | some es =>
    ∃ₛ cap : Nat,
      ⌜esCap = BitVec.ofNat 64 cap ∧ es.secret.length ≤ cap ∧ cap < 2 ^ 63 ∧
        x27 ≠ 0#64 ∧ x27.toNat + cap ≤ 2 ^ 64⌝ ∗
      ptsToU64 (ab0 + 0x1bc0#64) .full (BitVec.ofNat 64 es.secret.length) ∗
      ptsToU64 (ab0 + 0x1bc8#64) .full es.epoch ∗
      (if cap = 0 then emp
       else ptsTo x27 .full es.secret ∗
         ptsToUninit (x27 + BitVec.ofNat 64 es.secret.length) (cap - es.secret.length) ∗
         block x27 cap)

private theorem cap_add1_ne_zero {cap : Nat} (hlt : cap < 2 ^ 63) :
    BitVec.ofNat 64 cap + 1#64 ≠ 0#64 := by
  intro heq
  have : (BitVec.ofNat 64 cap + 1#64).toNat = 0 := by rw [heq]; rfl
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, h1] at this; omega

private theorem drop_es_1bc0 (block : BitVec 64 → Nat → SepProp)
    (ab0 esCap x27 : BitVec 64) (optEs : Option EpochSecret) :
    OptEsAt1bc0 block ab0 esCap x27 optEs ⊢
      ((|==> ptsToUninit (ab0 + 0x1bc0#64) 16) ∗
        match optEs with
        | none => ⌜esCap = vecNoneNicheWord⌝
        | some es =>
          ∃ₛ cap : Nat,
            ⌜esCap = BitVec.ofNat 64 cap ∧ es.secret.length ≤ cap ∧ cap < 2 ^ 63 ∧
              x27 ≠ 0#64 ∧ x27.toNat + cap ≤ 2 ^ 64⌝ ∗
            (if cap = 0 then emp
             else ptsTo x27 .full es.secret ∗
               ptsToUninit (x27 + BitVec.ofNat 64 es.secret.length) (cap - es.secret.length) ∗
               block x27 cap)) := by
  unfold OptEsAt1bc0
  cases optEs with
  | none => dsimp only; v5_fast_perm
  | some es =>
    apply sepExists_elim; intro cap; apply pure_sepConj_elim_left; intro hc
    have hj := ptsToUninit_join2 (ab0 + 0x1bc0#64) (ab0 + 0x1bc8#64) 8 8 (by fast_bv) (by decide)
    refine Entails.trans (by v5_fast_perm : _ ⊢
      (ptsToU64 (ab0 + 0x1bc0#64) .full (BitVec.ofNat 64 es.secret.length) ∗
       ptsToU64 (ab0 + 0x1bc8#64) .full es.epoch) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _
      (Entails.trans (bupd_pair (ptsToU64_to_uninit _ _) (ptsToU64_to_uninit _ _))
        (bupd_mono (Entails.of_eq hj)))) ?_
    refine sepConj_mono_right _ ?_
    refine Entails.trans ?_ (sepExists_intro _ cap)
    exact pure_sepConj_intro_left hc Entails.rfl

private theorem merge_uninit_frame (ab0 : BitVec 64) :
    (ptsToUninit ab0 0x30 ∗ ptsToUninit (ab0 + 0x30#64) 0x30 ∗ ptsToUninit (ab0 + 0x60#64) 0x50 ∗
     ptsToUninit (ab0 + 0xb0#64) (0x190 - 0xb0) ∗ ptsToUninit (ab0 + 0x190#64) 0x3a0 ∗
     ptsToUninit (ab0 + 0x530#64) (0x1bc0 - 0x530) ∗ ptsToUninit (ab0 + 0x1bc0#64) 16 ∗
     ptsToUninit (ab0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗ ptsToUninit (ab0 + 0x1d70#64) 48 ∗
     ptsToUninit (ab0 + 0x1da0#64) (0x1f20 - 0x1da0)) ⊢ ptsToUninit ab0 0x1f20 := by
  have j1 := ptsToUninit_join2 ab0 (ab0 + 0x30#64) 0x30 0x30 rfl (by decide)
  have j2 := ptsToUninit_join2 ab0 (ab0 + 0x60#64) 0x60 0x50 (by fast_bv) (by decide)
  have j3 := ptsToUninit_join2 ab0 (ab0 + 0xb0#64) 0xb0 (0x190 - 0xb0) (by fast_bv) (by decide)
  have j4 := ptsToUninit_join2 ab0 (ab0 + 0x190#64) 0x190 0x3a0 (by fast_bv) (by decide)
  have j5 := ptsToUninit_join2 ab0 (ab0 + 0x530#64) 0x530 (0x1bc0 - 0x530) (by fast_bv) (by decide)
  have j6 := ptsToUninit_join2 ab0 (ab0 + 0x1bc0#64) 0x1bc0 16 (by fast_bv) (by decide)
  have j7 := ptsToUninit_join2 ab0 (ab0 + 0x1bd0#64) 0x1bd0 (0x1d70 - 0x1bd0) (by fast_bv) (by decide)
  have j8 := ptsToUninit_join2 ab0 (ab0 + 0x1d70#64) 0x1d70 48 (by fast_bv) (by decide)
  have j9 := ptsToUninit_join2 ab0 (ab0 + 0x1da0#64) 0x1da0 (0x1f20 - 0x1da0) (by fast_bv) (by decide)
  rw [← sepConj_assoc, j1, ← sepConj_assoc, j2, ← sepConj_assoc, j3, ← sepConj_assoc, j4,
      ← sepConj_assoc, j5, ← sepConj_assoc, j6, ← sepConj_assoc, j7, ← sepConj_assoc, j8, j9]
  exact Entails.rfl

private theorem messageOwn_to_uninit (ptr : BitVec 64) (msg : Message spqrPolyApi) :
    MessageOwn ptr .full msg ⊢ |==> ptsToUninit ptr 48 := by
  unfold MessageOwn; apply pure_sepConj_elim_left; intro _
  rcases msg with ⟨ep, pay⟩
  have hnochunk : ∀ (tagByte : BitVec 8),
      (ptsToU64 ptr .full ep ∗
        (∃ₛ tail : List (BitVec 8), ⌜tail.length = 39⌝ ∗ ptsToU8 (ptr + 8#64) .full tagByte ∗ ptsTo (ptr + 9#64) .full tail)) ⊢
      |==> ptsToUninit ptr 48 := by
    intro tagByte
    rw [sepExists_sepConj_right]; apply sepExists_elim; intro tail
    refine Entails.trans (by v5_fast_perm : _ ⊢ ⌜tail.length = 39⌝ ∗
      (ptsToU64 ptr .full ep ∗ ptsToU8 (ptr + 8#64) .full tagByte ∗ ptsTo (ptr + 9#64) .full tail)) ?_
    apply pure_sepConj_elim_left; intro htail
    refine Entails.trans (bupd_pair (ptsToU64_to_uninit ptr ep)
      (bupd_pair (ptsToU8_to_uninit (ptr + 8#64) tagByte) (ptsTo_full_to_uninit_len (ptr + 9#64) tail 39 htail))) (bupd_mono ?_)
    rw [← sepConj_assoc, ptsToUninit_join2 ptr (ptr + 8#64) 8 1 rfl (by omega),
        ptsToUninit_join2 ptr (ptr + 9#64) 9 39 rfl (by omega)]
    exact Entails.rfl
  have hchunk : ∀ (tagByte : BitVec 8) (c : Chunk),
      (ptsToU64 ptr .full ep ∗
        (∃ₛ p0 : List (BitVec 8), ∃ₛ p1 : List (BitVec 8),
          ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (ptr + 8#64) .full tagByte ∗
          ptsTo (ptr + 9#64) .full p0 ∗ ChunkOwn (ptr + 0xa#64) .full c ∗ ptsTo (ptr + 0x2c#64) .full p1)) ⊢
      |==> ptsToUninit ptr 48 := by
    intro tagByte c; dsimp only [ChunkOwn]
    rw [sepExists_sepConj_right]; apply sepExists_elim; intro p0
    rw [sepExists_sepConj_right]; apply sepExists_elim; intro p1
    refine Entails.trans (by v5_fast_perm : _ ⊢ ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗
      (⌜(ptr + 0xa#64).toNat + 0x22 ≤ 2 ^ 64⌝ ∗
       (ptsToU64 ptr .full ep ∗ ptsToU8 (ptr + 8#64) .full tagByte ∗ ptsTo (ptr + 9#64) .full p0 ∗
        ptsTo (ptr + 0xa#64) .full c.data.toList ∗
        ptsToU16 (ptr + 0xa#64 + 0x20#64) .full c.index ∗
        ptsTo (ptr + 0x2c#64) .full p1))) ?_
    apply pure_sepConj_elim_left; rintro ⟨hp0, hp1⟩
    apply pure_sepConj_elim_left; intro _
    have h32 := c.data.toList_length
    refine Entails.trans (bupd_pair (ptsToU64_to_uninit ptr ep)
      (bupd_pair (ptsToU8_to_uninit (ptr + 8#64) tagByte)
        (bupd_pair (ptsTo_full_to_uninit_len (ptr + 9#64) p0 1 hp0)
          (bupd_pair (ptsTo_full_to_uninit_len (ptr + 0xa#64) c.data.toList 32 h32)
            (bupd_pair (ptsTo_full_to_uninit_len (ptr + 0xa#64 + 0x20#64) (leBytes16 c.index) 2 rfl)
              (ptsTo_full_to_uninit_len (ptr + 0x2c#64) p1 4 hp1)))))) (bupd_mono ?_)
    refine Entails.trans (by v5_fast_perm : _ ⊢
      ((((ptsToUninit ptr 8 ∗ ptsToUninit (ptr + 8#64) 1) ∗ ptsToUninit (ptr + 9#64) 1) ∗
        ptsToUninit (ptr + 0xa#64) 32) ∗ ptsToUninit (ptr + 0xa#64 + 0x20#64) 2) ∗
       ptsToUninit (ptr + 0x2c#64) 4) ?_
    rw [ptsToUninit_join2 ptr (ptr + 8#64) 8 1 rfl (by omega),
        ptsToUninit_join2 ptr (ptr + 9#64) 9 1 rfl (by omega),
        ptsToUninit_join2 ptr (ptr + 0xa#64) 10 32 rfl (by omega),
        ptsToUninit_join2 ptr (ptr + 0xa#64 + 0x20#64) 42 2 (by fast_bv) (by omega),
        ptsToUninit_join2 ptr (ptr + 0x2c#64) 44 4 rfl (by omega)]
    exact Entails.rfl
  cases pay with
  | none => exact hnochunk 0#8
  | ct1Ack _ => exact hnochunk 4#8
  | hdr c => exact hchunk 1#8 c
  | ek c => exact hchunk 2#8 c
  | ekCt1Ack c => exact hchunk 3#8 c
  | ct1 c => exact hchunk 5#8 c
  | ct2 c => exact hchunk 6#8 c

private def Chain1Step (F : ShaCompress) (ch0 ch1 : Chain) (optEs : Option EpochSecret) : Prop :=
  match optEs with
  | none => ch1 = ch0
  | some es => Chain.addEpoch (spqrHkdfWith F) ch0 es = .ok ch1

private theorem chain1_unique {F : ShaCompress} {ch0 ch1 ch1' : Chain}
    {optEs : Option EpochSecret}
    (h1 : Chain1Step F ch0 ch1' optEs) (h2 : Chain1Step F ch0 ch1 optEs) :
    ch1' = ch1 := by
  unfold Chain1Step at h1 h2
  cases optEs with
  | none => exact h1.trans h2.symm
  | some es => dsimp only at h1 h2; rw [h2] at h1; injection h1 with heq; exact heq.symm

private theorem finish_b100_ret {ab0 : BitVec 64} {P Q : SepProp}
    (h : (P ∗ ptsToUninit ab0 0x1f20) ⊢ |==> Q) :
    (ptsToUninit ab0 0x30 ∗ ptsToUninit (ab0 + 0x30#64) 0x30 ∗ ptsToUninit (ab0 + 0x60#64) 0x50 ∗
     ptsToUninit (ab0 + 0xb0#64) (0x190 - 0xb0) ∗ ptsToUninit (ab0 + 0x190#64) 0x3a0 ∗
     ptsToUninit (ab0 + 0x530#64) (0x1bc0 - 0x530) ∗ ptsToUninit (ab0 + 0x1bc0#64) 16 ∗
     ptsToUninit (ab0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗ ptsToUninit (ab0 + 0x1d70#64) 48 ∗
     ptsToUninit (ab0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗ P) ⊢ |==> Q :=
  Entails.trans (by v5_fast_perm) (Entails.trans (sepConj_mono_right _ (merge_uninit_frame ab0)) h)

private theorem sendChainCost_ge_step {F : ShaCompress} {B : CliSpqrSendBudgets}
    {stPb : PqRatchetState} {sOut : V1Send spqrPolyApi (spqrAuthApi F)} {ch0 : Chain}
    {encP encS : Nat} (hc0 : Chain0Reached F stPb ch0) :
    (match stPb.chain with | some _ => 0 | none => B.chainFromVnPhys) +
      (match sOut.key with | none => 0 | some _ => B.chainAddEpochPhys ch0.links.length) +
      B.chainSendKeyPhys ≤ sendChainPhysNeed F B encP stPb sOut ∧
    (match stPb.chain with | some _ => 0 | none => B.chainFromVnSlots) +
      (match sOut.key with | none => 0 | some _ => B.chainAddEpochSlots ch0.links.length) +
      B.chainSendKeySlots ≤ sendChainSlotsNeed F B encS stPb sOut := by
  constructor <;>
  · rcases hc0 with ⟨cPb, hch, hfp⟩ | ⟨hch, vn, hvn, hgt, hcv⟩
    · cases hkey : sOut.key <;>
        simp only [sendChainPhysNeed, sendChainSlotsNeed, hch, hfp, sendAfterChain0Cost, hkey] <;>
        exact Nat.le_trans (by omega) (Nat.le_add_right _ _)
    · cases hkey : sOut.key <;>
        simp only [sendChainPhysNeed, sendChainSlotsNeed, hch, hvn, hgt, ↓reduceIte, hcv, sendAfterChain0Cost, hkey] <;>
        exact Nat.le_trans (by omega) (Nat.add_le_add_left (Nat.le_add_right _ _) _)

private theorem uninit_join_5x16 (p : BitVec 64) :
    (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16 ∗
     ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 16) ⊢ ptsToUninit p 0x50 := by
  refine Entails.trans (by v5_fast_perm : _ ⊢
    (((ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16) ∗ ptsToUninit (p + 32#64) 16) ∗
      ptsToUninit (p + 48#64) 16) ∗ ptsToUninit (p + 64#64) 16) ?_
  rw [ptsToUninit_join2 p (p + 16#64) 16 16 rfl (by omega),
      ptsToUninit_join2 p (p + 32#64) 32 16 rfl (by omega),
      ptsToUninit_join2 p (p + 48#64) 48 16 rfl (by omega),
      ptsToUninit_join2 p (p + 64#64) 64 16 rfl (by omega)]
  exact Entails.rfl

private theorem uninit_split_5x16 (p : BitVec 64) :
    ptsToUninit p 0x50 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16 ∗
       ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 16) := by
  rw [ptsToUninit_split2 p 16 64 (by omega),
      ptsToUninit_split2 (p + 16#64) 16 48 (by omega),
      ptsToUninit_split2 (p + 16#64 + 16#64) 16 32 (by omega),
      ptsToUninit_split2 (p + 16#64 + 16#64 + 16#64) 16 16 (by omega)]
  simp only [BitVec.add_assoc]; rfl

section Chain

variable {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
  (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
  (abortPre : SepProp) (callocStack : Nat) (useMlKem : Bool)
  (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
  (retQ tailQ : List Val → SepProp)

local macro "spqrWP" blk:term "," args:term : term =>
  `(wpBlockTerm arm64V4Arch .erased
    (cliSpqrSendEnvCtx pl m F K B abortPre callocStack useMlKem) cfg cliSpqrSendCoins_l2 ab retQ tailQ (fun out _ => onExit out) $blk $args)

/-! ## 2. Shared Chain Core (`B51..B57`, `B61..B64`, `B66`, `B72..B73`, `B104`) -/

/-- Shared `B54 -> B55/B56 -> B57`: reassembles `ChainOwn ch0` at `0x590`, optionally calls
`Chain::add_epoch` (`sym 41`) when `optEs = some es`, checks `epoch ≠ 0`, and enters CPS `hk57`. -/
private theorem b54_to_b57_core
    (hab_al : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64)
    (ch0 ch1 : Chain) (ch0Cap : Nat) (ch0Tail80 : List (BitVec 8)) (ch0H : SepProp)
    (hch0Tail : ch0Tail80.length = 80)
    (hch0Rec : ∀ dst : BitVec 64, dst.toNat + 0x58 ≤ 2 ^ 64 →
      (ptsToU64 dst .full (BitVec.ofNat 64 ch0Cap) ∗ ptsTo (dst + 8#64) .full ch0Tail80 ∗ ch0H) ⊢
        ChainOwn m.Block dst .full ch0)
    (optEs : Option EpochSecret) (esCap x27 epoch sretPtr x23 : BitVec 64) (hep_ne : epoch ≠ 0#64)
    (pa sa addPhys addSlots : Nat)
    (haddP : addPhys = match (generalizing := false) optEs with | none => 0 | some _ => B.chainAddEpochPhys ch0.links.length)
    (haddS : addSlots = match (generalizing := false) optEs with | none => 0 | some _ => B.chainAddEpochSlots ch0.links.length)
    (hstep : match (generalizing := false) optEs with
            | none => ch1 = ch0
            | some es => B.chainAddEpochPhys ch0.links.length ≤ pa ∧
                B.chainAddEpochSlots ch0.links.length ≤ sa ∧
                Chain.addEpoch (spqrHkdfWith F) ch0 es = .ok ch1 ∧
                112 * (ch0.links.length + 1) ≤ MAX_MALLOC_REQ)
    (Rb R : SepProp)
    (hk57 : ∀ (pa1 sa1 dropCap : Nat) (dropFlag : BitVec 64),
      pa - addPhys ≤ pa1 → sa - addSlots ≤ sa1 →
      (dropCap = 0 ∨ BitVec.ofNat 64 dropCap = 0xffffffffffffffff#64 ∨ dropCap < 2 ^ 63) →
      (dropFlag.toNat % 2 = 1 → dropCap ≠ 0 → BitVec.ofNat 64 dropCap ≠ 0xffffffffffffffff#64 → x27 ≠ 0#64) →
      (dropFlag.toNat % 2 = 1 → dropCap = 0 ∨ BitVec.ofNat 64 dropCap = 0xffffffffffffffff#64) →
      (ChainOwn m.Block (ab 0 + 0x590#64) .full ch1 ∗ ptsToUninit (ab 0 + 0xde0#64) 0x50 ∗
       ptsToUninit (ab 0 + 0x1260#64) 0x20 ∗ (|==> ptsToUninit (ab 0 + 0x1bc0#64) 16) ∗ m.Heap pa1 sa1 ∗ Rb ∗ R) ⊢
        spqrWP 57, [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 dropCap), .int .w64 x23,
          .int .w64 (ab 0 + 0x1260#64), .int .w64 dropFlag, .int .w64 (ab 0 + 0x1060#64),
          .int .w64 epoch, .int .w64 x27]) :
    (ptsTo (ab 0 + 0xe20#64) .full (ch0Tail80.drop 64) ∗ ch0H ∗
     ptsToUninit (ab 0 + 0xde0#64) 0x40 ∗
     OptEsAt1bc0 m.Block (ab 0) esCap x27 optEs ∗
     m.Heap pa sa ∗ (|==> (ptsToUninit (ab 0 + 0x590#64) 0x58 ∗ ptsToUninit (ab 0 + 0x1260#64) 0x20 ∗ Rb)) ∗ R) ⊢
      spqrWP 54,
        [.int .w64 sretPtr, .int .w64 esCap, .int .w64 x23, .int .w64 (ab 0 + 0x1260#64),
         .int .w64 (ab 0 + 0x1060#64), .int .w64 (ab 0 + 0x550#64), .int .w64 epoch, .int .w64 x27,
         .int .w64 (BitVec.ofNat 64 ch0Cap),
         .v128 (word128OfBytesLE ((((ch0Tail80.take 64).take 48).take 32).take 16) 0),
         .v128 (word128OfBytesLE ((((ch0Tail80.take 64).take 48).take 32).drop 16) 0),
         .v128 (word128OfBytesLE ((ch0Tail80.take 64).drop 48) 0),
         .v128 (word128OfBytesLE (((ch0Tail80.take 64).take 48).drop 32) 0)] := by
  have hude0 := ptsToUninit_split2 (ab 0 + 0xde0#64) 16 48 (by omega)
  have hude1 := ptsToUninit_split2 (ab 0 + 0xdf0#64) 16 32 (by omega)
  have hude2 := ptsToUninit_split2 (ab 0 + 0xe00#64) 16 16 (by omega)
  rw [show ab 0 + 0xde0#64 + 16#64 = ab 0 + 0xdf0#64 by fast_bv] at hude0
  rw [show ab 0 + 0xdf0#64 + 16#64 = ab 0 + 0xe00#64 by fast_bv] at hude1
  rw [show ab 0 + 0xe00#64 + 16#64 = ab 0 + 0xe10#64 by fast_bv] at hude2
  sep_rw [hude0, hude1, hude2]
  prog_steps 2
  refine elim_bupd_wpOps_store
    (Entails.trans (by v5_fast_perm : _ ⊢ (|==> (ptsToUninit (ab 0 + 0x590#64) 0x58 ∗ ptsToUninit (ab 0 + 0x1260#64) 0x20 ∗ Rb)) ∗ _)
      (bupd_frame_r _ _)) ?_
  repeat rw [sepConj_assoc]
  have hu590 := ptsToUninit_split2 (ab 0 + 0x590#64) 8 80 (by omega)
  rw [show ab 0 + 0x590#64 + 8#64 = ab 0 + 0x598#64 by fast_bv] at hu590
  sep_rw [hu590, uninit_split_5x16 (ab 0 + 0x598#64)]
  conv_lhs => simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hq0_l : ((((ch0Tail80.take 64).take 48).take 32).take 16).length = 16 := by simp [hch0Tail]
  have hq1_l : ((((ch0Tail80.take 64).take 48).take 32).drop 16).length = 16 := by simp [hch0Tail]
  have hq2_l : (((ch0Tail80.take 64).take 48).drop 32).length = 16 := by simp [hch0Tail]
  have hq3_l : ((ch0Tail80.take 64).drop 48).length = 16 := by simp [hch0Tail]
  have hq4_l : (ch0Tail80.drop 64).length = 16 := by simp [hch0Tail]
  have hre_ch0 : (ptsTo (ab 0 + 0x590#64) .full (leBytes64 (BitVec.ofNat 64 ch0Cap)) ∗
      ptsTo (ab 0 + 0x598#64) .full ((((ch0Tail80.take 64).take 48).take 32).take 16) ∗
      ptsTo (ab 0 + 0x5a8#64) .full ((((ch0Tail80.take 64).take 48).take 32).drop 16) ∗
      ptsTo (ab 0 + 0x5b8#64) .full (((ch0Tail80.take 64).take 48).drop 32) ∗
      ptsTo (ab 0 + 0x5c8#64) .full ((ch0Tail80.take 64).drop 48) ∗
      ptsTo (ab 0 + 0x5d8#64) .full (ch0Tail80.drop 64) ∗ ch0H) ⊢
      ChainOwn m.Block (ab 0 + 0x590#64) .full ch0 := by
    have hj5 := ptsTo_join_5x16 (ab 0 + 0x598#64) ch0Tail80 hch0Tail (by fast_bv)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hj5
    change (ptsToU64 (ab 0 + 0x590#64) .full (BitVec.ofNat 64 ch0Cap) ∗ _) ⊢ _
    sep_rw [hj5]
    have hrec := hch0Rec (ab 0 + 0x590#64) (by fast_bv)
    rw [show ab 0 + 0x590#64 + 8#64 = ab 0 + 0x598#64 by fast_bv] at hrec
    exact Entails.trans (by v5_fast_perm) hrec
  have hre_de0 : (ptsTo (ab 0 + 0xde0#64) .full ((((ch0Tail80.take 64).take 48).take 32).take 16) ∗
      ptsTo (ab 0 + 0xdf0#64) .full ((((ch0Tail80.take 64).take 48).take 32).drop 16) ∗
      ptsTo (ab 0 + 0xe00#64) .full (((ch0Tail80.take 64).take 48).drop 32) ∗
      ptsTo (ab 0 + 0xe10#64) .full ((ch0Tail80.take 64).drop 48) ∗
      ptsTo (ab 0 + 0xe20#64) .full (ch0Tail80.drop 64)) ⊢ |==> ptsToUninit (ab 0 + 0xde0#64) 0x50 := by
    refine Entails.trans (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 hq0_l)
      (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 hq1_l)
        (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 hq2_l)
          (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 hq3_l)
            (ptsTo_full_to_uninit_len _ _ 16 hq4_l))))) (bupd_mono ?_)
    have hj := uninit_join_5x16 (ab 0 + 0xde0#64)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hj
    exact Entails.trans (by v5_fast_perm) hj
  refine Entails.trans (by v5_fast_perm : _ ⊢ OptEsAt1bc0 m.Block (ab 0) esCap x27 optEs ∗ _) ?_
  unfold OptEsAt1bc0
  cases optEs with
  | none =>
    dsimp only at haddP haddS hstep hk57 ⊢
    subst haddP; subst haddS; subst hstep
    elim_pure hesCap
    subst hesCap
    prog_steps 28
    conv_lhs =>
      simp only [Val.encodeLE, Val.decodeLE, AtomSep.Pure.word128OfBytesLE_leBytes128,
        q16_roundtrip hq0_l, q16_roundtrip hq1_l, q16_roundtrip hq2_l, q16_roundtrip hq3_l, q16_roundtrip hq4_l]
    apply elim_bupd_wpOps_store_frame (hUpd := hre_de0)
    · v5_fast_perm
    prog_steps 3
    conv_lhs =>
      simp only [Val.encodeLE, Val.decodeLE, Val.as64, Val.as128, ProofLib.V4.MemW.bytes, List.drop_zero,
        List.take_of_length_le (le_of_eq hq4_l), AtomSep.Pure.word128OfBytesLE_leBytes128,
        q16_roundtrip hq0_l, q16_roundtrip hq1_l, q16_roundtrip hq2_l, q16_roundtrip hq3_l, q16_roundtrip hq4_l]
    refine wp_if_split (fun _ => ?_) (fun hbr => ?_)
    · refine apply_lhs (by v5_fast_perm) hre_ch0 ?_
      prog_steps 3
      refine wp_if_split (fun hep0 => ?_) (fun _ => ?_)
      · exfalso; exact hep_ne (beq_iff_eq.mp hep0)
      · have hk' := hk57 pa sa (2 ^ 64 - 1) 1#64 (by omega) (by omega)
          (Or.inr (Or.inl (by decide))) (fun _ _ h => absurd (by decide) h) (fun _ => Or.inr (by decide))
        exact Entails.trans (by v5_fast_perm) hk'
    · exfalso; revert hbr; decide
  | some es =>
    dsimp only at haddP haddS hstep hk57 ⊢
    subst haddP; subst haddS
    elim_ex cap; elim_pure ⟨hesCap, hle, hlt, hnz, hbnd⟩; subst hesCap
    prog_steps 28
    conv_lhs =>
      simp only [Val.encodeLE, Val.decodeLE, AtomSep.Pure.word128OfBytesLE_leBytes128,
        q16_roundtrip hq0_l, q16_roundtrip hq1_l, q16_roundtrip hq2_l, q16_roundtrip hq3_l, q16_roundtrip hq4_l]
    apply elim_bupd_wpOps_store_frame (hUpd := hre_de0)
    · v5_fast_perm
    prog_steps 3
    conv_lhs =>
      simp only [Val.encodeLE, Val.decodeLE, Val.as64, Val.as128, ProofLib.V4.MemW.bytes, List.drop_zero,
        List.take_of_length_le (le_of_eq hq4_l), AtomSep.Pure.word128OfBytesLE_leBytes128,
        q16_roundtrip hq0_l, q16_roundtrip hq1_l, q16_roundtrip hq2_l, q16_roundtrip hq3_l, q16_roundtrip hq4_l]
    refine wp_if_split (fun hbr => ?_) (fun _ => ?_)
    · exfalso; exact cap_add1_ne_zero hlt (beq_iff_eq.mp hbr)
    · refine apply_lhs (by v5_fast_perm) hre_ch0 ?_
      have hu1260a := ptsToUninit_split2 (ab 0 + 0x1260#64) 8 24 (by omega)
      have hu1260b := ptsToUninit_split2 (ab 0 + 0x1268#64) 8 16 (by omega)
      rw [show ab 0 + 0x1260#64 + 8#64 = ab 0 + 0x1268#64 by fast_bv] at hu1260a
      rw [show ab 0 + 0x1268#64 + 8#64 = ab 0 + 0x1270#64 by fast_bv] at hu1260b
      sep_rw [hu1260a, hu1260b]
      have hj_es := ptsTo_join2 (ab 0 + 0x1bc0#64) (ab 0 + 0x1bc8#64)
        (leBytes64 (BitVec.ofNat 64 es.secret.length)) (leBytes64 es.epoch) 8 8
        (by fast_bv) rfl rfl (by fast_bv)
      refine apply_lhs (by v5_fast_perm : _ ⊢
        (ptsToU64 (ab 0 + 0x1bc0#64) .full (BitVec.ofNat 64 es.secret.length) ∗
         ptsToU64 (ab 0 + 0x1bc8#64) .full es.epoch) ∗ _) (Entails.of_eq hj_es) ?_
      have hes_len : (leBytes64 (BitVec.ofNat 64 es.secret.length) ++ leBytes64 es.epoch).length = 16 := by simp [leBytes64]
      prog_steps 10
      conv_lhs => rw [v4_w128_rt hes_len]
      refine apply_lhs (by v5_fast_perm) (ptsTo_full_to_uninit_len (ab 0 + 0x1bc0#64) (leBytes64 (BitVec.ofNat 64 es.secret.length) ++ leBytes64 es.epoch) 16 hes_len) ?_
      have hsp_es := ptsTo_split2 (ab 0 + 0x1270#64)
        (leBytes64 (BitVec.ofNat 64 es.secret.length) ++ leBytes64 es.epoch) 8 8 hes_len (by fast_bv)
      rw [List.take_left' (by simp [leBytes64]), List.drop_left' (by simp [leBytes64]),
          show ab 0 + 0x1270#64 + 8#64 = ab 0 + 0x1278#64 by fast_bv] at hsp_es
      sep_rw [hsp_es]
      have hes_own : (ptsTo (ab 0 + 0x1260#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 cap))) ∗
          ptsTo (ab 0 + 0x1268#64) .full (Val.encodeLE .w64 (.int .w64 x27)) ∗
          ptsTo (ab 0 + 0x1270#64) .full (leBytes64 (BitVec.ofNat 64 es.secret.length)) ∗
          ptsTo (ab 0 + 0x1278#64) .full (leBytes64 es.epoch) ∗
          (if cap = 0 then emp else ptsTo x27 .full es.secret ∗
            ptsToUninit (x27 + BitVec.ofNat 64 es.secret.length) (cap - es.secret.length) ∗ m.Block x27 cap)) ⊢
          EpochSecretOwn m.Block (ab 0 + 0x1260#64) .full es := by
        unfold EpochSecretOwn
        have hv := pack_spqrByteVecOwn m.Block (ab 0 + 0x1260#64) x27 cap es.secret ⟨by fast_bv, hle, hlt, hnz, hbnd⟩
        rw [show ab 0 + 0x1260#64 + 8#64 = ab 0 + 0x1268#64 by fast_bv,
            show ab 0 + 0x1260#64 + 16#64 = ab 0 + 0x1270#64 by fast_bv] at hv
        rw [show ab 0 + 0x1260#64 + 0x18#64 = ab 0 + 0x1278#64 by fast_bv]
        change (ptsToU64 (ab 0 + 0x1260#64) .full (BitVec.ofNat 64 cap) ∗
            ptsToU64 (ab 0 + 0x1268#64) .full x27 ∗
            ptsToU64 (ab 0 + 0x1270#64) .full (BitVec.ofNat 64 es.secret.length) ∗
            ptsToU64 (ab 0 + 0x1278#64) .full es.epoch ∗ _) ⊢ _
        sep_rw [hv]; exact pure_sepConj_intro_left (by fast_bv) (by v5_fast_perm)
      refine apply_lhs (by v5_fast_perm) hes_own ?_
      apply call_void (xs := [ab 0 + 0x590#64, ab 0 + 0x1260#64])
        (abi := chainAddEpochCallSpec F m.Heap m.Block (ab 0 + 0x590#64) (ab 0 + 0x1260#64) ch0 ch1 es
          pa sa (B.chainAddEpochPhys ch0.links.length) (B.chainAddEpochSlots ch0.links.length) B.chainAddEpochStack)
      · dsimp only [chainAddEpochCallSpec, regsOfGpr, listAt]
        exact frame_pure_pre ⟨rfl, rfl, hstep.2.2.1, by fast_bv, by fast_bv, by fast_bv, by fast_bv, hstep.2.2.2, hstep.1, hstep.2.1⟩ (by v5_fast_perm)
      · dsimp only [cliSpqrSendEnvCtx]
        exact ⟨ab 0 + 0x590#64, ab 0 + 0x1260#64, ch0, ch1, es, pa, sa, rfl⟩
      · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map]; rfl
      · dsimp only [chainAddEpochCallSpec]
        elim_ex pa1; elim_ex sa1; elim_pure ⟨hpa1, hsa1⟩
        prog_steps 5
        refine wp_if_split (fun hep0 => ?_) (fun _ => ?_)
        · exfalso; exact hep_ne (beq_iff_eq.mp hep0)
        · have hne_t : (BitVec.ofNat 64 cap + 1#64 != 0#64) = true := by
            simp only [bne_iff_ne]; exact cap_add1_ne_zero hlt
          rw [hne_t]; simp only [↓reduceIte]
          exact Entails.trans (by v5_fast_perm)
            (hk57 pa1 sa1 cap 0#64 hpa1 hsa1 (Or.inr (Or.inr hlt)) (fun h => by simp at h) (fun h => by simp at h))

-- Shared proof for `B53` (`src24 = 0x1060`, `tmp80 = 0xd40`) and `B64` (`src24 = 0x590`, `tmp80 = 0xcf0`).
set_option hygiene false in
local macro "prove_chain_shuffle_to_b54" src24:term "," tmp80:term "," ch0Tail80:ident "," hch0Tail:ident "," hk54:ident : tactic =>
  `(tactic| (
    have hsp_s := ptsTo_split2 $src24 (($ch0Tail80).take 24) 16 8 (by simp [$hch0Tail:ident]) (by fast_bv)
    have hsp_d1 := ptsTo_split2 (ab 0 + 0x1280#64) (($ch0Tail80).drop 24) 48 8 (by simp [$hch0Tail:ident]) (by fast_bv)
    have hsp_d2 := ptsTo_split2 (ab 0 + 0x1280#64) ((($ch0Tail80).drop 24).take 48) 32 16 (by simp [$hch0Tail:ident]) (by fast_bv)
    have hsp_d3 := ptsTo_split2 (ab 0 + 0x1280#64) (((($ch0Tail80).drop 24).take 48).take 32) 16 16 (by simp [$hch0Tail:ident]) (by fast_bv)
    have hut0 := ptsToUninit_split2 $tmp80 16 64 (by omega)
    have hut1 := ptsToUninit_split2 ($tmp80 + 16#64) 8 56 (by omega)
    have hut2 := ptsToUninit_split2 ($tmp80 + 24#64) 16 40 (by omega)
    have hut3 := ptsToUninit_split2 ($tmp80 + 40#64) 16 24 (by omega)
    have hut4 := ptsToUninit_split2 ($tmp80 + 56#64) 16 8 (by omega)
    rw [show $tmp80 + 16#64 + 8#64 = $tmp80 + 24#64 by fast_bv] at hut1
    rw [show $tmp80 + 24#64 + 16#64 = $tmp80 + 40#64 by fast_bv] at hut2
    rw [show $tmp80 + 40#64 + 16#64 = $tmp80 + 56#64 by fast_bv] at hut3
    rw [show $tmp80 + 56#64 + 16#64 = $tmp80 + 72#64 by fast_bv] at hut4
    sep_rw [hsp_s, hsp_d1, hsp_d2, hsp_d3, hut0, hut1, hut2, hut3, hut4]
    conv_lhs => simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hl_s0 : (($ch0Tail80).take 24 |>.take 16).length = 16 := by simp [$hch0Tail:ident]
    have hl_s1 : (($ch0Tail80).take 24 |>.drop 16).length = 8 := by simp [$hch0Tail:ident]
    have hl_d0 : ((((($ch0Tail80).drop 24).take 48).take 32).take 16).length = 16 := by simp [$hch0Tail:ident]
    have hl_d1 : ((((($ch0Tail80).drop 24).take 48).take 32).drop 16).length = 16 := by simp [$hch0Tail:ident]
    have hl_d2 : ((($ch0Tail80).drop 24).take 48 |>.drop 32).length = 16 := by simp [$hch0Tail:ident]
    have hl_d3 : (($ch0Tail80).drop 24 |>.drop 48).length = 8 := by simp [$hch0Tail:ident]
    -- Phase 1: ops 0..23 (stores to tmp80+24, 40, 56, 72)
    prog_steps 21
    conv_lhs => simp only [BitVec.add_assoc, BitVec.reduceAdd]
    conv_lhs => rw [v4_w128_rt hl_d0, v4_w128_rt hl_d1, v4_w128_rt hl_d2, v4_w64_rt hl_d3]
    have hj1 := ptsTo_join2 ($tmp80 + 24#64) ($tmp80 + 40#64)
      ((((($ch0Tail80).drop 24).take 48).take 32).take 16) ((((($ch0Tail80).drop 24).take 48).take 32).drop 16)
      16 16 (by fast_bv) hl_d0 hl_d1 (by fast_bv)
    rw [List.take_append_drop] at hj1
    have hj2 := ptsTo_join2 ($tmp80 + 24#64) ($tmp80 + 56#64)
      (((($ch0Tail80).drop 24).take 48).take 32) (((($ch0Tail80).drop 24).take 48).drop 32)
      32 16 (by fast_bv) (by simp [$hch0Tail:ident]) hl_d2 (by fast_bv)
    rw [List.take_append_drop] at hj2
    have hj3 := ptsTo_join2 ($tmp80 + 24#64) ($tmp80 + 72#64)
      ((($ch0Tail80).drop 24).take 48) ((($ch0Tail80).drop 24).drop 48)
      48 8 (by fast_bv) (by simp [$hch0Tail:ident]) hl_d3 (by fast_bv)
    rw [List.take_append_drop] at hj3
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hj1 hj2 hj3
    refine apply_lhs (by v5_fast_perm) (Entails.of_eq hj1) ?_
    refine apply_lhs (by v5_fast_perm) (Entails.of_eq hj2) ?_
    refine apply_lhs (by v5_fast_perm) (Entails.of_eq hj3) ?_
    have hr1 := ptsTo_split2 ($tmp80 + 24#64) (($ch0Tail80).drop 24) 8 48 (by simp [$hch0Tail:ident]) (by fast_bv)
    have hr2 := ptsTo_split2 ($tmp80 + 32#64) ((($ch0Tail80).drop 24).drop 8) 32 16 (by simp [$hch0Tail:ident]) (by fast_bv)
    have hr3 := ptsTo_split2 ($tmp80 + 32#64) (((($ch0Tail80).drop 24).drop 8).take 32) 16 16 (by simp [$hch0Tail:ident]) (by fast_bv)
    rw [show $tmp80 + 24#64 + 8#64 = $tmp80 + 32#64 by fast_bv] at hr1
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hr1 hr2 hr3
    sep_rw [hr1, hr2, hr3]
    have hl_r0 : ((($ch0Tail80).drop 24).take 8).length = 8 := by simp [$hch0Tail:ident]
    have hl_r1 : ((((($ch0Tail80).drop 24).drop 8).take 32).take 16).length = 16 := by simp [$hch0Tail:ident]
    have hl_r2 : ((((($ch0Tail80).drop 24).drop 8).take 32).drop 16).length = 16 := by simp [$hch0Tail:ident]
    have hl_r3 : (((($ch0Tail80).drop 24).drop 8).drop 32).length = 16 := by simp [$hch0Tail:ident]
    -- Phase 2: ops 24..35 (loads tmp80+48, 32, 64; stores tmp80+16, tmp80+0, 0xe20)
    prog_steps 12
    conv_lhs => rw [v4_w64_rt hl_s1, v4_w128_rt hl_s0, v4_w128_rt hl_r3]
    have hj_mid := ptsTo_join2 ($tmp80 + 16#64) ($tmp80 + 24#64)
      ((($ch0Tail80).take 24).drop 16) ((($ch0Tail80).drop 24).take 8) 8 8
      (by fast_bv) hl_s1 hl_r0 (by fast_bv)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hj_mid
    refine apply_lhs (by v5_fast_perm) (Entails.of_eq hj_mid) ?_
    have hl_mid : (((($ch0Tail80).take 24).drop 16) ++ ((($ch0Tail80).drop 24).take 8)).length = 16 := by simp [$hch0Tail:ident]
    -- Phase 3: ops 36..37 + br 54
    prog_steps 4
    -- Reclaim tmp80 (80), src24 (24), ab+0x1280 (56)
    have hre_tmp : (ptsTo $tmp80 .full (($ch0Tail80).take 24 |>.take 16) ∗
        ptsTo ($tmp80 + 16#64) .full ((($ch0Tail80).take 24).drop 16 ++ (($ch0Tail80).drop 24).take 8) ∗
        ptsTo ($tmp80 + 32#64) .full ((((($ch0Tail80).drop 24).drop 8).take 32).take 16) ∗
        ptsTo ($tmp80 + 48#64) .full ((((($ch0Tail80).drop 24).drop 8).take 32).drop 16) ∗
        ptsTo ($tmp80 + 64#64) .full (((($ch0Tail80).drop 24).drop 8).drop 32)) ⊢ |==> ptsToUninit $tmp80 0x50 := by
      refine Entails.trans (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 hl_s0)
        (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 hl_mid)
          (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 hl_r1)
            (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 hl_r2)
              (ptsTo_full_to_uninit_len _ _ 16 hl_r3))))) (bupd_mono ?_)
      exact uninit_join_5x16 $tmp80
    have hre_src : (ptsTo $src24 .full (($ch0Tail80).take 24 |>.take 16) ∗
        ptsTo ($src24 + 16#64) .full (($ch0Tail80).take 24 |>.drop 16)) ⊢ |==> ptsToUninit $src24 24 := by
      refine Entails.trans (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 hl_s0) (ptsTo_full_to_uninit_len _ _ 8 hl_s1)) (bupd_mono ?_)
      rw [ptsToUninit_join2 $src24 ($src24 + 16#64) 16 8 rfl (by omega)]; exact Entails.rfl
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hre_tmp hre_src
    have hre_1280 : (ptsTo (ab 0 + 0x1280#64) .full ((((($ch0Tail80).drop 24).take 48).take 32).take 16) ∗
        ptsTo (ab 0 + 0x1290#64) .full ((((($ch0Tail80).drop 24).take 48).take 32).drop 16) ∗
        ptsTo (ab 0 + 0x12a0#64) .full ((($ch0Tail80).drop 24).take 48 |>.drop 32) ∗
        ptsTo (ab 0 + 0x12b0#64) .full (($ch0Tail80).drop 24 |>.drop 48)) ⊢ |==> ptsToUninit (ab 0 + 0x1280#64) 56 := by
      refine Entails.trans (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 hl_d0)
        (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 hl_d1)
          (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 hl_d2)
            (ptsTo_full_to_uninit_len _ _ 8 hl_d3)))) (bupd_mono ?_)
      refine Entails.trans (by v5_fast_perm : _ ⊢
        ((ptsToUninit (ab 0 + 0x1280#64) 16 ∗ ptsToUninit (ab 0 + 0x1290#64) 16) ∗
         ptsToUninit (ab 0 + 0x12a0#64) 16) ∗ ptsToUninit (ab 0 + 0x12b0#64) 8) ?_
      rw [ptsToUninit_join2 (ab 0 + 0x1280#64) (ab 0 + 0x1290#64) 16 16 (by fast_bv) (by omega),
          ptsToUninit_join2 (ab 0 + 0x1280#64) (ab 0 + 0x12a0#64) 32 16 (by fast_bv) (by omega),
          ptsToUninit_join2 (ab 0 + 0x1280#64) (ab 0 + 0x12b0#64) 48 8 (by fast_bv) (by omega)]
      exact Entails.rfl
    refine apply_lhs (by v5_fast_perm) hre_tmp ?_
    refine apply_lhs (by v5_fast_perm) hre_src ?_
    refine apply_lhs (by v5_fast_perm) hre_1280 ?_
    have hs0 : (($ch0Tail80).take 24).take 16 = (((($ch0Tail80).take 64).take 48).take 32).take 16 := by simp [List.take_take]
    have hs1 : (($ch0Tail80).take 24).drop 16 ++ (($ch0Tail80).drop 24).take 8 =
        (((($ch0Tail80).take 64).take 48).take 32).drop 16 := by
      apply List.ext_getElem (by simp [$hch0Tail:ident]); intro i hi1 hi2
      simp only [List.getElem_append, List.length_drop, List.length_take, $hch0Tail:ident] at hi1 ⊢
      split <;> simp [List.getElem_drop, List.getElem_take] <;> (try congr 1; omega)
    have hs2 : (((($ch0Tail80).drop 24).drop 8).take 32).take 16 = ((($ch0Tail80).take 64).take 48).drop 32 := by
      apply List.ext_getElem (by simp [$hch0Tail:ident]); intro i _ _; simp [List.getElem_drop, List.getElem_take]
    have hs3 : (((($ch0Tail80).drop 24).drop 8).take 32).drop 16 = (($ch0Tail80).take 64).drop 48 := by
      apply List.ext_getElem (by simp [$hch0Tail:ident]); intro i _ _; simp [List.getElem_drop, List.getElem_take]; congr 1; omega
    have hs4 : ((($ch0Tail80).drop 24).drop 8).drop 32 = ($ch0Tail80).drop 64 := by simp [List.drop_drop]
    conv_lhs => simp only [hs4]
    conv_rhs =>
      simp only [Val.decodeLE, ProofLib.V4.MemW.bytes, List.drop_zero]
      rw [List.take_of_length_le (le_of_eq hl_s0), List.take_of_length_le (le_of_eq hl_mid),
          List.take_of_length_le (le_of_eq hl_r1), List.take_of_length_le (le_of_eq hl_r2),
          hs0, hs1, hs2, hs3]
    exact Entails.trans (by v5_fast_perm) $hk54
  ))

private theorem b53_shuffle_to_b54 (hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64)
    (ch0Cap : Nat) (ch0Tail80 : List (BitVec 8)) (hch0Tail : ch0Tail80.length = 80)
    (esCap epoch x27 sretPtr x23 : BitVec 64) (R : SepProp)
    (hk54 : (ptsTo (ab 0 + 0xe20#64) .full (ch0Tail80.drop 64) ∗ (|==> ptsToUninit (ab 0 + 0xd40#64) 0x50) ∗
       (|==> ptsToUninit (ab 0 + 0x1060#64) 24) ∗ (|==> ptsToUninit (ab 0 + 0x1280#64) 56) ∗ R) ⊢
      spqrWP 54,
        [.int .w64 sretPtr, .int .w64 esCap, .int .w64 x23, .int .w64 (ab 0 + 0x1260#64),
         .int .w64 (ab 0 + 0x1060#64), .int .w64 (ab 0 + 0x550#64), .int .w64 epoch, .int .w64 x27,
         .int .w64 (BitVec.ofNat 64 ch0Cap),
         .v128 (word128OfBytesLE ((((ch0Tail80.take 64).take 48).take 32).take 16) 0),
         .v128 (word128OfBytesLE ((((ch0Tail80.take 64).take 48).take 32).drop 16) 0),
         .v128 (word128OfBytesLE ((ch0Tail80.take 64).drop 48) 0),
         .v128 (word128OfBytesLE (((ch0Tail80.take 64).take 48).drop 32) 0)]) :
    (ptsTo (ab 0 + 0x1060#64) .full (ch0Tail80.take 24) ∗ ptsTo (ab 0 + 0x1280#64) .full (ch0Tail80.drop 24) ∗
     ptsToUninit (ab 0 + 0xd40#64) 0x50 ∗ ptsToUninit (ab 0 + 0xe20#64) 16 ∗ R) ⊢
      spqrWP 53,
        [.int .w64 sretPtr, .int .w64 esCap, .int .w64 x23, .int .w64 (ab 0 + 0x1260#64),
         .int .w64 (ab 0 + 0x1060#64), .int .w64 (ab 0 + 0x550#64), .int .w64 epoch, .int .w64 x27,
         .int .w64 (BitVec.ofNat 64 ch0Cap)] := by
  prove_chain_shuffle_to_b54 (ab 0 + 0x1060#64), (ab 0 + 0xd40#64), ch0Tail80, hch0Tail, hk54

private theorem b64_shuffle_to_b54 (hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64)
    (ch0Cap : Nat) (ch0Tail80 : List (BitVec 8)) (hch0Tail : ch0Tail80.length = 80)
    (esCap epoch x27 sretPtr x23 : BitVec 64) (R : SepProp)
    (hk54 : (ptsTo (ab 0 + 0xe20#64) .full (ch0Tail80.drop 64) ∗ (|==> ptsToUninit (ab 0 + 0xcf0#64) 0x50) ∗
       (|==> ptsToUninit (ab 0 + 0x590#64) 24) ∗ (|==> ptsToUninit (ab 0 + 0x1280#64) 56) ∗ R) ⊢
      spqrWP 54,
        [.int .w64 sretPtr, .int .w64 esCap, .int .w64 x23, .int .w64 (ab 0 + 0x1260#64),
         .int .w64 (ab 0 + 0x1060#64), .int .w64 (ab 0 + 0x550#64), .int .w64 epoch, .int .w64 x27,
         .int .w64 (BitVec.ofNat 64 ch0Cap),
         .v128 (word128OfBytesLE ((((ch0Tail80.take 64).take 48).take 32).take 16) 0),
         .v128 (word128OfBytesLE ((((ch0Tail80.take 64).take 48).take 32).drop 16) 0),
         .v128 (word128OfBytesLE ((ch0Tail80.take 64).drop 48) 0),
         .v128 (word128OfBytesLE (((ch0Tail80.take 64).take 48).drop 32) 0)]) :
    (ptsTo (ab 0 + 0x590#64) .full (ch0Tail80.take 24) ∗ ptsTo (ab 0 + 0x1280#64) .full (ch0Tail80.drop 24) ∗
     ptsToUninit (ab 0 + 0xcf0#64) 0x50 ∗ ptsToUninit (ab 0 + 0xe20#64) 16 ∗ R) ⊢
      spqrWP 64,
        [.int .w64 sretPtr, .int .w64 esCap, .int .w64 x23, .int .w64 (ab 0 + 0x1260#64),
         .int .w64 (ab 0 + 0x1060#64), .int .w64 (ab 0 + 0x550#64), .int .w64 epoch, .int .w64 x27,
         .int .w64 (BitVec.ofNat 64 ch0Cap)] := by
  prove_chain_shuffle_to_b54 (ab 0 + 0x590#64), (ab 0 + 0xcf0#64), ch0Tail80, hch0Tail, hk54

private theorem unpack_b51_inputs {G : SepProp}
    (hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64)
    (stPb : PqRatchetState) (sOut : V1Send spqrPolyApi (spqrAuthApi F))
    (epoch msgTag esCap x27 : BitVec 64) (R : SepProp)
    (hUninit : ∀ (p : BitVec 64) (n : Nat) (Q : SepProp),
      (∀ bs : List (BitVec 8), bs.length = n → (ptsTo p .full bs ∗ Q) ⊢ G) →
      (ptsToUninit p n ∗ Q) ⊢ G)
    (hk : ∀ (b0 b1a b1b b2 esBytes sbBs chTail : List (BitVec 8))
      (chW0 : BitVec 64) (esH sbH chH0 : SepProp),
      epoch = sOut.msg.epoch → b0.length = 16 → b1a.length = 14 → b1b.length = 2 → b2.length = 6 →
      esBytes.length = 16 → sbBs.length = 0x398 → chTail.length = 72 →
      (∀ dst : BitVec 64, dst.toNat + 0x30 ≤ 2 ^ 64 →
        (ptsToU64 dst .full sOut.msg.epoch ∗ ptsToU8 (dst + 8#64) .full (msgTag.truncate 8) ∗
         ptsToU8 (dst + 9#64) .full 1#8 ∗ ptsTo (dst + 0x0a#64) .full b0 ∗
         ptsTo (dst + 0x1a#64) .full b1a ∗ ptsTo (dst + 0x28#64) .full (b1b ++ b2)) ⊢ MessageOwn dst .full sOut.msg) →
      ((ptsTo (ab 0 + 0x1bc0#64) .full esBytes ∗ esH) ⊢ OptEsAt1bc0 m.Block (ab 0) esCap x27 sOut.key) →
      (∀ dst : BitVec 64, dst.toNat + 0x398 ≤ 2 ^ 64 →
        (ptsTo dst .full sbBs ∗ sbH) ⊢ StatesBodyOwn m.Block dst .full sOut.state) →
      ((stPb.chain = none → chW0 = vecNoneNicheWord) ∧
       (∀ cPb, stPb.chain = some cPb → ∃ c : Nat, c * 112 < 2 ^ 63 ∧ chW0 = BitVec.ofNat 64 c)) →
      ((ptsToU64 (ab 0 + 0x60#64) .full chW0 ∗ ptsTo (ab 0 + 0x60#64 + 8#64) .full chTail ∗ chH0) ⊢
        OptChainPBOwn m.Block (ab 0 + 0x60#64) .full stPb.chain) →
      (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full stPb.versionNegotiation ∗
       ptsToU64 (ab 0 + 0x60#64) .full chW0 ∗ ptsTo (ab 0 + 0x60#64 + 8#64) .full chTail ∗ chH0 ∗
       ptsToUninit (ab 0 + 0xb0#64) (0x550 - 0xb0) ∗
       ptsTo (ab 0 + 0x550#64) .full b0 ∗ ptsTo (ab 0 + 0x560#64) .full (b1a ++ b1b) ∗
       ptsTo (ab 0 + 0x570#64) .full b2 ∗ ptsToUninit (ab 0 + 0x576#64) 10 ∗
       ptsTo (ab 0 + 0x580#64) .full esBytes ∗ esH ∗
       ptsTo (ab 0 + 0x590#64) .full sbBs ∗ sbH ∗
       ptsToUninit (ab 0 + 0x928#64) (0x1f20 - 0x928) ∗ R) ⊢ G) :
    (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full stPb.versionNegotiation ∗
     OptChainPBOwn m.Block (ab 0 + 0x60#64) .full stPb.chain ∗ ptsToUninit (ab 0 + 0xb0#64) (0x550 - 0xb0) ∗
     MsgSlotAt0c00 (ab 0) epoch msgTag sOut.msg ∗ ptsToUninit (ab 0 + 0x576#64) 10 ∗
     OptEsSlotAt0c00 m.Block (ab 0) esCap x27 sOut.key ∗
     StatesBodyOwn m.Block (ab 0 + 0x590#64) .full sOut.state ∗
     ptsToUninit (ab 0 + 0x928#64) (0x1f20 - 0x928) ∗ R) ⊢ G := by
  have hbody : ∀ (b0 b1a b1b b2 : List (BitVec 8)),
      epoch = sOut.msg.epoch → b0.length = 16 → b1a.length = 14 → b1b.length = 2 → b2.length = 6 →
      (∀ dst : BitVec 64, dst.toNat + 0x30 ≤ 2 ^ 64 →
        (ptsToU64 dst .full sOut.msg.epoch ∗ ptsToU8 (dst + 8#64) .full (msgTag.truncate 8) ∗
         ptsToU8 (dst + 9#64) .full 1#8 ∗ ptsTo (dst + 0x0a#64) .full b0 ∗
         ptsTo (dst + 0x1a#64) .full b1a ∗ ptsTo (dst + 0x28#64) .full (b1b ++ b2)) ⊢ MessageOwn dst .full sOut.msg) →
      (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full stPb.versionNegotiation ∗
       OptChainPBOwn m.Block (ab 0 + 0x60#64) .full stPb.chain ∗ ptsToUninit (ab 0 + 0xb0#64) (0x550 - 0xb0) ∗
       ptsTo (ab 0 + 0x550#64) .full b0 ∗ ptsTo (ab 0 + 0x560#64) .full (b1a ++ b1b) ∗
       ptsTo (ab 0 + 0x570#64) .full b2 ∗ ptsToUninit (ab 0 + 0x576#64) 10 ∗
       OptEsSlotAt0c00 m.Block (ab 0) esCap x27 sOut.key ∗
       StatesBodyOwn m.Block (ab 0 + 0x590#64) .full sOut.state ∗
       ptsToUninit (ab 0 + 0x928#64) (0x1f20 - 0x928) ∗ R) ⊢ G := by
    intro b0 b1a b1b b2 hep hb0 hb1a hb1b hb2 hmsgRec
    refine apply_lhs (by v5_fast_perm) (relocatable_statesBodyOwn m.Block sOut.state (ab 0 + 0x590#64) (by fast_bv)) ?_
    elim_ex sbBs; elim_ex sbH; elim_pure ⟨hsbLen, hsbRec⟩
    have hes_body : ∀ (esBytes : List (BitVec 8)) (esH : SepProp), esBytes.length = 16 →
        ((ptsTo (ab 0 + 0x1bc0#64) .full esBytes ∗ esH) ⊢ OptEsAt1bc0 m.Block (ab 0) esCap x27 sOut.key) →
        (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full stPb.versionNegotiation ∗
         OptChainPBOwn m.Block (ab 0 + 0x60#64) .full stPb.chain ∗ ptsToUninit (ab 0 + 0xb0#64) (0x550 - 0xb0) ∗
         ptsTo (ab 0 + 0x550#64) .full b0 ∗ ptsTo (ab 0 + 0x560#64) .full (b1a ++ b1b) ∗
         ptsTo (ab 0 + 0x570#64) .full b2 ∗ ptsToUninit (ab 0 + 0x576#64) 10 ∗
         ptsTo (ab 0 + 0x580#64) .full esBytes ∗ esH ∗
         ptsTo (ab 0 + 0x590#64) .full sbBs ∗ sbH ∗
         ptsToUninit (ab 0 + 0x928#64) (0x1f20 - 0x928) ∗ R) ⊢ G := by
      intro esBytes esH hesLen hesRec
      have hst_ch0 : stPb.chain = none ∨ ∃ cPb, stPb.chain = some cPb := by cases stPb.chain <;> simp
      rcases hst_ch0 with hoptCh | ⟨cPb, hoptCh⟩
      · rw [hoptCh]
        refine Entails.trans (by v5_fast_perm : _ ⊢ OptChainPBOwn m.Block (ab 0 + 0x60#64) .full none ∗ _) ?_
        dsimp only [OptChainPBOwn]; elim_ex chTail; elim_pure ⟨hchBd, hchTail⟩
        exact Entails.trans (by v5_fast_perm)
          (hk b0 b1a b1b b2 esBytes sbBs chTail vecNoneNicheWord esH sbH emp
            hep hb0 hb1a hb1b hb2 hesLen hsbLen hchTail hmsgRec hesRec hsbRec
            ⟨fun _ => rfl, fun _ h => by rw [hoptCh] at h; cases h⟩
            (by rw [hoptCh]; unfold OptChainPBOwn; refine Entails.trans ?_ (sepExists_intro _ chTail)
                exact pure_sepConj_intro_left ⟨hchBd, hchTail⟩ (by v5_fast_perm)))
      · rw [hoptCh]
        refine Entails.trans (by v5_fast_perm : _ ⊢ OptChainPBOwn m.Block (ab 0 + 0x60#64) .full (some cPb) ∗ _) ?_
        dsimp only [OptChainPBOwn]
        refine apply_lhs (by v5_fast_perm) (chainPB_reloc_with_word0 m.Block (ab 0 + 0x60#64) cPb (by fast_bv)) ?_
        elim_ex chCap; elim_ex chTail; elim_ex chH0; elim_pure ⟨hchCap, hchTail, hchRec⟩
        exact Entails.trans (by v5_fast_perm)
          (hk b0 b1a b1b b2 esBytes sbBs chTail (BitVec.ofNat 64 chCap) esH sbH chH0
            hep hb0 hb1a hb1b hb2 hesLen hsbLen hchTail hmsgRec hesRec hsbRec
            ⟨(fun h => by rw [hoptCh] at h; cases h), fun _ _ => ⟨chCap, hchCap, rfl⟩⟩
            (by rw [hoptCh]; exact hchRec (ab 0 + 0x60#64) (by fast_bv)))
    have hkey0 : sOut.key = none ∨ ∃ es, sOut.key = some es := by cases sOut.key <;> simp
    rcases hkey0 with hkey | ⟨es, hkey⟩
    · rw [hkey]
      refine Entails.trans (by v5_fast_perm : _ ⊢ OptEsSlotAt0c00 m.Block (ab 0) esCap x27 none ∗ _) ?_
      dsimp only [OptEsSlotAt0c00]; elim_pure hesCap
      refine Entails.trans (by v5_fast_perm : _ ⊢ ptsToUninit (ab 0 + 0x580#64) 16 ∗ _)
        (hUninit _ _ _ fun esBytes hesLen => ?_)
      exact Entails.trans (by v5_fast_perm) (hes_body esBytes emp hesLen (by
        rw [hkey]; unfold OptEsAt1bc0; dsimp only
        refine Entails.trans (by v5_fast_perm) (Entails.trans (ptsTo_full_to_uninit_len (ab 0 + 0x1bc0#64) esBytes 16 hesLen) ?_)
        exact pure_sepConj_intro_left hesCap Entails.rfl))
    · rw [hkey]
      refine Entails.trans (by v5_fast_perm : _ ⊢ OptEsSlotAt0c00 m.Block (ab 0) esCap x27 (some es) ∗ _) ?_
      dsimp only [OptEsSlotAt0c00]; elim_ex cap; elim_pure ⟨hesCap, hle, hlt, hnz, hbnd⟩
      have hj_es := ptsTo_join2 (ab 0 + 0x580#64) (ab 0 + 0x588#64)
        (leBytes64 (BitVec.ofNat 64 es.secret.length)) (leBytes64 es.epoch) 8 8
        (by fast_bv) rfl rfl (by fast_bv)
      refine apply_lhs (by v5_fast_perm : _ ⊢
        (ptsToU64 (ab 0 + 0x580#64) .full (BitVec.ofNat 64 es.secret.length) ∗
         ptsToU64 (ab 0 + 0x588#64) .full es.epoch) ∗ _) (Entails.of_eq hj_es) ?_
      exact Entails.trans (by v5_fast_perm)
        (hes_body (leBytes64 (BitVec.ofNat 64 es.secret.length) ++ leBytes64 es.epoch)
          (if cap = 0 then emp else ptsTo x27 .full es.secret ∗
            ptsToUninit (x27 + BitVec.ofNat 64 es.secret.length) (cap - es.secret.length) ∗ m.Block x27 cap)
          (by simp [leBytes64]) (by
            rw [hkey]; unfold OptEsAt1bc0; dsimp only
            have hsp := ptsTo_split2 (ab 0 + 0x1bc0#64)
              (leBytes64 (BitVec.ofNat 64 es.secret.length) ++ leBytes64 es.epoch) 8 8 (by simp [leBytes64]) (by fast_bv)
            rw [List.take_left' (by simp [leBytes64]), List.drop_left' (by simp [leBytes64]),
                show ab 0 + 0x1bc0#64 + 8#64 = ab 0 + 0x1bc8#64 by fast_bv] at hsp
            rw [hsp]; refine Entails.trans ?_ (sepExists_intro _ cap)
            exact pure_sepConj_intro_left ⟨hesCap, hle, hlt, hnz, hbnd⟩ (by v5_fast_perm)))
  refine Entails.trans (by v5_fast_perm : _ ⊢ MsgSlotAt0c00 (ab 0) epoch msgTag sOut.msg ∗ _) ?_
  unfold MsgSlotAt0c00; elim_pure hep
  rcases sOut with ⟨⟨ep, pay⟩, key, st⟩; dsimp only at hep hbody ⊢
  cases pay with
  | none | ct1Ack _ =>
      dsimp only; elim_pure htag
      refine Entails.trans (by v5_fast_perm : _ ⊢ ptsToUninit (ab 0 + 0x550#64) 38 ∗ _)
        (hUninit _ _ _ fun bs hbs => ?_)
      have hsp1 := ptsTo_split2 (ab 0 + 0x550#64) bs 16 22 hbs (by fast_bv)
      have hsp2 := ptsTo_split2 (ab 0 + 0x560#64) (bs.drop 16) 16 6 (by simp [hbs]) (by fast_bv)
      rw [show ab 0 + 0x550#64 + 16#64 = ab 0 + 0x560#64 by fast_bv] at hsp1
      rw [show ab 0 + 0x560#64 + 16#64 = ab 0 + 0x570#64 by fast_bv] at hsp2
      sep_rw [hsp1, hsp2]
      let b0 := bs.take 16; let b1 := (bs.drop 16).take 16
      let b1a := b1.take 14; let b1b := b1.drop 14; let b2 := (bs.drop 16).drop 16
      rw [show (bs.drop 16).take 16 = b1a ++ b1b from (List.take_append_drop 14 b1).symm]
      exact Entails.trans (by v5_fast_perm)
        (hbody b0 b1a b1b b2 hep (by simp [b0, hbs]) (by simp [b1a, b1, hbs])
          (by simp [b1b, b1, hbs]) (by simp [b2, hbs]) fun dst hdst => by
            rw [htag]; unfold MessageOwn; dsimp only
            have hj1 := ptsTo_join2 (dst + 9#64) (dst + 0x0a#64) [1#8] b0 1 16 (by fast_bv) rfl (by simp [b0, hbs]) (by fast_bv)
            have hj2 := ptsTo_join2 (dst + 9#64) (dst + 0x1a#64) ([1#8] ++ b0) b1a 17 14 (by fast_bv) (by simp [b0, hbs]) (by simp [b1a, b1, hbs]) (by fast_bv)
            have hj3 := ptsTo_join2 (dst + 9#64) (dst + 0x28#64) (([1#8] ++ b0) ++ b1a) (b1b ++ b2) 31 8 (by fast_bv) (by simp [b0, b1a, b1, hbs]) (by simp [b1b, b1, b2, hbs]) (by fast_bv)
            refine pure_sepConj_intro_left hdst (sepConj_mono_right _ ?_)
            refine Entails.trans ?_ (sepExists_intro _ ((([1#8] ++ b0) ++ b1a) ++ (b1b ++ b2)))
            refine pure_sepConj_intro_left (by simp [b0, b1a, b1b, b1, b2, hbs]) ?_
            rw [← hj3, ← hj2, ← hj1, show ptsTo (dst + 9#64) .full [1#8] = ptsToU8 (dst + 9#64) .full 1#8 from rfl]
            v5_fast_perm)
  | hdr c | ek c | ekCt1Ack c | ct1 c | ct2 c =>
      dsimp only; elim_pure htag; dsimp only [ChunkOwn]; elim_pure _
      refine Entails.trans (by v5_fast_perm : _ ⊢ ptsToUninit (ab 0 + 0x572#64) 4 ∗ _)
        (hUninit _ _ _ fun p1 hp1 => ?_)
      have h32 : (c : Chunk).data.toList.length = 32 := (c : Chunk).data.toList_length
      have hsp := ptsTo_split2 (ab 0 + 0x550#64) (c : Chunk).data.toList 16 16 h32 (by fast_bv)
      rw [show ab 0 + 0x550#64 + 16#64 = ab 0 + 0x560#64 by fast_bv] at hsp
      rw [show ab 0 + 0x550#64 + 0x20#64 = ab 0 + 0x570#64 by fast_bv]
      sep_rw [hsp]
      have hj_570 := ptsTo_join2 (ab 0 + 0x570#64) (ab 0 + 0x572#64) (leBytes16 (c : Chunk).index) p1 2 4
        (by fast_bv) rfl hp1 (by fast_bv)
      refine apply_lhs (by v5_fast_perm : _ ⊢
        (ptsToU16 (ab 0 + 0x570#64) .full (c : Chunk).index ∗ ptsTo (ab 0 + 0x572#64) .full p1) ∗ _)
        (Entails.of_eq hj_570) ?_
      let b0 := (c : Chunk).data.toList.take 16; let b1 := (c : Chunk).data.toList.drop 16
      let b1a := b1.take 14; let b1b := b1.drop 14
      have hcat1 : (c : Chunk).data.toList.drop 16 = b1a ++ b1b := (List.take_append_drop 14 b1).symm
      rw [hcat1]
      exact Entails.trans (by v5_fast_perm)
        (hbody b0 b1a b1b (leBytes16 (c : Chunk).index ++ p1) hep
          (by simp [b0, h32]) (by simp [b1a, b1, h32]) (by simp [b1b, b1, h32]) (by simp [leBytes16, hp1])
          fun dst hdst => by
            rw [htag]; unfold MessageOwn; dsimp only
            refine pure_sepConj_intro_left hdst (sepConj_mono_right _ ?_)
            refine Entails.trans ?_ (sepExists_intro _ [1#8])
            refine Entails.trans ?_ (sepExists_intro _ p1)
            refine pure_sepConj_intro_left ⟨rfl, hp1⟩ ?_
            have hsp_a := ptsTo_split2 (dst + 0x28#64) ((b1b ++ leBytes16 (c : Chunk).index) ++ p1) 4 4
              (by simp [b1b, b1, h32, leBytes16, hp1]) (by fast_bv)
            rw [List.take_left' (by simp [b1b, b1, h32, leBytes16]), List.drop_left' (by simp [b1b, b1, h32, leBytes16])] at hsp_a
            have hsp_b := ptsTo_split2 (dst + 0x28#64) (b1b ++ leBytes16 (c : Chunk).index) 2 2
              (by simp [b1b, b1, h32, leBytes16]) (by fast_bv)
            rw [List.take_left' (by simp [b1b, b1, h32]), List.drop_left' (by simp [b1b, b1, h32])] at hsp_b
            have hj_c1 := ptsTo_join2 (dst + 0x0a#64) (dst + 0x1a#64) b0 b1a 16 14 (by fast_bv) (by simp [b0, h32]) (by simp [b1a, b1, h32]) (by fast_bv)
            have hj_c2 := ptsTo_join2 (dst + 0x0a#64) (dst + 0x28#64) (b0 ++ b1a) b1b 30 2 (by fast_bv) (by simp [b0, b1a, b1, h32]) (by simp [b1b, b1, h32]) (by fast_bv)
            have hcat_c : (b0 ++ b1a) ++ b1b = (c : Chunk).data.toList := by
              rw [List.append_assoc, ← hcat1]; exact List.take_append_drop 16 (c : Chunk).data.toList
            rw [← List.append_assoc, hsp_a, hsp_b,
                show dst + 0x28#64 + 4#64 = dst + 0x2c#64 by fast_bv,
                show dst + 0x28#64 + 2#64 = dst + 0x0a#64 + 0x20#64 by fast_bv]
            have hu8 : ptsToU8 (dst + 9#64) .full 1#8 = ptsTo (dst + 9#64) .full [1#8] := rfl
            have hu16 : ptsTo (dst + 0x0a#64 + 0x20#64) .full (leBytes16 (c : Chunk).index) =
                ptsToU16 (dst + 0x0a#64 + 0x20#64) .full (c : Chunk).index := rfl
            have hchunk_own : (ptsTo (dst + 0x0a#64) .full b0 ∗ ptsTo (dst + 0x1a#64) .full b1a ∗
                ptsTo (dst + 0x28#64) .full b1b ∗ ptsToU16 (dst + 0x0a#64 + 0x20#64) .full (c : Chunk).index) ⊢
                ChunkOwn (dst + 0x0a#64) .full c := by
              unfold ChunkOwn
              refine pure_sepConj_intro_left (by fast_bv) ?_
              rw [← hcat_c, ← hj_c2, ← hj_c1]; v5_fast_perm
            rw [hu8, hu16]; sep_rw [hchunk_own]; v5_fast_perm)

set_option maxHeartbeats 800000 in
/-- Shared `B51` prefix: relocates `StatesBodyOwn` + tag into `StatesOwn` at `0x190..0x530`,
packs `MsgSlotAt0c00` into `MessageOwn` at `0x1d70..0x1da0`, copies `OptEsSlotAt0c00` to `0x1bc0..0x1bd0`,
and dispatches on `stPb.chain` to `B52` (`some`) or `B61` (`none`). -/
private theorem b51_dispatch_core
    (hab_al : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64)
    (stPb : PqRatchetState) (sOut : V1Send spqrPolyApi (spqrAuthApi F))
    (epoch msgTag esCap x27 sretPtr : BitVec 64) (R : SepProp)
    (hk61 : stPb.chain = none →
      (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full stPb.versionNegotiation ∗
       OptChainPBOwn m.Block (ab 0 + 0x60#64) .full none ∗ ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗
       StatesOwn m.Block (ab 0 + 0x190#64) .full sOut.state ∗
       ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530) ∗ OptEsAt1bc0 m.Block (ab 0) esCap x27 sOut.key ∗
       ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗ MessageOwn (ab 0 + 0x1d70#64) .full sOut.msg ∗
       ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗ R) ⊢
        spqrWP 61, [.int .w64 sretPtr, .int .w64 esCap, .int .w64 vecNoneNicheWord,
          .int .w64 (ab 0 + 0x1260#64), .int .w64 (statesTagWord sOut.state), .int .w64 msgTag,
          .int .w64 (ab 0 + 0x1060#64), .int .w64 (ab 0 + 0x550#64), .int .w64 sOut.msg.epoch, .int .w64 x27])
    (hk52 : ∀ (cPb : ChainPB) (chCap : Nat), stPb.chain = some cPb → chCap * 112 < 2 ^ 63 →
      (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full stPb.versionNegotiation ∗
       ChainPBOwn m.Block (ab 0 + 0x60#64) .full cPb ∗ ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗
       StatesOwn m.Block (ab 0 + 0x190#64) .full sOut.state ∗
       ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530) ∗ OptEsAt1bc0 m.Block (ab 0) esCap x27 sOut.key ∗
       ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗ MessageOwn (ab 0 + 0x1d70#64) .full sOut.msg ∗
       ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗ R) ⊢
        spqrWP 52, [.int .w64 sretPtr, .int .w64 esCap, .int .w64 (BitVec.ofNat 64 chCap),
          .int .w64 (ab 0 + 0x1260#64), .int .w64 (ab 0 + 0x1060#64), .int .w64 (ab 0 + 0x550#64),
          .int .w64 sOut.msg.epoch, .int .w64 x27]) :
    (|==> (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full stPb.versionNegotiation ∗
     OptChainPBOwn m.Block (ab 0 + 0x60#64) .full stPb.chain ∗ ptsToUninit (ab 0 + 0xb0#64) (0x550 - 0xb0) ∗
     MsgSlotAt0c00 (ab 0) epoch msgTag sOut.msg ∗ ptsToUninit (ab 0 + 0x576#64) 10 ∗
     OptEsSlotAt0c00 m.Block (ab 0) esCap x27 sOut.key ∗
     StatesBodyOwn m.Block (ab 0 + 0x590#64) .full sOut.state ∗
     ptsToUninit (ab 0 + 0x928#64) (0x1f20 - 0x928) ∗ R)) ⊢
      spqrWP 51, [.int .w64 sretPtr, .int .w64 esCap, .int .w64 (ab 0 + 0x1260#64),
        .int .w64 (statesTagWord sOut.state), .int .w64 msgTag, .int .w64 (ab 0 + 0x1060#64),
        .int .w64 (ab 0 + 0x550#64), .int .w64 epoch, .int .w64 x27] := by
  prog_steps 2
  refine elim_bupd_wpOps_load Entails.rfl ?_
  refine unpack_b51_inputs pl m F ab hab_bnd stPb sOut epoch msgTag esCap x27 R
    (fun p n Q hk => elim_uninit_wpOps_load hk) ?_
  intro b0 b1a b1b b2 esBytes sbBs chTail chW0 esH sbH chH0
    hep hb0 hb1a hb1b hb2 hesLen hsbLen _ hmsgRec hesRec hsbRec hchW0 hchBack
  subst hep
  have hsp_sb1 := ptsTo_split2 (ab 0 + 0x590#64) sbBs 24 0x380 hsbLen (by fast_bv)
  have hsp_sb2 := ptsTo_split2 (ab 0 + 0x590#64) (sbBs.take 24) 16 8 (by simp [hsbLen]) (by fast_bv)
  rw [show ab 0 + 0x590#64 + 24#64 = ab 0 + 0x5a8#64 by fast_bv] at hsp_sb1
  rw [show ab 0 + 0x590#64 + 16#64 = ab 0 + 0x5a0#64 by fast_bv] at hsp_sb2
  -- Split `0xb0..0x550` (`0x4a0`): `[0xe0, 8, 16, 8, 0x380, 16, 8, 8]`
  have hub0 := ptsToUninit_split2 (ab 0 + 0xb0#64) 0xe0 0x3c0 (by omega)
  have hub1 := ptsToUninit_split2 (ab 0 + 0x190#64) 8 0x3b8 (by omega)
  have hub2 := ptsToUninit_split2 (ab 0 + 0x198#64) 16 0x3a8 (by omega)
  have hub3 := ptsToUninit_split2 (ab 0 + 0x1a8#64) 8 0x3a0 (by omega)
  have hub4 := ptsToUninit_split2 (ab 0 + 0x1b0#64) 0x380 32 (by omega)
  have hub5 := ptsToUninit_split2 (ab 0 + 0x530#64) 16 16 (by omega)
  have hub6 := ptsToUninit_split2 (ab 0 + 0x540#64) 8 8 (by omega)
  rw [show ab 0 + 0xb0#64 + 0xe0#64 = ab 0 + 0x190#64 by fast_bv] at hub0
  rw [show ab 0 + 0x190#64 + 8#64 = ab 0 + 0x198#64 by fast_bv] at hub1
  rw [show ab 0 + 0x198#64 + 16#64 = ab 0 + 0x1a8#64 by fast_bv] at hub2
  rw [show ab 0 + 0x1a8#64 + 8#64 = ab 0 + 0x1b0#64 by fast_bv] at hub3
  rw [show ab 0 + 0x1b0#64 + 0x380#64 = ab 0 + 0x530#64 by fast_bv] at hub4
  rw [show ab 0 + 0x530#64 + 16#64 = ab 0 + 0x540#64 by fast_bv] at hub5
  rw [show ab 0 + 0x540#64 + 8#64 = ab 0 + 0x548#64 by fast_bv] at hub6
  -- Split `0x928..0x1f20` (`0x15f8`): `[0x1298, 16, 0x1a0, 8, 2, 16, 16, 6, 0x180]`
  have hu90 := ptsToUninit_split2 (ab 0 + 0x928#64) 0x1298 0x360 (by omega)
  have hu91 := ptsToUninit_split2 (ab 0 + 0x1bc0#64) 16 0x350 (by omega)
  have hu92 := ptsToUninit_split2 (ab 0 + 0x1bd0#64) 0x1a0 0x1b0 (by omega)
  have hu93 := ptsToUninit_split2 (ab 0 + 0x1d70#64) 8 0x1a8 (by omega)
  have hu94 := ptsToUninit_split2 (ab 0 + 0x1d78#64) 2 0x1a6 (by omega)
  have hu95 := ptsToUninit_split2 (ab 0 + 0x1d7a#64) 16 0x196 (by omega)
  have hu96 := ptsToUninit_split2 (ab 0 + 0x1d8a#64) 16 0x186 (by omega)
  have hu97 := ptsToUninit_split2 (ab 0 + 0x1d9a#64) 6 0x180 (by omega)
  rw [show ab 0 + 0x928#64 + 0x1298#64 = ab 0 + 0x1bc0#64 by fast_bv] at hu90
  rw [show ab 0 + 0x1bc0#64 + 16#64 = ab 0 + 0x1bd0#64 by fast_bv] at hu91
  rw [show ab 0 + 0x1bd0#64 + 0x1a0#64 = ab 0 + 0x1d70#64 by fast_bv] at hu92
  rw [show ab 0 + 0x1d70#64 + 8#64 = ab 0 + 0x1d78#64 by fast_bv] at hu93
  rw [show ab 0 + 0x1d78#64 + 2#64 = ab 0 + 0x1d7a#64 by fast_bv] at hu94
  rw [show ab 0 + 0x1d7a#64 + 16#64 = ab 0 + 0x1d8a#64 by fast_bv] at hu95
  rw [show ab 0 + 0x1d8a#64 + 16#64 = ab 0 + 0x1d9a#64 by fast_bv] at hu96
  rw [show ab 0 + 0x1d9a#64 + 6#64 = ab 0 + 0x1da0#64 by fast_bv] at hu97
  sep_rw [hsp_sb1, hsp_sb2, hub0, hub1, hub2, hub3, hub4, hub5, hub6,
    hu90, hu91, hu92, hu93, hu94, hu95, hu96, hu97]
  have hsb0_l : ((sbBs.take 24).take 16).length = 16 := by simp [hsbLen]
  have hsb1_l : ((sbBs.take 24).drop 16).length = 8 := by simp [hsbLen]
  prog_steps 15
  apply call_gpr1 (xs := [ab 0 + 0x1b0#64, ab 0 + 0x5a8#64, 0x380#64])
    (abi := memcpyUninitSpec .full (sbBs.drop 24))
  · dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
    exact frame_pure_pre ⟨by simp [hsbLen], by fast_bv, by fast_bv⟩ (by v5_fast_perm)
  · dsimp only [cliSpqrSendEnvCtx]
    exact ⟨.full, sbBs.drop 24, rfl⟩
  · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map]; rfl
  · intro _; dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
    conv_lhs => rw [v4_w128_rt hsb0_l, v4_w64_rt hsb1_l]
    have hb1_l : (b1a ++ b1b).length = 16 := by simp [hb1a, hb1b]
    -- Step ops 17..36 before op 37 `ld.w64(0x56e)`!
    prog_steps 20
    have hsp_560 := ptsTo_split2 (ab 0 + 0x560#64) (b1a ++ b1b) 14 2 hb1_l (by fast_bv)
    rw [List.take_left' hb1a, List.drop_left' hb1a,
        show ab 0 + 0x560#64 + 14#64 = ab 0 + 0x56e#64 by fast_bv] at hsp_560
    sep_rw [hsp_560]
    have hj_56e := ptsTo_join2 (ab 0 + 0x56e#64) (ab 0 + 0x570#64) b1b b2 2 6
      (by fast_bv) hb1b hb2 (by fast_bv)
    refine apply_lhs (by v5_fast_perm : _ ⊢ (ptsTo (ab 0 + 0x56e#64) .full b1b ∗ ptsTo (ab 0 + 0x570#64) .full b2) ∗ _)
      (Entails.of_eq hj_56e) ?_
    have hb1b2_l : (b1b ++ b2).length = 8 := by simp [hb1b, hb2]
    -- Step ops 37..57 before op 58 `store.w64 0x1d98`!
    prog_steps 21
    conv_lhs => rw [v4_w128_rt hb1_l]
    have hsp_1d8a := ptsTo_split2 (ab 0 + 0x1d8a#64) (b1a ++ b1b) 14 2 hb1_l (by fast_bv)
    rw [List.take_left' hb1a, List.drop_left' hb1a,
        show ab 0 + 0x1d8a#64 + 14#64 = ab 0 + 0x1d98#64 by fast_bv] at hsp_1d8a
    sep_rw [hsp_1d8a]
    have h1d98_u : (ptsTo (ab 0 + 0x1d98#64) .full b1b ∗ ptsToUninit (ab 0 + 0x1d9a#64) 6) ⊢
        |==> ptsToUninit (ab 0 + 0x1d98#64) 8 := by
      refine Entails.trans (sepConj_mono_left _ (ptsTo_full_to_uninit_len _ _ 2 hb1b))
        (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
      rw [ptsToUninit_join2 (ab 0 + 0x1d98#64) (ab 0 + 0x1d9a#64) 2 6 (by fast_bv) (by omega)]
      exact Entails.rfl
    apply elim_bupd_wpOps_store_frame (hUpd := h1d98_u)
    · v5_fast_perm
    -- Step ops 58..65 before op 66 `store.w64 0x190`!
    prog_steps 6
    conv_lhs => rw [v4_w128_rt hesLen, v4_w128_rt hb0, v4_w128_rt hsb0_l,
        v4_w64_rt hsb1_l, v4_w64_rt hb1b2_l, v4_w16_pair_bytes]
    have h530_re : (ptsTo (ab 0 + 0x530#64) .full ((sbBs.take 24).take 16) ∗
        ptsTo (ab 0 + 0x540#64) .full ((sbBs.take 24).drop 16) ∗
        ptsToUninit (ab 0 + 0x548#64) 8 ∗
        ptsTo (ab 0 + 0x550#64) .full b0 ∗ ptsTo (ab 0 + 0x560#64) .full b1a ∗
        ptsTo (ab 0 + 0x56e#64) .full (b1b ++ b2) ∗ ptsToUninit (ab 0 + 0x576#64) 10 ∗
        ptsTo (ab 0 + 0x580#64) .full esBytes ∗
        ptsTo (ab 0 + 0x590#64) .full ((sbBs.take 24).take 16) ∗
        ptsTo (ab 0 + 0x5a0#64) .full ((sbBs.take 24).drop 16) ∗
        ptsTo (ab 0 + 0x5a8#64) .full (sbBs.drop 24) ∗
        ptsToUninit (ab 0 + 0x928#64) 0x1298) ⊢ |==> ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530) := by
      refine Entails.trans (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 hsb0_l)
        (bupd_pair (ptsTo_full_to_uninit_len _ _ 8 hsb1_l)
          (bupd_pair (bupd_intro _) (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 hb0)
            (bupd_pair (ptsTo_full_to_uninit_len _ _ 14 hb1a)
              (bupd_pair (ptsTo_full_to_uninit_len _ _ 8 hb1b2_l)
                (bupd_pair (bupd_intro _) (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 hesLen)
                  (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 hsb0_l)
                    (bupd_pair (ptsTo_full_to_uninit_len _ _ 8 hsb1_l)
                      (bupd_pair (ptsTo_full_to_uninit_len _ _ 0x380 (by simp [hsbLen])) (bupd_intro _)))))))))))) (bupd_mono ?_)
      refine Entails.trans (by v5_fast_perm : _ ⊢
        ((((((((((ptsToUninit (ab 0 + 0x530#64) 16 ∗ ptsToUninit (ab 0 + 0x540#64) 8) ∗
          ptsToUninit (ab 0 + 0x548#64) 8) ∗ ptsToUninit (ab 0 + 0x550#64) 16) ∗
          ptsToUninit (ab 0 + 0x560#64) 14) ∗ ptsToUninit (ab 0 + 0x56e#64) 8) ∗
          ptsToUninit (ab 0 + 0x576#64) 10) ∗ ptsToUninit (ab 0 + 0x580#64) 16) ∗
          ptsToUninit (ab 0 + 0x590#64) 16) ∗ ptsToUninit (ab 0 + 0x5a0#64) 8) ∗
          ptsToUninit (ab 0 + 0x5a8#64) 0x380) ∗ ptsToUninit (ab 0 + 0x928#64) 0x1298) ?_
      rw [ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x540#64) 16 8 (by fast_bv) (by omega),
          ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x548#64) 24 8 (by fast_bv) (by omega),
          ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x550#64) 32 16 (by fast_bv) (by omega),
          ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x560#64) 48 14 (by fast_bv) (by omega),
          ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x56e#64) 62 8 (by fast_bv) (by omega),
          ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x576#64) 70 10 (by fast_bv) (by omega),
          ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x580#64) 80 16 (by fast_bv) (by omega),
          ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x590#64) 96 16 (by fast_bv) (by omega),
          ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x5a0#64) 112 8 (by fast_bv) (by omega),
          ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x5a8#64) 120 0x380 (by fast_bv) (by omega),
          ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x928#64) 0x3f8 0x1298 (by fast_bv) (by omega)]
      exact Entails.rfl
    apply elim_bupd_wpOps_store_frame (hUpd := h530_re)
    · v5_fast_perm
    -- Step op 66 + condBr!
    prog_steps 3
    have hsp_tag := ptsTo_split2 (ab 0 + 0x1d78#64) [msgTag.truncate 8, 1#8] 1 1 rfl (by fast_bv)
    rw [show ab 0 + 0x1d78#64 + 1#64 = ab 0 + 0x1d79#64 by fast_bv] at hsp_tag
    sep_rw [hsp_tag]
    conv_lhs => simp only [List.take, List.drop]
    have hst_re : (ptsTo (ab 0 + 0x190#64) .full (Val.encodeLE .w64 (.int .w64 (statesTagWord sOut.state))) ∗
        ptsTo (ab 0 + 0x198#64) .full ((sbBs.take 24).take 16) ∗
        ptsTo (ab 0 + 0x1a8#64) .full ((sbBs.take 24).drop 16) ∗
        ptsTo (ab 0 + 0x1b0#64) .full (sbBs.drop 24) ∗ sbH) ⊢ StatesOwn m.Block (ab 0 + 0x190#64) .full sOut.state := by
      have j1 := ptsTo_join2 (ab 0 + 0x198#64) (ab 0 + 0x1a8#64) ((sbBs.take 24).take 16) ((sbBs.take 24).drop 16)
        16 8 (by fast_bv) hsb0_l hsb1_l (by fast_bv)
      rw [List.take_append_drop] at j1
      have j2 := ptsTo_join2 (ab 0 + 0x198#64) (ab 0 + 0x1b0#64) (sbBs.take 24) (sbBs.drop 24)
        24 0x380 (by fast_bv) (by simp [hsbLen]) (by simp [hsbLen]) (by fast_bv)
      rw [List.take_append_drop] at j2
      change (ptsToU64 (ab 0 + 0x190#64) .full (statesTagWord sOut.state) ∗ _) ⊢ _
      sep_rw [j1, j2]
      rw [show ab 0 + 0x198#64 = ab 0 + 0x190#64 + 8#64 by fast_bv]
      sep_rw [hsbRec (ab 0 + 0x190#64 + 8#64) (by fast_bv)]
      exact Entails.trans (by v5_fast_perm) (statesOwn_iff_tag_and_body m.Block (ab 0 + 0x190#64) .full sOut.state (by fast_bv)).2
    have hmsg_re : (ptsTo (ab 0 + 0x1d70#64) .full (Val.encodeLE .w64 (.int .w64 sOut.msg.epoch)) ∗
        ptsTo (ab 0 + 0x1d78#64) .full [msgTag.truncate 8] ∗
        ptsTo (ab 0 + 0x1d79#64) .full [1#8] ∗
        ptsTo (ab 0 + 0x1d7a#64) .full b0 ∗ ptsTo (ab 0 + 0x1d8a#64) .full b1a ∗
        ptsTo (ab 0 + 0x1d98#64) .full (b1b ++ b2)) ⊢ MessageOwn (ab 0 + 0x1d70#64) .full sOut.msg := by
      have h := hmsgRec (ab 0 + 0x1d70#64) (by fast_bv)
      rw [show ab 0 + 0x1d70#64 + 8#64 = ab 0 + 0x1d78#64 by fast_bv,
          show ab 0 + 0x1d70#64 + 9#64 = ab 0 + 0x1d79#64 by fast_bv,
          show ab 0 + 0x1d70#64 + 0x0a#64 = ab 0 + 0x1d7a#64 by fast_bv,
          show ab 0 + 0x1d70#64 + 0x1a#64 = ab 0 + 0x1d8a#64 by fast_bv,
          show ab 0 + 0x1d70#64 + 0x28#64 = ab 0 + 0x1d98#64 by fast_bv] at h
      exact h
    have hst_ch : stPb.chain = none ∨ ∃ cPb, stPb.chain = some cPb := by cases stPb.chain <;> simp
    rcases hst_ch with hoptCh | ⟨cPb, hoptCh⟩
    · have hw0 := hchW0.1 hoptCh; subst hw0
      refine wp_if_split (fun _ => ?_) (fun hbr => ?_)
      · refine apply_lhs (by v5_fast_perm) hst_re ?_
        refine apply_lhs (by v5_fast_perm) hmsg_re ?_
        refine apply_lhs (by v5_fast_perm) hchBack ?_
        refine apply_lhs (by v5_fast_perm) hesRec ?_
        rw [hoptCh]; exact Entails.trans (by sep_cancel) (hk61 hoptCh)
      · exfalso; revert hbr; decide
    · obtain ⟨chCap, hchCap, rfl⟩ := hchW0.2 cPb hoptCh
      refine wp_if_split (fun hbr => ?_) (fun _ => ?_)
      · exfalso; exact cap_add1_ne_zero (cap := chCap) (by omega) (beq_iff_eq.mp hbr)
      · refine apply_lhs (by v5_fast_perm) hst_re ?_
        refine apply_lhs (by v5_fast_perm) hmsg_re ?_
        refine apply_lhs (by v5_fast_perm) hchBack ?_
        refine apply_lhs (by v5_fast_perm) hesRec ?_
        rw [hoptCh]
        exact Entails.trans (by dsimp only [OptChainPBOwn]; sep_cancel) (hk52 cPb chCap hoptCh hchCap)

set_option maxHeartbeats 800000 in
/-- Shared `B52` (`Chain::from_pb`): copies `ChainPBOwn` from `0x60..0xb0` to `0x590..0x5e0`,
calls `sym 40` (`Chain::from_pb`), and branches to `B66 -> B67` (error) or `B53 -> B54 -> B57` (ok). -/
private theorem b52_from_pb_core
    (hab_al : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64)
    (cPb : ChainPB) (chCap : Nat) (_hchCap : chCap * 112 < 2 ^ 63)
    (sOut : V1Send spqrPolyApi (spqrAuthApi F))
    (optVn : Option VersionNegotiationPB) (esCap x27 sretPtr : BitVec 64) (pa sa : Nat) (R : SepProp)
    (hk67 : ∀ (err : Error) (errBs : List (BitVec 8)),
      Chain.fromPb cPb = .error err → SpqrErrorBytesMatch errBs err →
      (errPayloadProp err errBs ∗ OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full optVn ∗
       ptsToUninit (ab 0 + 0x60#64) 0x50 ∗ ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗
       StatesOwn m.Block (ab 0 + 0x190#64) .full sOut.state ∗
       (|==> ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530)) ∗ OptEsAt1bc0 m.Block (ab 0) esCap x27 sOut.key ∗
       ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗ MessageOwn (ab 0 + 0x1d70#64) .full sOut.msg ∗
       ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗ m.Heap pa sa ∗ R) ⊢
        spqrWP 67,
          [.int .w64 sretPtr, .int .w64 esCap, .int .w64 (BitVec.ofNat 64 chCap), .int .w64 x27,
           .int .w64 (word64OfBytesLE (errBs.drop 16) 0),
           .v128 (word128OfBytesLE (errBs.take 16) 0)])
    (hk57 : ∀ (ch0 ch1 : Chain) (pa1 sa1 dropCap : Nat) (dropFlag : BitVec 64),
      Chain.fromPb cPb = .ok ch0 →
      (match sOut.key with | none => ch1 = ch0 | some es => Chain.addEpoch (spqrHkdfWith F) ch0 es = .ok ch1) →
      pa - (match sOut.key with | none => 0 | some _ => B.chainAddEpochPhys ch0.links.length) ≤ pa1 →
      sa - (match sOut.key with | none => 0 | some _ => B.chainAddEpochSlots ch0.links.length) ≤ sa1 →
      (dropCap = 0 ∨ BitVec.ofNat 64 dropCap = 0xffffffffffffffff#64 ∨ dropCap < 2 ^ 63) →
      (dropFlag.toNat % 2 = 1 → dropCap ≠ 0 → BitVec.ofNat 64 dropCap ≠ 0xffffffffffffffff#64 → x27 ≠ 0#64) →
      (dropFlag.toNat % 2 = 1 → dropCap = 0 ∨ BitVec.ofNat 64 dropCap = 0xffffffffffffffff#64) →
      (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full optVn ∗
       ptsToUninit (ab 0 + 0x60#64) 0x50 ∗ ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗
       StatesOwn m.Block (ab 0 + 0x190#64) .full sOut.state ∗ ptsToUninit (ab 0 + 0x530#64) 0x60 ∗
       ChainOwn m.Block (ab 0 + 0x590#64) .full ch1 ∗
       ptsToUninit (ab 0 + 0x590#64 + 0x58#64) (0x1bc0 - (0x590 + 0x58)) ∗
       (|==> ptsToUninit (ab 0 + 0x1bc0#64) 16) ∗ ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗
       MessageOwn (ab 0 + 0x1d70#64) .full sOut.msg ∗ ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗
       m.Heap pa1 sa1 ∗ R) ⊢
        spqrWP 57,
          [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 dropCap), .int .w64 (BitVec.ofNat 64 chCap),
           .int .w64 (ab 0 + 0x1260#64), .int .w64 dropFlag, .int .w64 (ab 0 + 0x1060#64),
           .int .w64 sOut.msg.epoch, .int .w64 x27])
    (hadd_ok : ∀ ch0, Chain.fromPb cPb = .ok ch0 →
      (∃ ch1, match sOut.key with
        | none => ch1 = ch0
        | some es => Chain.addEpoch (spqrHkdfWith F) ch0 es = .ok ch1 ∧ (ch0.links.length + 1) * 112 ≤ MAX_MALLOC_REQ) ∧
      sOut.msg.epoch ≠ 0#64 ∧
      (match sOut.key with | none => 0 | some _ => B.chainAddEpochPhys ch0.links.length) ≤ pa ∧
      (match sOut.key with | none => 0 | some _ => B.chainAddEpochSlots ch0.links.length) ≤ sa) :
    (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full optVn ∗
     OptChainPBOwn m.Block (ab 0 + 0x60#64) .full (some cPb) ∗ ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗
     StatesOwn m.Block (ab 0 + 0x190#64) .full sOut.state ∗
     ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530) ∗ OptEsAt1bc0 m.Block (ab 0) esCap x27 sOut.key ∗
     ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗ MessageOwn (ab 0 + 0x1d70#64) .full sOut.msg ∗
     ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 52, [.int .w64 sretPtr, .int .w64 esCap, .int .w64 (BitVec.ofNat 64 chCap),
        .int .w64 (ab 0 + 0x1260#64), .int .w64 (ab 0 + 0x1060#64), .int .w64 (ab 0 + 0x550#64),
        .int .w64 sOut.msg.epoch, .int .w64 x27] := by
  refine apply_lhs (by v5_fast_perm) (relocatable_optChainPBOwn m.Block (some cPb) (ab 0 + 0x60#64) (by fast_bv)) ?_
  elim_ex cpBs; elim_ex cpH; elim_pure ⟨hcpLen, hcpRec⟩
  have hsp1 := ptsTo_split2 (ab 0 + 0x60#64) cpBs 64 16 hcpLen (by fast_bv)
  have hsp2 := ptsTo_split2 (ab 0 + 0x60#64) (cpBs.take 64) 48 16 (by simp [hcpLen]) (by fast_bv)
  have hsp3 := ptsTo_split2 (ab 0 + 0x60#64) ((cpBs.take 64).take 48) 32 16 (by simp [hcpLen]) (by fast_bv)
  have hsp4 := ptsTo_split2 (ab 0 + 0x60#64) (((cpBs.take 64).take 48).take 32) 16 16 (by simp [hcpLen]) (by fast_bv)
  -- Split `0x530..0x1bc0` (`0x1690`): `0x60 (0x530..0x590)`, `0x50 (0x590..0x5e0)`, `0x760 (0x5e0..0xd40)`,
  -- `0x50 (0xd40..0xd90)`, `0x50 (0xd90..0xde0)`, `0x40 (0xde0..0xe20)`, `0x10 (0xe20..0xe30)`,
  -- `0x230 (0xe30..0x1060)`, `16 (0x1060..0x1070)`, `8 (0x1070..0x1078)`, `0x1e8 (0x1078..0x1260)`,
  -- `0x58 (0x1260..0x12b8)`, `0x908 (0x12b8..0x1bc0)`
  have hu0 := ptsToUninit_split2 (ab 0 + 0x530#64) 0x60 0x1630 (by omega)
  have hu1 := ptsToUninit_split2 (ab 0 + 0x590#64) 0x50 0x15e0 (by omega)
  have hu2 := ptsToUninit_split2 (ab 0 + 0x5e0#64) 0x760 0xe80 (by omega)
  have hu3 := ptsToUninit_split2 (ab 0 + 0xd40#64) 0x50 0xe30 (by omega)
  have hu4 := ptsToUninit_split2 (ab 0 + 0xd90#64) 0x50 0xde0 (by omega)
  have hu5 := ptsToUninit_split2 (ab 0 + 0xde0#64) 0x40 0xda0 (by omega)
  have hu6 := ptsToUninit_split2 (ab 0 + 0xe20#64) 0x10 0xd90 (by omega)
  have hu7 := ptsToUninit_split2 (ab 0 + 0xe30#64) 0x230 0xb60 (by omega)
  have hu8 := ptsToUninit_split2 (ab 0 + 0x1060#64) 16 0xb50 (by omega)
  have hu9 := ptsToUninit_split2 (ab 0 + 0x1070#64) 8 0xb48 (by omega)
  have hu10 := ptsToUninit_split2 (ab 0 + 0x1078#64) 0x1e8 0x960 (by omega)
  have hu11 := ptsToUninit_split2 (ab 0 + 0x1260#64) 0x58 0x908 (by omega)
  rw [show ab 0 + 0x530#64 + 0x60#64 = ab 0 + 0x590#64 by fast_bv] at hu0
  rw [show ab 0 + 0x590#64 + 0x50#64 = ab 0 + 0x5e0#64 by fast_bv] at hu1
  rw [show ab 0 + 0x5e0#64 + 0x760#64 = ab 0 + 0xd40#64 by fast_bv] at hu2
  rw [show ab 0 + 0xd40#64 + 0x50#64 = ab 0 + 0xd90#64 by fast_bv] at hu3
  rw [show ab 0 + 0xd90#64 + 0x50#64 = ab 0 + 0xde0#64 by fast_bv] at hu4
  rw [show ab 0 + 0xde0#64 + 0x40#64 = ab 0 + 0xe20#64 by fast_bv] at hu5
  rw [show ab 0 + 0xe20#64 + 0x10#64 = ab 0 + 0xe30#64 by fast_bv] at hu6
  rw [show ab 0 + 0xe30#64 + 0x230#64 = ab 0 + 0x1060#64 by fast_bv] at hu7
  rw [show ab 0 + 0x1060#64 + 16#64 = ab 0 + 0x1070#64 by fast_bv] at hu8
  rw [show ab 0 + 0x1070#64 + 8#64 = ab 0 + 0x1078#64 by fast_bv] at hu9
  rw [show ab 0 + 0x1078#64 + 0x1e8#64 = ab 0 + 0x1260#64 by fast_bv] at hu10
  rw [show ab 0 + 0x1260#64 + 0x58#64 = ab 0 + 0x12b8#64 by fast_bv] at hu11
  sep_rw [hsp1, hsp2, hsp3, hsp4, hu0, hu1, uninit_split_5x16 (ab 0 + 0x590#64),
    hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11]
  conv_lhs => simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hc0_l : ((((cpBs.take 64).take 48).take 32).take 16).length = 16 := by simp [hcpLen]
  have hc1_l : ((((cpBs.take 64).take 48).take 32).drop 16).length = 16 := by simp [hcpLen]
  have hc2_l : (((cpBs.take 64).take 48).drop 32).length = 16 := by simp [hcpLen]
  have hc3_l : ((cpBs.take 64).drop 48).length = 16 := by simp [hcpLen]
  have hc4_l : (cpBs.drop 64).length = 16 := by simp [hcpLen]
  prog_steps 30
  have hre60 : (ptsTo (ab 0 + 0x60#64) .full ((((cpBs.take 64).take 48).take 32).take 16) ∗
      ptsTo (ab 0 + 0x70#64) .full ((((cpBs.take 64).take 48).take 32).drop 16) ∗
      ptsTo (ab 0 + 0x80#64) .full (((cpBs.take 64).take 48).drop 32) ∗
      ptsTo (ab 0 + 0x90#64) .full ((cpBs.take 64).drop 48) ∗
      ptsTo (ab 0 + 0xa0#64) .full (cpBs.drop 64)) ⊢ |==> ptsToUninit (ab 0 + 0x60#64) 0x50 := by
    refine Entails.trans (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 hc0_l)
      (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 hc1_l)
        (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 hc2_l)
          (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 hc3_l)
            (ptsTo_full_to_uninit_len _ _ 16 hc4_l))))) (bupd_mono ?_)
    have hj := uninit_join_5x16 (ab 0 + 0x60#64); simp only [BitVec.add_assoc, BitVec.reduceAdd] at hj
    exact Entails.trans (by v5_fast_perm) hj
  refine apply_lhs (by v5_fast_perm) hre60 ?_
  conv_lhs => rw [v4_w128_rt hc0_l, v4_w128_rt hc1_l, v4_w128_rt hc2_l, v4_w128_rt hc3_l, v4_w128_rt hc4_l]
  have hcp_590 : (ptsTo (ab 0 + 0x590#64) .full ((((cpBs.take 64).take 48).take 32).take 16) ∗
      ptsTo (ab 0 + 0x5a0#64) .full ((((cpBs.take 64).take 48).take 32).drop 16) ∗
      ptsTo (ab 0 + 0x5b0#64) .full (((cpBs.take 64).take 48).drop 32) ∗
      ptsTo (ab 0 + 0x5c0#64) .full ((cpBs.take 64).drop 48) ∗
      ptsTo (ab 0 + 0x5d0#64) .full (cpBs.drop 64) ∗ cpH) ⊢ ChainPBOwn m.Block (ab 0 + 0x590#64) .full cPb := by
    have hj5 := ptsTo_join_5x16 (ab 0 + 0x590#64) cpBs hcpLen (by fast_bv)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hj5
    sep_rw [hj5]; exact hcpRec (ab 0 + 0x590#64) (by fast_bv)
  refine apply_lhs (by v5_fast_perm) hcp_590 ?_
  apply call_sret (xs := [ab 0 + 0x590#64]) (x8 := ab 0 + 0x1260#64)
    (abi := chainFromPbSpec m.Heap m.Block (ab 0 + 0x590#64) (ab 0 + 0x1260#64) cPb pa sa m.freeStackNeed)
  · dsimp only [chainFromPbSpec, regsOfGpr, listAt]
    exact frame_pure_pre ⟨rfl, rfl, by fast_bv⟩ (by v5_fast_perm)
  · dsimp only [cliSpqrSendEnvCtx]
    exact ⟨ab 0 + 0x590#64, ab 0 + 0x1260#64, cPb, pa, sa, rfl⟩
  · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map]; rfl
  · dsimp only [chainFromPbSpec]
    prog_steps 1
    apply elim_bupd_wpOps_load_frame (hUpd := (Entails.rfl : (|==> ptsToUninit (ab 0 + 0x60#64) 0x50) ⊢ _))
    · v5_fast_perm
    cases hfp : Chain.fromPb cPb with
    | error err =>
      refine Entails.trans (by v5_fast_perm : _ ⊢ ChainResultOwn m.Block (ab 0 + 0x1260#64) .full (.error err) ∗ _) ?_
      dsimp only [ChainResultOwn]
      elim_ex tail56; elim_pure ⟨_, htail56⟩
      refine Entails.trans (by v5_fast_perm : _ ⊢ SpqrErrorOwn (ab 0 + 0x1260#64 + 8#64) .full err ∗ _) ?_
      rw [spqrErrorOwn_eq]
      elim_ex errBs; elim_pure ⟨_, herrBs⟩
      have herrLen : errBs.length = 24 := herrBs.1
      have hsp_e := ptsTo_split2 (ab 0 + 0x1268#64) errBs 16 8 herrLen (by fast_bv)
      rw [show ab 0 + 0x1260#64 + 8#64 = ab 0 + 0x1268#64 by fast_bv]
      rw [show ab 0 + 0x1268#64 + 16#64 = ab 0 + 0x1278#64 by fast_bv] at hsp_e
      sep_rw [hsp_e]
      have he0_l : (errBs.take 16).length = 16 := by simp [herrLen]
      have he1_l : (errBs.drop 16).length = 8 := by simp [herrLen]
      prog_steps 18
      refine wp_if_split (fun _ => ?_) (fun hbr => ?_)
      · conv_lhs => rw [v4_w128_rt he0_l, v4_w64_rt he1_l]
        prog_steps 6
        -- Reclaim entire `0x530..0x1bc0` (`0x1690`)
        have hre_all : (ptsToUninit (ab 0 + 0x530#64) 0x60 ∗ ptsToUninit (ab 0 + 0x590#64) 0x50 ∗
            ptsToUninit (ab 0 + 0x5e0#64) 0x760 ∗ ptsToUninit (ab 0 + 0xd40#64) 0x50 ∗
            ptsToUninit (ab 0 + 0xd90#64) 0x50 ∗ ptsToUninit (ab 0 + 0xde0#64) 0x40 ∗
            ptsToUninit (ab 0 + 0xe20#64) 0x10 ∗ ptsToUninit (ab 0 + 0xe30#64) 0x230 ∗
            ptsTo (ab 0 + 0x1060#64) .full (errBs.take 16) ∗
            ptsTo (ab 0 + 0x1070#64) .full (errBs.drop 16) ∗
            ptsToUninit (ab 0 + 0x1078#64) 0x1e8 ∗
            ptsToU64 (ab 0 + 0x1260#64) .full vecNoneNicheWord ∗
            ptsTo (ab 0 + 0x1268#64) .full (errBs.take 16) ∗
            ptsTo (ab 0 + 0x1278#64) .full (errBs.drop 16) ∗
            ptsTo (ab 0 + 0x1260#64 + 0x20#64) .full tail56 ∗
            ptsToUninit (ab 0 + 0x12b8#64) 0x908) ⊢ |==> ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530) := by
          have h1060 : (ptsTo (ab 0 + 0x1060#64) .full (errBs.take 16) ∗
              ptsTo (ab 0 + 0x1070#64) .full (errBs.drop 16)) ⊢ |==> ptsToUninit (ab 0 + 0x1060#64) 24 := by
            refine Entails.trans (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 he0_l) (ptsTo_full_to_uninit_len _ _ 8 he1_l)) (bupd_mono ?_)
            rw [ptsToUninit_join2 (ab 0 + 0x1060#64) (ab 0 + 0x1070#64) 16 8 (by fast_bv) (by omega)]; exact Entails.rfl
          have h1260 : (ptsToU64 (ab 0 + 0x1260#64) .full vecNoneNicheWord ∗
              ptsTo (ab 0 + 0x1268#64) .full (errBs.take 16) ∗
              ptsTo (ab 0 + 0x1278#64) .full (errBs.drop 16) ∗
              ptsTo (ab 0 + 0x1260#64 + 0x20#64) .full tail56) ⊢ |==> ptsToUninit (ab 0 + 0x1260#64) 0x58 := by
            refine Entails.trans (bupd_pair (ptsToU64_to_uninit _ _)
              (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 he0_l)
                (bupd_pair (ptsTo_full_to_uninit_len _ _ 8 he1_l)
                  (ptsTo_full_to_uninit_len _ _ 56 htail56)))) (bupd_mono ?_)
            refine Entails.trans (by v5_fast_perm : _ ⊢
              ((ptsToUninit (ab 0 + 0x1260#64) 8 ∗ ptsToUninit (ab 0 + 0x1268#64) 16) ∗
               ptsToUninit (ab 0 + 0x1278#64) 8) ∗ ptsToUninit (ab 0 + 0x1260#64 + 0x20#64) 56) ?_
            rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1268#64) 8 16 (by fast_bv) (by omega),
                ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1278#64) 24 8 (by fast_bv) (by omega),
                ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1260#64 + 0x20#64) 32 56 rfl (by omega)]
            exact Entails.rfl
          refine apply_lhs (by v5_fast_perm) h1060 ?_
          refine bupd_elim_l ?_
          refine apply_lhs (by v5_fast_perm) h1260 ?_
          refine bupd_elim_l (Entails.trans ?_ (bupd_intro _))
          refine Entails.trans (by v5_fast_perm : _ ⊢
            ((((((((((ptsToUninit (ab 0 + 0x530#64) 0x60 ∗ ptsToUninit (ab 0 + 0x590#64) 0x50) ∗
              ptsToUninit (ab 0 + 0x5e0#64) 0x760) ∗ ptsToUninit (ab 0 + 0xd40#64) 0x50) ∗
              ptsToUninit (ab 0 + 0xd90#64) 0x50) ∗ ptsToUninit (ab 0 + 0xde0#64) 0x40) ∗
              ptsToUninit (ab 0 + 0xe20#64) 0x10) ∗ ptsToUninit (ab 0 + 0xe30#64) 0x230) ∗
              ptsToUninit (ab 0 + 0x1060#64) 24) ∗ ptsToUninit (ab 0 + 0x1078#64) 0x1e8) ∗
              ptsToUninit (ab 0 + 0x1260#64) 0x58) ∗ ptsToUninit (ab 0 + 0x12b8#64) 0x908) ?_
          rw [ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x590#64) 0x60 0x50 (by fast_bv) (by omega),
              ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x5e0#64) 0xb0 0x760 (by fast_bv) (by omega),
              ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0xd40#64) 0x810 0x50 (by fast_bv) (by omega),
              ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0xd90#64) 0x860 0x50 (by fast_bv) (by omega),
              ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0xde0#64) 0x8b0 0x40 (by fast_bv) (by omega),
              ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0xe20#64) 0x8f0 0x10 (by fast_bv) (by omega),
              ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0xe30#64) 0x900 0x230 (by fast_bv) (by omega),
              ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x1060#64) 0xb30 24 (by fast_bv) (by omega),
              ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x1078#64) 0xb48 0x1e8 (by fast_bv) (by omega),
              ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x1260#64) 0xd30 0x58 (by fast_bv) (by omega),
              ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x12b8#64) 0xd88 0x908 (by fast_bv) (by omega)]
          exact Entails.rfl
        refine apply_lhs (by v5_fast_perm) hre_all ?_
        conv_rhs =>
          simp only [Val.decodeLE, ProofLib.V4.MemW.bytes, List.drop_zero,
            List.take_of_length_le (le_of_eq he0_l), List.take_of_length_le (le_of_eq he1_l)]
        exact Entails.trans (by v5_fast_perm) (hk67 err errBs hfp herrBs)
      · exfalso; revert hbr; decide
    | ok ch0 =>
      refine Entails.trans (by v5_fast_perm : _ ⊢ ChainResultOwn m.Block (ab 0 + 0x1260#64) .full (.ok ch0) ∗ _) ?_
      dsimp only [ChainResultOwn]
      refine apply_lhs (by v5_fast_perm) (chainOwn_reloc_with_word0 m.Block (ab 0 + 0x1260#64) ch0 (by fast_bv)) ?_
      elim_ex ch0Cap; elim_ex ch0Tail80; elim_ex ch0H; elim_pure ⟨hch0Cap, hch0Tail, hch0Rec⟩
      have hsp_t1 := ptsTo_split2 (ab 0 + 0x1268#64) ch0Tail80 24 56 hch0Tail (by fast_bv)
      have hsp_t2 := ptsTo_split2 (ab 0 + 0x1268#64) (ch0Tail80.take 24) 16 8 (by simp [hch0Tail]) (by fast_bv)
      rw [show ab 0 + 0x1260#64 + 8#64 = ab 0 + 0x1268#64 by fast_bv]
      rw [show ab 0 + 0x1268#64 + 24#64 = ab 0 + 0x1280#64 by fast_bv] at hsp_t1
      rw [show ab 0 + 0x1268#64 + 16#64 = ab 0 + 0x1278#64 by fast_bv] at hsp_t2
      sep_rw [hsp_t1, hsp_t2]
      have ht0_l : ((ch0Tail80.take 24).take 16).length = 16 := by simp [hch0Tail]
      have ht1_l : ((ch0Tail80.take 24).drop 16).length = 8 := by simp [hch0Tail]
      prog_steps 18
      refine wp_if_split (fun hbr => ?_) (fun _ => ?_)
      · exfalso; exact cap_add1_ne_zero (cap := ch0Cap) (by omega) (beq_iff_eq.mp hbr)
      · conv_lhs => rw [v4_w128_rt ht0_l, v4_w64_rt ht1_l]
        have hj_1060 := ptsTo_join2 (ab 0 + 0x1060#64) (ab 0 + 0x1070#64)
          ((ch0Tail80.take 24).take 16) ((ch0Tail80.take 24).drop 16) 16 8
          (by fast_bv) ht0_l ht1_l (by fast_bv)
        rw [List.take_append_drop] at hj_1060
        refine apply_lhs (by v5_fast_perm) (Entails.of_eq hj_1060) ?_
        have h1260_u : (ptsToU64 (ab 0 + 0x1260#64) .full (BitVec.ofNat 64 ch0Cap) ∗
            ptsTo (ab 0 + 0x1268#64) .full ((ch0Tail80.take 24).take 16) ∗
            ptsTo (ab 0 + 0x1278#64) .full ((ch0Tail80.take 24).drop 16)) ⊢ |==> ptsToUninit (ab 0 + 0x1260#64) 0x20 := by
          refine Entails.trans (bupd_pair (ptsToU64_to_uninit _ _)
            (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 ht0_l) (ptsTo_full_to_uninit_len _ _ 8 ht1_l))) (bupd_mono ?_)
          rw [← sepConj_assoc, ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1268#64) 8 16 (by fast_bv) (by omega),
              ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1278#64) 24 8 (by fast_bv) (by omega)]
          exact Entails.rfl
        refine apply_lhs (by v5_fast_perm) h1260_u ?_
        obtain ⟨⟨ch1, hadd1⟩, hep_ne, hpa_add, hsa_add⟩ := hadd_ok ch0 hfp
        have hu5e0 := ptsToUninit_split2 (ab 0 + 0x5e0#64) 8 0x758 (by omega)
        rw [show ab 0 + 0x5e0#64 + 8#64 = ab 0 + 0x5e8#64 by fast_bv] at hu5e0
        sep_rw [hu5e0]
        have hj590 : (ptsToUninit (ab 0 + 0x590#64) 0x50 ∗ ptsToUninit (ab 0 + 0x5e0#64) 8) ⊢
            ptsToUninit (ab 0 + 0x590#64) 0x58 := by
          rw [ptsToUninit_join2 (ab 0 + 0x590#64) (ab 0 + 0x5e0#64) 0x50 8 (by fast_bv) (by omega)]; exact Entails.rfl
        refine apply_lhs (by v5_fast_perm) hj590 ?_
        refine Entails.trans (by v5_fast_perm)
          (b53_shuffle_to_b54 pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
            hab_bnd ch0Cap ch0Tail80 hch0Tail esCap sOut.msg.epoch x27 sretPtr (BitVec.ofNat 64 chCap) _ ?_)
        have hstep1 : match sOut.key with
            | none => ch1 = ch0
            | some es => B.chainAddEpochPhys ch0.links.length ≤ pa ∧ B.chainAddEpochSlots ch0.links.length ≤ sa ∧
                Chain.addEpoch (spqrHkdfWith F) ch0 es = .ok ch1 ∧ 112 * (ch0.links.length + 1) ≤ MAX_MALLOC_REQ := by
          cases hk' : sOut.key <;> simp only [hk'] at hadd1 hpa_add hsa_add ⊢
          · exact hadd1
          · exact ⟨hpa_add, hsa_add, hadd1.1, by have := hadd1.2; omega⟩
        have hbupd54 : (ptsToUninit (ab 0 + 0x590#64) 0x58 ∗
            (|==> ptsToUninit (ab 0 + 0x1260#64) 0x20) ∗
            (|==> ptsToUninit (ab 0 + 0x1060#64) 24) ∗
            (|==> ptsToUninit (ab 0 + 0xd40#64) 0x50) ∗
            (|==> ptsToUninit (ab 0 + 0x1280#64) 56)) ⊢
            |==> (ptsToUninit (ab 0 + 0x590#64) 0x58 ∗ ptsToUninit (ab 0 + 0x1260#64) 0x20 ∗
              (ptsToUninit (ab 0 + 0x1060#64) 24 ∗
               ptsToUninit (ab 0 + 0xd40#64) 0x50 ∗ ptsToUninit (ab 0 + 0x1280#64) 56)) := by
          refine Entails.trans (bupd_pair (bupd_intro _) (bupd_pair Entails.rfl
            (bupd_pair Entails.rfl (bupd_pair Entails.rfl Entails.rfl)))) (bupd_mono (by v5_fast_perm))
        refine apply_lhs (by v5_fast_perm) hbupd54 ?_
        refine Entails.trans (by v5_fast_perm)
          (b54_to_b57_core pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
            hab_al hab_bnd ch0 ch1 ch0Cap ch0Tail80 ch0H hch0Tail hch0Rec sOut.key esCap x27 sOut.msg.epoch
            sretPtr (BitVec.ofNat 64 chCap) hep_ne pa sa
            (match sOut.key with | none => 0 | some _ => B.chainAddEpochPhys ch0.links.length)
            (match sOut.key with | none => 0 | some _ => B.chainAddEpochSlots ch0.links.length)
            rfl rfl hstep1
            (ptsToUninit (ab 0 + 0x1060#64) 24 ∗ ptsToUninit (ab 0 + 0xd40#64) 0x50 ∗ ptsToUninit (ab 0 + 0x1280#64) 56) _ ?_)
        intro pa1 sa1 dropCap dropFlag hpa1 hsa1 hdc hnz1 hdrop_none
        have hre_mid : (ptsToUninit (ab 0 + 0x5e8#64) 0x758 ∗ ptsToUninit (ab 0 + 0xd40#64) 0x50 ∗
            ptsToUninit (ab 0 + 0xd90#64) 0x50 ∗ ptsToUninit (ab 0 + 0xde0#64) 0x50 ∗
            ptsToUninit (ab 0 + 0xe30#64) 0x230 ∗ ptsToUninit (ab 0 + 0x1060#64) 24 ∗
            ptsToUninit (ab 0 + 0x1078#64) 0x1e8 ∗ ptsToUninit (ab 0 + 0x1260#64) 0x20 ∗
            ptsToUninit (ab 0 + 0x1280#64) 56 ∗ ptsToUninit (ab 0 + 0x12b8#64) 0x908) ⊢
            ptsToUninit (ab 0 + 0x590#64 + 0x58#64) (0x1bc0 - (0x590 + 0x58)) := by
          rw [show ab 0 + 0x590#64 + 0x58#64 = ab 0 + 0x5e8#64 by fast_bv]
          refine Entails.trans (by v5_fast_perm : _ ⊢
            ((((((((ptsToUninit (ab 0 + 0x5e8#64) 0x758 ∗ ptsToUninit (ab 0 + 0xd40#64) 0x50) ∗
              ptsToUninit (ab 0 + 0xd90#64) 0x50) ∗ ptsToUninit (ab 0 + 0xde0#64) 0x50) ∗
              ptsToUninit (ab 0 + 0xe30#64) 0x230) ∗ ptsToUninit (ab 0 + 0x1060#64) 24) ∗
              ptsToUninit (ab 0 + 0x1078#64) 0x1e8) ∗ ptsToUninit (ab 0 + 0x1260#64) 0x20) ∗
              ptsToUninit (ab 0 + 0x1280#64) 56) ∗ ptsToUninit (ab 0 + 0x12b8#64) 0x908) ?_
          rw [ptsToUninit_join2 (ab 0 + 0x5e8#64) (ab 0 + 0xd40#64) 0x758 0x50 (by fast_bv) (by omega),
              ptsToUninit_join2 (ab 0 + 0x5e8#64) (ab 0 + 0xd90#64) 0x7a8 0x50 (by fast_bv) (by omega),
              ptsToUninit_join2 (ab 0 + 0x5e8#64) (ab 0 + 0xde0#64) 0x7f8 0x50 (by fast_bv) (by omega),
              ptsToUninit_join2 (ab 0 + 0x5e8#64) (ab 0 + 0xe30#64) 0x848 0x230 (by fast_bv) (by omega),
              ptsToUninit_join2 (ab 0 + 0x5e8#64) (ab 0 + 0x1060#64) 0xa78 24 (by fast_bv) (by omega),
              ptsToUninit_join2 (ab 0 + 0x5e8#64) (ab 0 + 0x1078#64) 0xa90 0x1e8 (by fast_bv) (by omega),
              ptsToUninit_join2 (ab 0 + 0x5e8#64) (ab 0 + 0x1260#64) 0xc78 0x20 (by fast_bv) (by omega),
              ptsToUninit_join2 (ab 0 + 0x5e8#64) (ab 0 + 0x1280#64) 0xc98 56 (by fast_bv) (by omega),
              ptsToUninit_join2 (ab 0 + 0x5e8#64) (ab 0 + 0x12b8#64) 0xcd0 0x908 (by fast_bv) (by omega)]
          exact Entails.rfl
        refine apply_lhs (by v5_fast_perm) hre_mid ?_
        have hadd_pure : match sOut.key with | none => ch1 = ch0 | some es => Chain.addEpoch (spqrHkdfWith F) ch0 es = .ok ch1 := by
          cases hk' : sOut.key <;> simp only [hk'] at hadd1 ⊢
          · exact hadd1
          · exact hadd1.1
        exact Entails.trans (by v5_fast_perm) (hk57 ch0 ch1 pa1 sa1 dropCap dropFlag hfp hadd_pure hpa1 hsa1 hdc hnz1 hdrop_none)

set_option maxHeartbeats 800000 in
/-- Shared `B61 -> B69 / (B62 -> B72/B73 | B63 -> B104/B67 | B64 -> B54 -> B57)`. -/
private theorem b61_from_vn_core
    (hab_al : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64)
    (optVn : Option VersionNegotiationPB) (sOut : V1Send spqrPolyApi (spqrAuthApi F))
    (msgTag esCap x27 sretPtr : BitVec 64) (pa sa : Nat) (R : SepProp)
    (hk69 : optVn = none →
      (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full none ∗
       OptChainPBOwn m.Block (ab 0 + 0x60#64) .full none ∗ ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗
       StatesOwn m.Block (ab 0 + 0x190#64) .full sOut.state ∗
       ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530) ∗ OptEsAt1bc0 m.Block (ab 0) esCap x27 sOut.key ∗
       ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗ MessageOwn (ab 0 + 0x1d70#64) .full sOut.msg ∗
       ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗ m.Heap pa sa ∗ R) ⊢
        spqrWP 69, [.int .w64 sretPtr, .int .w64 esCap, .int .w64 vecNoneNicheWord, .int .w64 x27])
    (hk72 : ∀ vn (dummyTail : List (BitVec 8)), optVn = some vn → Version.v0.toI32.slt vn.minVersion = false →
      dummyTail.length = 72 →
      (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full (some vn) ∗
       OptChainPBOwn m.Block (ab 0 + 0x60#64) .full none ∗ ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗
       StatesOwn m.Block (ab 0 + 0x190#64) .full sOut.state ∗
       ptsToUninit (ab 0 + 0x530#64) (0xd90 - 0x530) ∗ ptsTo (ab 0 + 0xd90#64) .full dummyTail ∗
       ptsToUninit (ab 0 + 0xdd8#64) (0x1bc0 - 0xdd8) ∗ OptEsAt1bc0 m.Block (ab 0) esCap x27 sOut.key ∗
       ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗ MessageOwn (ab 0 + 0x1d70#64) .full sOut.msg ∗
       ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗ m.Heap pa sa ∗ R) ⊢
        spqrWP 72, [.int .w64 sretPtr, .int .w64 esCap, .int .w64 vecNoneNicheWord,
          .int .w64 (ab 0 + 0x1260#64), .int .w64 (statesTagWord sOut.state), .int .w64 msgTag,
          .int .w64 (ab 0 + 0x1060#64), .int .w64 (ab 0 + 0x550#64), .int .w64 sOut.msg.epoch, .int .w64 x27])
    (hk67 : ∀ vn (err : Error) (errBs : List (BitVec 8)) (pa1 sa1 : Nat),
      optVn = some vn → Version.v0.toI32.slt vn.minVersion = true →
      chainFromVersionNegotiation (spqrHkdfWith F) vn = .error err → SpqrErrorBytesMatch errBs err →
      pa - B.chainFromVnPhys ≤ pa1 → sa - B.chainFromVnSlots ≤ sa1 →
      (errPayloadProp err errBs ∗ OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full (some vn) ∗
       OptChainPBOwn m.Block (ab 0 + 0x60#64) .full none ∗ ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗
       StatesOwn m.Block (ab 0 + 0x190#64) .full sOut.state ∗
       (|==> ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530)) ∗ OptEsAt1bc0 m.Block (ab 0) esCap x27 sOut.key ∗
       ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗ MessageOwn (ab 0 + 0x1d70#64) .full sOut.msg ∗
       ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗ m.Heap pa1 sa1 ∗ R) ⊢
        spqrWP 67,
          [.int .w64 sretPtr, .int .w64 esCap, .int .w64 vecNoneNicheWord, .int .w64 x27,
           .int .w64 (word64OfBytesLE (errBs.drop 16) 0),
           .v128 (word128OfBytesLE (errBs.take 16) 0)])
    (hk57 : ∀ vn (ch0 ch1 : Chain) (pa2 sa2 dropCap : Nat) (dropFlag : BitVec 64),
      optVn = some vn → Version.v0.toI32.slt vn.minVersion = true →
      chainFromVersionNegotiation (spqrHkdfWith F) vn = .ok ch0 →
      (match sOut.key with | none => ch1 = ch0 | some es => Chain.addEpoch (spqrHkdfWith F) ch0 es = .ok ch1) →
      pa - B.chainFromVnPhys - (match sOut.key with | none => 0 | some _ => B.chainAddEpochPhys ch0.links.length) ≤ pa2 →
      sa - B.chainFromVnSlots - (match sOut.key with | none => 0 | some _ => B.chainAddEpochSlots ch0.links.length) ≤ sa2 →
      (dropCap = 0 ∨ BitVec.ofNat 64 dropCap = 0xffffffffffffffff#64 ∨ dropCap < 2 ^ 63) →
      (dropFlag.toNat % 2 = 1 → dropCap ≠ 0 → BitVec.ofNat 64 dropCap ≠ 0xffffffffffffffff#64 → x27 ≠ 0#64) →
      (dropFlag.toNat % 2 = 1 → dropCap = 0 ∨ BitVec.ofNat 64 dropCap = 0xffffffffffffffff#64) →
      (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full (some vn) ∗
       OptChainPBOwn m.Block (ab 0 + 0x60#64) .full none ∗ ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗
       StatesOwn m.Block (ab 0 + 0x190#64) .full sOut.state ∗ ptsToUninit (ab 0 + 0x530#64) 0x60 ∗
       ChainOwn m.Block (ab 0 + 0x590#64) .full ch1 ∗
       ptsToUninit (ab 0 + 0x590#64 + 0x58#64) (0x1bc0 - (0x590 + 0x58)) ∗
       (|==> ptsToUninit (ab 0 + 0x1bc0#64) 16) ∗ ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗
       MessageOwn (ab 0 + 0x1d70#64) .full sOut.msg ∗ ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗
       m.Heap pa2 sa2 ∗ R) ⊢
        spqrWP 57,
          [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 dropCap), .int .w64 vecNoneNicheWord,
           .int .w64 (ab 0 + 0x1260#64), .int .w64 dropFlag, .int .w64 (ab 0 + 0x1060#64),
           .int .w64 sOut.msg.epoch, .int .w64 x27])
    (hvn_ok : ∀ vn, optVn = some vn → Version.v0.toI32.slt vn.minVersion = true →
      B.chainFromVnPhys ≤ pa ∧ B.chainFromVnSlots ≤ sa ∧
      ∀ ch0, chainFromVersionNegotiation (spqrHkdfWith F) vn = .ok ch0 →
        (∃ ch1, match sOut.key with
          | none => ch1 = ch0
          | some es => Chain.addEpoch (spqrHkdfWith F) ch0 es = .ok ch1 ∧ (ch0.links.length + 1) * 112 ≤ MAX_MALLOC_REQ) ∧
        sOut.msg.epoch ≠ 0#64 ∧
        B.chainFromVnPhys + (match sOut.key with | none => 0 | some _ => B.chainAddEpochPhys ch0.links.length) ≤ pa ∧
        B.chainFromVnSlots + (match sOut.key with | none => 0 | some _ => B.chainAddEpochSlots ch0.links.length) ≤ sa) :
    (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full optVn ∗
     OptChainPBOwn m.Block (ab 0 + 0x60#64) .full none ∗ ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗
     StatesOwn m.Block (ab 0 + 0x190#64) .full sOut.state ∗
     ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530) ∗ OptEsAt1bc0 m.Block (ab 0) esCap x27 sOut.key ∗
     ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗ MessageOwn (ab 0 + 0x1d70#64) .full sOut.msg ∗
     ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 61, [.int .w64 sretPtr, .int .w64 esCap, .int .w64 vecNoneNicheWord,
        .int .w64 (ab 0 + 0x1260#64), .int .w64 (statesTagWord sOut.state), .int .w64 msgTag,
        .int .w64 (ab 0 + 0x1060#64), .int .w64 (ab 0 + 0x550#64), .int .w64 sOut.msg.epoch, .int .w64 x27] := by
  cases optVn with
  | none =>
    dsimp only [OptVersionNegotiationPBOwn]
    elim_ex vnTail; elim_pure ⟨hvnBd, hvnTail⟩
    prog_steps 6
    refine wp_if_split (fun _ => ?_) (fun hbr => ?_)
    · have hback : (ptsToU64 (ab 0 + 0x30#64) .full vecNoneNicheWord ∗
          ptsTo (ab 0 + 0x30#64 + 8#64) .full vnTail) ⊢ OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full none := by
        unfold OptVersionNegotiationPBOwn; refine Entails.trans ?_ (sepExists_intro _ vnTail)
        exact pure_sepConj_intro_left ⟨hvnBd, hvnTail⟩ Entails.rfl
      refine apply_lhs (by v5_fast_perm) hback ?_
      exact Entails.trans (by v5_fast_perm) (hk69 rfl)
    · exfalso; revert hbr; decide
  | some vn =>
    dsimp only [OptVersionNegotiationPBOwn, VersionNegotiationPBOwn]
    elim_ex padV; elim_pure ⟨hvnBd, hpadV⟩
    sep_rw [spqrByteVecOwn_unfold m.Block (ab 0 + 0x30#64) vn.authKey]
    elim_ex capA; elim_ex ptrA; elim_pure hcA
    have ha58 : ab 0 + 0x30#64 + 0x28#64 = ab 0 + 0x58#64 := by fast_bv
    have hback_vn : (ptsToU64 (ab 0 + 0x30#64) .full (BitVec.ofNat 64 capA) ∗
        ptsToU64 (ab 0 + 0x30#64 + 8#64) .full ptrA ∗
        ptsToU64 (ab 0 + 0x30#64 + 16#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
        (if capA = 0 then emp else ptsTo ptrA .full vn.authKey ∗
          ptsToUninit (ptrA + BitVec.ofNat 64 vn.authKey.length) (capA - vn.authKey.length) ∗ m.Block ptrA capA) ∗
        SpqrSendDefs.OptChainParamsPBOwn (ab 0 + 0x30#64 + 0x18#64) .full vn.chainParams ∗
        ptsToU32 (ab 0 + 0x30#64 + 0x24#64) .full vn.direction ∗
        ptsToU32 (ab 0 + 0x58#64) .full vn.minVersion ∗
        ptsTo (ab 0 + 0x30#64 + 0x2c#64) .full padV) ⊢ VersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full vn := by
      unfold VersionNegotiationPBOwn; rw [ha58]
      sep_rw [pack_spqrByteVecOwn m.Block (ab 0 + 0x30#64) ptrA capA vn.authKey hcA]
      refine Entails.trans ?_ (sepExists_intro _ padV)
      exact pure_sepConj_intro_left ⟨hvnBd, hpadV⟩ (by v5_fast_perm)
    rw [ha58]
    prog_steps 6
    refine wp_if_split (fun hbr => ?_) (fun _ => ?_)
    · exfalso; exact cap_add1_ne_zero hcA.2.2.1 (beq_iff_eq.mp hbr)
    · prog_steps 2
      by_cases hle0 : vn.minVersion.sle 0#32 = true
      · have hud0 := ptsToUninit_split2 (ab 0 + 0x530#64) (0xd90 - 0x530) (0x1bc0 - 0xd90) (by omega)
        have hud1 := ptsToUninit_split2 (ab 0 + 0xd90#64) 72 (0x1bc0 - 0xdd8) (by omega)
        rw [show ab 0 + 0x530#64 + BitVec.ofNat 64 (0xd90 - 0x530) = ab 0 + 0xd90#64 by fast_bv] at hud0
        rw [show ab 0 + 0xd90#64 + 72#64 = ab 0 + 0xdd8#64 by fast_bv] at hud1
        sep_rw [hud0, hud1]
        refine Entails.trans (by v5_fast_perm : _ ⊢ ptsToUninit (ab 0 + 0xd90#64) 72 ∗ _)
          (elim_uninit_wpOps_load fun dummyTail hdummyTail => ?_)
        prog_steps 3
        refine wp_if_split (fun hle => ?_) (fun hle => ?_)
        · have hslt_f : Version.v0.toI32.slt vn.minVersion = false := by
            have h1 : vn.minVersion.sle 0#32 = true := hle
            change (0#32 : BitVec 32).slt vn.minVersion = false
            simp only [BitVec.sle, BitVec.slt, decide_eq_true_eq, decide_eq_false_iff_not] at h1 ⊢; omega
          refine apply_lhs (by v5_fast_perm) hback_vn ?_
          exact Entails.trans (by dsimp only [OptVersionNegotiationPBOwn]; v5_fast_perm) (hk72 vn dummyTail rfl hslt_f hdummyTail)
        · exfalso; exact absurd hle0 (by simp [hle])
      · prog_steps 3
        refine wp_if_split (fun hle => ?_) (fun hle => ?_)
        · exfalso; exact hle0 hle
        · have hslt_t : Version.v0.toI32.slt vn.minVersion = true := by
            have h1 : vn.minVersion.sle 0#32 = false := hle
            change (0#32 : BitVec 32).slt vn.minVersion = true
            simp only [BitVec.sle, BitVec.slt, decide_eq_false_iff_not, decide_eq_true_eq] at h1 ⊢; omega
          refine apply_lhs (by v5_fast_perm) hback_vn ?_
          obtain ⟨hpa_vn, hsa_vn, hvn_ch⟩ := hvn_ok vn rfl hslt_t
          -- Split `0x530..0x1bc0` (`0x1690`): `[0x60, 16, 8, 64, 0x708, 0x50, 0xa0, 0x40, 0x10, 0x430, 0x58, 0x908]`
          have hu0 := ptsToUninit_split2 (ab 0 + 0x530#64) 0x60 0x1630 (by omega)
          have hu1 := ptsToUninit_split2 (ab 0 + 0x590#64) 16 0x1620 (by omega)
          have hu2 := ptsToUninit_split2 (ab 0 + 0x5a0#64) 8 0x1618 (by omega)
          have hu3 := ptsToUninit_split2 (ab 0 + 0x5a8#64) 64 0x15d8 (by omega)
          have hu4 := ptsToUninit_split2 (ab 0 + 0x5e8#64) 0x708 0xed0 (by omega)
          have hu5 := ptsToUninit_split2 (ab 0 + 0xcf0#64) 0x50 0xe80 (by omega)
          have hu6 := ptsToUninit_split2 (ab 0 + 0xd40#64) 0xa0 0xde0 (by omega)
          have hu7 := ptsToUninit_split2 (ab 0 + 0xde0#64) 0x40 0xda0 (by omega)
          have hu8 := ptsToUninit_split2 (ab 0 + 0xe20#64) 0x10 0xd90 (by omega)
          have hu9 := ptsToUninit_split2 (ab 0 + 0xe30#64) 0x430 0x960 (by omega)
          have hu10 := ptsToUninit_split2 (ab 0 + 0x1260#64) 0x58 0x908 (by omega)
          rw [show ab 0 + 0x530#64 + 0x60#64 = ab 0 + 0x590#64 by fast_bv] at hu0
          rw [show ab 0 + 0x590#64 + 16#64 = ab 0 + 0x5a0#64 by fast_bv] at hu1
          rw [show ab 0 + 0x5a0#64 + 8#64 = ab 0 + 0x5a8#64 by fast_bv] at hu2
          rw [show ab 0 + 0x5a8#64 + 64#64 = ab 0 + 0x5e8#64 by fast_bv] at hu3
          rw [show ab 0 + 0x5e8#64 + 0x708#64 = ab 0 + 0xcf0#64 by fast_bv] at hu4
          rw [show ab 0 + 0xcf0#64 + 0x50#64 = ab 0 + 0xd40#64 by fast_bv] at hu5
          rw [show ab 0 + 0xd40#64 + 0xa0#64 = ab 0 + 0xde0#64 by fast_bv] at hu6
          rw [show ab 0 + 0xde0#64 + 0x40#64 = ab 0 + 0xe20#64 by fast_bv] at hu7
          rw [show ab 0 + 0xe20#64 + 0x10#64 = ab 0 + 0xe30#64 by fast_bv] at hu8
          rw [show ab 0 + 0xe30#64 + 0x430#64 = ab 0 + 0x1260#64 by fast_bv] at hu9
          rw [show ab 0 + 0x1260#64 + 0x58#64 = ab 0 + 0x12b8#64 by fast_bv] at hu10
          sep_rw [hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10]
          prog_steps 5
          apply call_sret (xs := [ab 0 + 0x30#64]) (x8 := ab 0 + 0x1260#64)
            (abi := chainFromVnCallSpec F m.Heap m.Block (ab 0 + 0x30#64) (ab 0 + 0x1260#64)
              .full vn pa sa B.chainFromVnPhys B.chainFromVnSlots B.chainFromVnStack)
          · dsimp only [chainFromVnCallSpec, regsOfGpr, listAt]
            exact frame_pure_pre ⟨rfl, rfl, by fast_bv, by fast_bv, by fast_bv, by fast_bv, hpa_vn, hsa_vn⟩ (by v5_fast_perm)
          · dsimp only [cliSpqrSendEnvCtx]
            exact ⟨ab 0 + 0x30#64, ab 0 + 0x1260#64, .full, vn, pa, sa, rfl⟩
          · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map]; rfl
          · dsimp only [chainFromVnCallSpec]
            elim_ex pa1; elim_ex sa1; elim_pure ⟨hpa1, hsa1⟩
            cases hcv : chainFromVersionNegotiation (spqrHkdfWith F) vn with
            | error err =>
              refine Entails.trans (by v5_fast_perm : _ ⊢ ChainResultOwn m.Block (ab 0 + 0x1260#64) .full (.error err) ∗ _) ?_
              dsimp only [ChainResultOwn]
              elim_ex tail56; elim_pure ⟨_, htail56⟩
              refine Entails.trans (by v5_fast_perm : _ ⊢ SpqrErrorOwn (ab 0 + 0x1260#64 + 8#64) .full err ∗ _) ?_
              rw [spqrErrorOwn_eq]
              elim_ex errBs; elim_pure ⟨_, herrBs⟩
              have herrLen : errBs.length = 24 := herrBs.1
              have hsp_e := ptsTo_split2 (ab 0 + 0x1268#64) errBs 16 8 herrLen (by fast_bv)
              rw [show ab 0 + 0x1260#64 + 8#64 = ab 0 + 0x1268#64 by fast_bv]
              rw [show ab 0 + 0x1268#64 + 16#64 = ab 0 + 0x1278#64 by fast_bv] at hsp_e
              sep_rw [hsp_e]
              have he0_l : (errBs.take 16).length = 16 := by simp [herrLen]
              have he1_l : (errBs.drop 16).length = 8 := by simp [herrLen]
              prog_steps 18
              refine wp_if_split (fun _ => ?_) (fun hbr2 => ?_)
              · conv_lhs => rw [v4_w128_rt he0_l, v4_w64_rt he1_l]
                prog_steps 6
                have hre_all : (ptsToUninit (ab 0 + 0x530#64) 0x60 ∗
                    ptsTo (ab 0 + 0x590#64) .full (errBs.take 16) ∗
                    ptsTo (ab 0 + 0x5a0#64) .full (errBs.drop 16) ∗
                    ptsToUninit (ab 0 + 0x5a8#64) 64 ∗ ptsToUninit (ab 0 + 0x5e8#64) 0x708 ∗
                    ptsToUninit (ab 0 + 0xcf0#64) 0x50 ∗ ptsToUninit (ab 0 + 0xd40#64) 0xa0 ∗
                    ptsToUninit (ab 0 + 0xde0#64) 0x40 ∗ ptsToUninit (ab 0 + 0xe20#64) 0x10 ∗
                    ptsToUninit (ab 0 + 0xe30#64) 0x430 ∗
                    ptsToU64 (ab 0 + 0x1260#64) .full vecNoneNicheWord ∗
                    ptsTo (ab 0 + 0x1268#64) .full (errBs.take 16) ∗
                    ptsTo (ab 0 + 0x1278#64) .full (errBs.drop 16) ∗
                    ptsTo (ab 0 + 0x1260#64 + 0x20#64) .full tail56 ∗
                    ptsToUninit (ab 0 + 0x12b8#64) 0x908) ⊢ |==> ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530) := by
                  have h590 : (ptsTo (ab 0 + 0x590#64) .full (errBs.take 16) ∗
                      ptsTo (ab 0 + 0x5a0#64) .full (errBs.drop 16)) ⊢ |==> ptsToUninit (ab 0 + 0x590#64) 24 := by
                    refine Entails.trans (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 he0_l) (ptsTo_full_to_uninit_len _ _ 8 he1_l)) (bupd_mono ?_)
                    rw [ptsToUninit_join2 (ab 0 + 0x590#64) (ab 0 + 0x5a0#64) 16 8 (by fast_bv) (by omega)]; exact Entails.rfl
                  have h1260 : (ptsToU64 (ab 0 + 0x1260#64) .full vecNoneNicheWord ∗
                      ptsTo (ab 0 + 0x1268#64) .full (errBs.take 16) ∗
                      ptsTo (ab 0 + 0x1278#64) .full (errBs.drop 16) ∗
                      ptsTo (ab 0 + 0x1260#64 + 0x20#64) .full tail56) ⊢ |==> ptsToUninit (ab 0 + 0x1260#64) 0x58 := by
                    refine Entails.trans (bupd_pair (ptsToU64_to_uninit _ _)
                      (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 he0_l)
                        (bupd_pair (ptsTo_full_to_uninit_len _ _ 8 he1_l)
                          (ptsTo_full_to_uninit_len _ _ 56 htail56)))) (bupd_mono ?_)
                    refine Entails.trans (by v5_fast_perm : _ ⊢
                      ((ptsToUninit (ab 0 + 0x1260#64) 8 ∗ ptsToUninit (ab 0 + 0x1268#64) 16) ∗
                       ptsToUninit (ab 0 + 0x1278#64) 8) ∗ ptsToUninit (ab 0 + 0x1260#64 + 0x20#64) 56) ?_
                    rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1268#64) 8 16 (by fast_bv) (by omega),
                        ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1278#64) 24 8 (by fast_bv) (by omega),
                        ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1260#64 + 0x20#64) 32 56 rfl (by omega)]
                    exact Entails.rfl
                  refine apply_lhs (by v5_fast_perm) h590 ?_
                  refine bupd_elim_l ?_
                  refine apply_lhs (by v5_fast_perm) h1260 ?_
                  refine bupd_elim_l (Entails.trans ?_ (bupd_intro _))
                  refine Entails.trans (by v5_fast_perm : _ ⊢
                    (((((((((ptsToUninit (ab 0 + 0x530#64) 0x60 ∗ ptsToUninit (ab 0 + 0x590#64) 24) ∗
                      ptsToUninit (ab 0 + 0x5a8#64) 64) ∗ ptsToUninit (ab 0 + 0x5e8#64) 0x708) ∗
                      ptsToUninit (ab 0 + 0xcf0#64) 0x50) ∗ ptsToUninit (ab 0 + 0xd40#64) 0xa0) ∗
                      ptsToUninit (ab 0 + 0xde0#64) 0x40) ∗ ptsToUninit (ab 0 + 0xe20#64) 0x10) ∗
                      ptsToUninit (ab 0 + 0xe30#64) 0x430) ∗ ptsToUninit (ab 0 + 0x1260#64) 0x58) ∗
                      ptsToUninit (ab 0 + 0x12b8#64) 0x908) ?_
                  rw [ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x590#64) 0x60 24 (by fast_bv) (by omega),
                      ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x5a8#64) 0x78 64 (by fast_bv) (by omega),
                      ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x5e8#64) 0xb8 0x708 (by fast_bv) (by omega),
                      ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0xcf0#64) 0x7c0 0x50 (by fast_bv) (by omega),
                      ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0xd40#64) 0x810 0xa0 (by fast_bv) (by omega),
                      ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0xde0#64) 0x8b0 0x40 (by fast_bv) (by omega),
                      ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0xe20#64) 0x8f0 0x10 (by fast_bv) (by omega),
                      ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0xe30#64) 0x900 0x430 (by fast_bv) (by omega),
                      ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x1260#64) 0xd30 0x58 (by fast_bv) (by omega),
                      ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x12b8#64) 0xd88 0x908 (by fast_bv) (by omega)]
                  exact Entails.rfl
                refine apply_lhs (by v5_fast_perm) hre_all ?_
                conv_rhs =>
                  simp only [Val.decodeLE, ProofLib.V4.MemW.bytes, List.drop_zero,
                    List.take_of_length_le (le_of_eq he0_l), List.take_of_length_le (le_of_eq he1_l)]
                refine Entails.trans ?_ (hk67 vn err errBs pa1 sa1 rfl hslt_t hcv herrBs hpa1 hsa1)
                dsimp only [OptVersionNegotiationPBOwn]
                v5_fast_perm
              · exfalso; revert hbr2; decide
            | ok ch0 =>
              refine Entails.trans (by v5_fast_perm : _ ⊢ ChainResultOwn m.Block (ab 0 + 0x1260#64) .full (.ok ch0) ∗ _) ?_
              dsimp only [ChainResultOwn]
              refine apply_lhs (by v5_fast_perm) (chainOwn_reloc_with_word0 m.Block (ab 0 + 0x1260#64) ch0 (by fast_bv)) ?_
              elim_ex ch0Cap; elim_ex ch0Tail80; elim_ex ch0H; elim_pure ⟨hch0Cap, hch0Tail, hch0Rec⟩
              have hsp_t1 := ptsTo_split2 (ab 0 + 0x1268#64) ch0Tail80 24 56 hch0Tail (by fast_bv)
              have hsp_t2 := ptsTo_split2 (ab 0 + 0x1268#64) (ch0Tail80.take 24) 16 8 (by simp [hch0Tail]) (by fast_bv)
              rw [show ab 0 + 0x1260#64 + 8#64 = ab 0 + 0x1268#64 by fast_bv]
              rw [show ab 0 + 0x1268#64 + 24#64 = ab 0 + 0x1280#64 by fast_bv] at hsp_t1
              rw [show ab 0 + 0x1268#64 + 16#64 = ab 0 + 0x1278#64 by fast_bv] at hsp_t2
              sep_rw [hsp_t1, hsp_t2]
              have ht0_l : ((ch0Tail80.take 24).take 16).length = 16 := by simp [hch0Tail]
              have ht1_l : ((ch0Tail80.take 24).drop 16).length = 8 := by simp [hch0Tail]
              prog_steps 18
              refine wp_if_split (fun hbr2 => ?_) (fun _ => ?_)
              · exfalso; exact cap_add1_ne_zero (cap := ch0Cap) (by omega) (beq_iff_eq.mp hbr2)
              · conv_lhs => rw [v4_w128_rt ht0_l, v4_w64_rt ht1_l]
                have hj_590 := ptsTo_join2 (ab 0 + 0x590#64) (ab 0 + 0x5a0#64)
                  ((ch0Tail80.take 24).take 16) ((ch0Tail80.take 24).drop 16) 16 8
                  (by fast_bv) ht0_l ht1_l (by fast_bv)
                rw [List.take_append_drop] at hj_590
                refine apply_lhs (by v5_fast_perm) (Entails.of_eq hj_590) ?_
                have h1260_u : (ptsToU64 (ab 0 + 0x1260#64) .full (BitVec.ofNat 64 ch0Cap) ∗
                    ptsTo (ab 0 + 0x1268#64) .full ((ch0Tail80.take 24).take 16) ∗
                    ptsTo (ab 0 + 0x1278#64) .full ((ch0Tail80.take 24).drop 16)) ⊢ |==> ptsToUninit (ab 0 + 0x1260#64) 0x20 := by
                  refine Entails.trans (bupd_pair (ptsToU64_to_uninit _ _)
                    (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 ht0_l) (ptsTo_full_to_uninit_len _ _ 8 ht1_l))) (bupd_mono ?_)
                  rw [← sepConj_assoc, ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1268#64) 8 16 (by fast_bv) (by omega),
                      ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1278#64) 24 8 (by fast_bv) (by omega)]
                  exact Entails.rfl
                refine apply_lhs (by v5_fast_perm) h1260_u ?_
                obtain ⟨⟨ch1, hadd1⟩, hep_ne, hpa_add, hsa_add⟩ := hvn_ch ch0 hcv
                refine Entails.trans (by v5_fast_perm)
                  (b64_shuffle_to_b54 pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
                    hab_bnd ch0Cap ch0Tail80 hch0Tail esCap sOut.msg.epoch x27 sretPtr vecNoneNicheWord _ ?_)
                have hj590 : ((|==> ptsToUninit (ab 0 + 0x590#64) 24) ∗ ptsToUninit (ab 0 + 0x5a8#64) 64) ⊢
                    |==> ptsToUninit (ab 0 + 0x590#64) 0x58 := by
                  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
                  rw [ptsToUninit_join2 (ab 0 + 0x590#64) (ab 0 + 0x5a8#64) 24 64 (by fast_bv) (by omega)]; exact Entails.rfl
                refine apply_lhs (by v5_fast_perm) hj590 ?_
                have hstep1 : match sOut.key with
                    | none => ch1 = ch0
                    | some es => B.chainAddEpochPhys ch0.links.length ≤ pa1 ∧ B.chainAddEpochSlots ch0.links.length ≤ sa1 ∧
                        Chain.addEpoch (spqrHkdfWith F) ch0 es = .ok ch1 ∧ 112 * (ch0.links.length + 1) ≤ MAX_MALLOC_REQ := by
                  cases hk' : sOut.key <;> simp only [hk'] at hadd1 hpa_add hsa_add ⊢
                  · exact hadd1
                  · exact ⟨by omega, by omega, hadd1.1, by have := hadd1.2; omega⟩
                have hbupd54 : ((|==> ptsToUninit (ab 0 + 0x590#64) 0x58) ∗
                    (|==> ptsToUninit (ab 0 + 0x1260#64) 0x20) ∗
                    (|==> ptsToUninit (ab 0 + 0xcf0#64) 0x50) ∗
                    (|==> ptsToUninit (ab 0 + 0x1280#64) 56)) ⊢
                    |==> (ptsToUninit (ab 0 + 0x590#64) 0x58 ∗ ptsToUninit (ab 0 + 0x1260#64) 0x20 ∗
                      (ptsToUninit (ab 0 + 0xcf0#64) 0x50 ∗ ptsToUninit (ab 0 + 0x1280#64) 56)) := by
                  refine Entails.trans (bupd_pair Entails.rfl
                    (bupd_pair Entails.rfl (bupd_pair Entails.rfl Entails.rfl))) (bupd_mono (by v5_fast_perm))
                refine apply_lhs (by v5_fast_perm) hbupd54 ?_
                refine Entails.trans (by v5_fast_perm)
                  (b54_to_b57_core pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
                    hab_al hab_bnd ch0 ch1 ch0Cap ch0Tail80 ch0H hch0Tail hch0Rec sOut.key esCap x27 sOut.msg.epoch
                    sretPtr vecNoneNicheWord hep_ne pa1 sa1
                    (match sOut.key with | none => 0 | some _ => B.chainAddEpochPhys ch0.links.length)
                    (match sOut.key with | none => 0 | some _ => B.chainAddEpochSlots ch0.links.length)
                    rfl rfl hstep1
                    (ptsToUninit (ab 0 + 0xcf0#64) 0x50 ∗ ptsToUninit (ab 0 + 0x1280#64) 56) _ ?_)
                intro pa2 sa2 dropCap dropFlag hpa2 hsa2 hdc hnz1 hdrop_none
                have hre_mid : (ptsToUninit (ab 0 + 0x5e8#64) 0x708 ∗ ptsToUninit (ab 0 + 0xcf0#64) 0x50 ∗
                    ptsToUninit (ab 0 + 0xd40#64) 0xa0 ∗ ptsToUninit (ab 0 + 0xde0#64) 0x50 ∗
                    ptsToUninit (ab 0 + 0xe30#64) 0x430 ∗ ptsToUninit (ab 0 + 0x1260#64) 0x20 ∗
                    ptsToUninit (ab 0 + 0x1280#64) 56 ∗ ptsToUninit (ab 0 + 0x12b8#64) 0x908) ⊢
                    ptsToUninit (ab 0 + 0x590#64 + 0x58#64) (0x1bc0 - (0x590 + 0x58)) := by
                  rw [show ab 0 + 0x590#64 + 0x58#64 = ab 0 + 0x5e8#64 by fast_bv]
                  refine Entails.trans (by v5_fast_perm : _ ⊢
                    ((((((ptsToUninit (ab 0 + 0x5e8#64) 0x708 ∗ ptsToUninit (ab 0 + 0xcf0#64) 0x50) ∗
                    ptsToUninit (ab 0 + 0xd40#64) 0xa0) ∗ ptsToUninit (ab 0 + 0xde0#64) 0x50) ∗
                    ptsToUninit (ab 0 + 0xe30#64) 0x430) ∗ ptsToUninit (ab 0 + 0x1260#64) 0x20) ∗
                    ptsToUninit (ab 0 + 0x1280#64) 56) ∗ ptsToUninit (ab 0 + 0x12b8#64) 0x908) ?_
                  rw [ptsToUninit_join2 (ab 0 + 0x5e8#64) (ab 0 + 0xcf0#64) 0x708 0x50 (by fast_bv) (by omega),
                      ptsToUninit_join2 (ab 0 + 0x5e8#64) (ab 0 + 0xd40#64) 0x758 0xa0 (by fast_bv) (by omega),
                      ptsToUninit_join2 (ab 0 + 0x5e8#64) (ab 0 + 0xde0#64) 0x7f8 0x50 (by fast_bv) (by omega),
                      ptsToUninit_join2 (ab 0 + 0x5e8#64) (ab 0 + 0xe30#64) 0x848 0x430 (by fast_bv) (by omega),
                      ptsToUninit_join2 (ab 0 + 0x5e8#64) (ab 0 + 0x1260#64) 0xc78 0x20 (by fast_bv) (by omega),
                      ptsToUninit_join2 (ab 0 + 0x5e8#64) (ab 0 + 0x1280#64) 0xc98 56 (by fast_bv) (by omega),
                      ptsToUninit_join2 (ab 0 + 0x5e8#64) (ab 0 + 0x12b8#64) 0xcd0 0x908 (by fast_bv) (by omega)]
                  exact Entails.rfl
                refine apply_lhs (by v5_fast_perm) hre_mid ?_
                have hadd_pure : match sOut.key with | none => ch1 = ch0 | some es => Chain.addEpoch (spqrHkdfWith F) ch0 es = .ok ch1 := by
                  cases hk' : sOut.key <;> simp only [hk'] at hadd1 ⊢
                  · exact hadd1
                  · exact hadd1.1
                refine Entails.trans ?_
                  (hk57 vn ch0 ch1 pa2 sa2 dropCap dropFlag rfl hslt_t hcv hadd_pure (by omega) (by omega) hdc hnz1 hdrop_none)
                dsimp only [OptVersionNegotiationPBOwn]
                v5_fast_perm

/-! ## 3. Top-Level Chain Entry Points (`b51_chain_ok` & `b51_chain_panic`) -/

set_option maxHeartbeats 800000 in
/-- Top-level V5 `B51 -> B103` chain + serialize + encode + drop theorem (terminating ok/err path).
Accepts a `|==>`-wrapped precondition directly so all 11 arms can compose cleanly. -/
theorem b51_chain_ok (dqJt : Dfrac)
    (hab_al : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64)
    (sretPtr : BitVec 64) (_hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x48 ≤ 2 ^ 64)
    (stPb : PqRatchetState) (sOut : V1Send spqrPolyApi (spqrAuthApi F))
    (hbok : BOkTight sOut.state)
    (epoch msgTag esCap x27 : BitVec 64)
    (pa sa encodePhysNeed encodeSlotsNeed : Nat)
    (hpa : sendChainPhysNeed F B encodePhysNeed stPb sOut ≤ pa)
    (hsa : sendChainSlotsNeed F B encodeSlotsNeed stPb sOut ≤ sa)
    (hnp : ∀ p, sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
      sOut.msg sOut.key sOut.state ≠ .error (.panic p))
    (hmax_links : ∀ cPb ch0, stPb.chain = some cPb → Chain.fromPb cPb = .ok ch0 →
      (ch0.links.length + 1) * 112 ≤ MAX_MALLOC_REQ)
    (hst_le : ∀ s : Send, sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
      sOut.msg sOut.key sOut.state = .ok s → s.state.length ≤ 1360000)
    (henc_p : ∀ pb : PqRatchetState, (encodeState pb).length ≤ 1360000 →
      mallocPhysCost (encodeState pb).length ≤ encodePhysNeed)
    (henc_s : ∀ pb : PqRatchetState, (encodeState pb).length ≤ 1360000 →
      mallocSlotsCost (encodeState pb).length ≤ encodeSlotsNeed)
    (R : SepProp)
    (hret : ∀ pa' sa' : Nat,
      pa - sendChainPhysNeed F B encodePhysNeed stPb sOut ≤ pa' →
      sa - sendChainSlotsNeed F B encodeSlotsNeed stPb sOut ≤ sa' →
      (SendResultOwn m.Block sretPtr .full
         (sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb) sOut.msg sOut.key sOut.state) ∗
       ptsToUninit (ab 0) 0x1f20 ∗
       ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗
       m.Heap pa' sa' ∗ R) ⊢ |==> retQ [])
    (hElim : (|==> retQ []) ⊢ retQ []) :
    (|==> (ptsToUninit sretPtr 0x48 ∗ ptsToUninit (ab 0) 0x30 ∗
     OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full stPb.versionNegotiation ∗
     OptChainPBOwn m.Block (ab 0 + 0x60#64) .full stPb.chain ∗
     ptsToUninit (ab 0 + 0xb0#64) (0x550 - 0xb0) ∗ MsgSlotAt0c00 (ab 0) epoch msgTag sOut.msg ∗
     ptsToUninit (ab 0 + 0x576#64) 10 ∗ OptEsSlotAt0c00 m.Block (ab 0) esCap x27 sOut.key ∗
     StatesBodyOwn m.Block (ab 0 + 0x590#64) .full sOut.state ∗
     ptsToUninit (ab 0 + 0x928#64) (0x1f20 - 0x928) ∗
     ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ m.Heap pa sa ∗ R)) ⊢
      spqrWP 51, [.int .w64 sretPtr, .int .w64 esCap, .int .w64 (ab 0 + 0x1260#64),
        .int .w64 (statesTagWord sOut.state), .int .w64 msgTag, .int .w64 (ab 0 + 0x1060#64),
        .int .w64 (ab 0 + 0x550#64), .int .w64 epoch, .int .w64 x27] := by
  have h57_ok : ∀ (ch0 ch1 : Chain) (x23 : BitVec 64) (isNone : Bool)
      (pa1 sa1 dropCap : Nat) (dropFlag : BitVec 64),
      Chain0Reached F stPb ch0 →
      (match sOut.key with | none => ch1 = ch0 | some es => Chain.addEpoch (spqrHkdfWith F) ch0 es = .ok ch1) →
      ((isNone = true → x23 = vecNoneNicheWord) ∧ (isNone = false → x23 + 1#64 ≠ 0#64)) →
      (dropCap = 0 ∨ BitVec.ofNat 64 dropCap = 0xffffffffffffffff#64 ∨ dropCap < 2 ^ 63) →
      (dropFlag.toNat % 2 = 1 → dropCap ≠ 0 → BitVec.ofNat 64 dropCap ≠ 0xffffffffffffffff#64 → x27 ≠ 0#64) →
      (dropFlag.toNat % 2 = 1 → dropCap = 0 ∨ BitVec.ofNat 64 dropCap = 0xffffffffffffffff#64) →
      pa - (match stPb.chain with | some _ => 0 | none => B.chainFromVnPhys) -
        (match sOut.key with | none => 0 | some _ => B.chainAddEpochPhys ch0.links.length) ≤ pa1 →
      sa - (match stPb.chain with | some _ => 0 | none => B.chainFromVnSlots) -
        (match sOut.key with | none => 0 | some _ => B.chainAddEpochSlots ch0.links.length) ≤ sa1 →
      (ptsToUninit sretPtr 0x48 ∗ ptsToUninit (ab 0) 0x30 ∗
       OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full stPb.versionNegotiation ∗
       (if isNone then OptChainPBOwn m.Block (ab 0 + 0x60#64) .full none else ptsToUninit (ab 0 + 0x60#64) 0x50) ∗
       ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗ StatesOwn m.Block (ab 0 + 0x190#64) .full sOut.state ∗
       ptsToUninit (ab 0 + 0x530#64) 0x60 ∗ ChainOwn m.Block (ab 0 + 0x590#64) .full ch1 ∗
       ptsToUninit (ab 0 + 0x590#64 + 0x58#64) (0x1bc0 - (0x590 + 0x58)) ∗
       (|==> ptsToUninit (ab 0 + 0x1bc0#64) 16) ∗ ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗
       MessageOwn (ab 0 + 0x1d70#64) .full sOut.msg ∗ ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗
       ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ m.Heap pa1 sa1 ∗ R) ⊢
        spqrWP 57, [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 dropCap), .int .w64 x23,
          .int .w64 (ab 0 + 0x1260#64), .int .w64 dropFlag, .int .w64 (ab 0 + 0x1060#64),
          .int .w64 sOut.msg.epoch, .int .w64 x27] := by
    intro ch0 ch1 x23 isNone pa1 sa1 dropCap dropFlag hc0 hadd1 hx23 hdc hnz1 hdrop_none hpa1 hsa1
    obtain ⟨hle_p, hle_s⟩ := sendChainCost_ge_step (B := B) (sOut := sOut) (encP := encodePhysNeed) (encS := encodeSlotsNeed) hc0
    have hcost_p : B.chainSendKeyPhys ≤ pa1 := by
      cases hch' : stPb.chain <;> cases hkey' : sOut.key <;> simp only [hch', hkey'] at hle_p hpa1 <;> omega
    have hcost_s : B.chainSendKeySlots ≤ sa1 := by
      cases hch' : stPb.chain <;> cases hkey' : sOut.key <;> simp only [hch', hkey'] at hle_s hsa1 <;> omega
    obtain ⟨_, hsk_cases⟩ := sendKey_step_of_chain1 ⟨ch0, hc0, hadd1⟩ hnp
    have hus1 := ptsToUninit_split2 (ab 0 + 0x5e8#64) 0xc78 0x960 (by omega)
    have hus2 := ptsToUninit_split2 (ab 0 + 0x1260#64) 0x28 0x938 (by omega)
    rw [show ab 0 + 0x590#64 + 0x58#64 = ab 0 + 0x5e8#64 by fast_bv,
        show 0x1bc0 - (0x590 + 0x58) = 0x15d8 from rfl]
    rw [show ab 0 + 0x5e8#64 + 0xc78#64 = ab 0 + 0x1260#64 by fast_bv] at hus1
    rw [show ab 0 + 0x1260#64 + 0x28#64 = ab 0 + 0x1288#64 by fast_bv] at hus2
    sep_rw [hus1, hus2]
    prog_steps 8
    rcases hsk_cases with ⟨err, hsk, hres_eq⟩ | ⟨ch2, idx, keyBs, hsk, hlen_ch2, hres_eq⟩
    · apply call_sret (xs := [ab 0 + 0x590#64, sOut.msg.epoch - 1#64]) (x8 := ab 0 + 0x1260#64)
        (abi := chainSendKeyCallSpec F m.Heap m.Block (ab 0 + 0x590#64) (ab 0 + 0x1260#64)
          ch1 ch1 (sOut.msg.epoch - 1#64) (.error err) pa1 sa1
          B.chainSendKeyPhys B.chainSendKeySlots B.chainSendKeyStack)
      · dsimp only [chainSendKeyCallSpec, regsOfGpr, listAt]
        exact frame_pure_pre ⟨rfl, rfl, rfl, by rw [hsk]; exact ⟨rfl, rfl⟩,
          by fast_bv, by fast_bv, by fast_bv, by fast_bv, hcost_p, hcost_s⟩ (by v5_fast_perm)
      · dsimp only [cliSpqrSendEnvCtx]
        exact Or.inl ⟨ab 0 + 0x590#64, ab 0 + 0x1260#64, ch1, ch1, sOut.msg.epoch - 1#64, .error err, pa1, sa1, rfl⟩
      · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map]; rfl
      · dsimp only [chainSendKeyCallSpec]
        elim_ex pa2; elim_ex sa2; elim_pure ⟨hpa2, hsa2⟩
        refine Entails.trans (by v5_fast_perm : _ ⊢ SendKeyResultOwn m.Block (ab 0 + 0x1260#64) .full (.error err) ∗ _) ?_
        dsimp only [SendKeyResultOwn]; elim_ex tail8; elim_pure ⟨_, htail8⟩
        refine Entails.trans (by v5_fast_perm : _ ⊢ SpqrErrorOwn (ab 0 + 0x1260#64 + 8#64) .full err ∗ _) ?_
        rw [spqrErrorOwn_eq]
        elim_ex errBs; elim_pure ⟨_, herrBs⟩
        have herrLen : errBs.length = 24 := herrBs.1
        have hsp_tag := ptsTo_split2 (ab 0 + 0x1260#64) (leBytes64 1#64) 4 4 (by decide) (by fast_bv)
        have hsp_err := ptsTo_split2 (ab 0 + 0x1268#64) errBs 4 20 herrLen (by fast_bv)
        rw [show ab 0 + 0x1260#64 + 8#64 = ab 0 + 0x1268#64 by fast_bv]
        rw [show ab 0 + 0x1260#64 + 4#64 = ab 0 + 0x1264#64 by fast_bv] at hsp_tag
        rw [show ab 0 + 0x1268#64 + 4#64 = ab 0 + 0x126c#64 by fast_bv] at hsp_err
        conv_lhs => simp only [ptsToU64]
        sep_rw [hsp_tag, hsp_err]
        have hle_t : ((leBytes64 1#64).take 4).length = 4 := by decide
        have hle_e : (errBs.take 4).length = 4 := by simp [herrLen]
        prog_steps 11
        refine wp_if_split (fun hbit0 => ?_) (fun _ => ?_)
        · exfalso
          simp only [Val.decodeLE, ProofLib.V4.W.bits, ↓reduceDIte,
            leBytes64, word32OfBytesLE] at hbit0
          revert hbit0; decide
        · have h1260_12 : (ptsTo (ab 0 + 0x1260#64) .full ((leBytes64 1#64).take 4) ∗
              ptsTo (ab 0 + 0x1264#64) .full ((leBytes64 1#64).drop 4) ∗
              ptsTo (ab 0 + 0x1268#64) .full (errBs.take 4)) ⊢ |==> ptsToUninit (ab 0 + 0x1260#64) 12 := by
            refine Entails.trans (bupd_pair (ptsTo_full_to_uninit_len _ _ 4 hle_t)
              (bupd_pair (ptsTo_full_to_uninit_len _ _ 4 (by decide)) (ptsTo_full_to_uninit_len _ _ 4 hle_e))) (bupd_mono ?_)
            rw [← sepConj_assoc, ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1264#64) 4 4 (by fast_bv) (by omega),
                ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1268#64) 8 4 (by fast_bv) (by omega)]
            exact Entails.rfl
          refine apply_lhs (by v5_fast_perm) h1260_12 ?_
          refine apply_lhs (by v5_fast_perm) (ptsTo_full_to_uninit_len (ab 0 + 0x1260#64 + 0x20#64) tail8 8 htail8) ?_
          conv_rhs =>
            simp only [Val.decodeLE, ProofLib.V4.MemW.bytes, ProofLib.V4.W.bits, ↓reduceDIte,
              List.drop_zero, List.take_of_length_le (le_of_eq hle_e)]
          refine Entails.trans (by v5_fast_perm)
            (b58_send_key_err_to_b100 pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
              hab_bnd sretPtr hsret_bnd err errBs herrBs ch1 sOut.state stPb.versionNegotiation x23 pa2 sa2 _ ?_)
          refine apply_lhs (by v5_fast_perm) (messageOwn_to_uninit (ab 0 + 0x1d70#64) sOut.msg) ?_
          refine Entails.trans (by v5_fast_perm)
            (b100_finish_chain pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ x23 isNone pa2 sa2 _ hx23 hElim ?_)
          refine Entails.trans (by v5_fast_perm : _ ⊢ (|==> ptsToUninit (ab 0 + 0x30#64) 0x30) ∗ _) (bupd_elim_l ?_)
          refine Entails.trans (by v5_fast_perm : _ ⊢ (|==> ptsToUninit (ab 0 + 0x590#64) 0x58) ∗ _) (bupd_elim_l ?_)
          refine Entails.trans (by v5_fast_perm : _ ⊢ (|==> ptsToUninit (ab 0 + 0x1260#64) 12) ∗ _) (bupd_elim_l ?_)
          refine Entails.trans (by v5_fast_perm : _ ⊢ (|==> ptsToUninit (ab 0 + 0x126c#64) 20) ∗ _) (bupd_elim_l ?_)
          refine Entails.trans (by v5_fast_perm : _ ⊢ (|==> ptsToUninit (ab 0 + 0x1260#64 + 0x20#64) 8) ∗ _) (bupd_elim_l ?_)
          refine Entails.trans (by v5_fast_perm : _ ⊢ (|==> ptsToUninit (ab 0 + 0x1bc0#64) 16) ∗ _) (bupd_elim_l ?_)
          refine Entails.trans (by v5_fast_perm : _ ⊢ (|==> ptsToUninit (ab 0 + 0x1d70#64) 48) ∗ _) (bupd_elim_l ?_)
          have hre_530 : (ptsToUninit (ab 0 + 0x530#64) 0x60 ∗ ptsToUninit (ab 0 + 0x590#64) 0x58 ∗
              ptsToUninit (ab 0 + 0x5e8#64) 0xc78 ∗ ptsToUninit (ab 0 + 0x1260#64) 12 ∗
              ptsToUninit (ab 0 + 0x126c#64) 20 ∗ ptsToUninit (ab 0 + 0x1260#64 + 0x20#64) 8 ∗
              ptsToUninit (ab 0 + 0x1288#64) 0x938) ⊢ ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530) := by
            refine Entails.trans (by v5_fast_perm : _ ⊢
              (((((ptsToUninit (ab 0 + 0x530#64) 0x60 ∗ ptsToUninit (ab 0 + 0x590#64) 0x58) ∗
                ptsToUninit (ab 0 + 0x5e8#64) 0xc78) ∗ ptsToUninit (ab 0 + 0x1260#64) 12) ∗
                ptsToUninit (ab 0 + 0x126c#64) 20) ∗ ptsToUninit (ab 0 + 0x1260#64 + 0x20#64) 8) ∗
                ptsToUninit (ab 0 + 0x1288#64) 0x938) ?_
            rw [ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x590#64) 0x60 0x58 (by fast_bv) (by omega),
                ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x5e8#64) 0xb8 0xc78 (by fast_bv) (by omega),
                ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x1260#64) 0xd30 12 (by fast_bv) (by omega),
                ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x126c#64) 0xd3c 20 (by fast_bv) (by omega),
                ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x1260#64 + 0x20#64) 0xd50 8 (by fast_bv) (by omega),
                ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x1288#64) 0xd58 0x938 (by fast_bv) (by omega)]
            exact Entails.rfl
          refine apply_lhs (by v5_fast_perm) hre_530 ?_
          have hret0 := hret pa2 sa2
            (by cases hch' : stPb.chain <;> cases hkey' : sOut.key <;> simp only [hch', hkey'] at hle_p hpa1 <;> omega)
            (by cases hch' : stPb.chain <;> cases hkey' : sOut.key <;> simp only [hch', hkey'] at hle_s hsa1 <;> omega)
          rw [hres_eq] at hret0
          exact Entails.trans (by v5_fast_perm) (finish_b100_ret (ab0 := ab 0) (Entails.trans (by v5_fast_perm) hret0))
    · apply call_sret (xs := [ab 0 + 0x590#64, sOut.msg.epoch - 1#64]) (x8 := ab 0 + 0x1260#64)
        (abi := chainSendKeyCallSpec F m.Heap m.Block (ab 0 + 0x590#64) (ab 0 + 0x1260#64)
          ch1 ch2 (sOut.msg.epoch - 1#64) (.ok (idx, keyBs)) pa1 sa1
          B.chainSendKeyPhys B.chainSendKeySlots B.chainSendKeyStack)
      · dsimp only [chainSendKeyCallSpec, regsOfGpr, listAt]
        exact frame_pure_pre ⟨rfl, rfl, rfl, by rw [hsk]; exact ⟨rfl, rfl⟩,
          by fast_bv, by fast_bv, by fast_bv, by fast_bv, hcost_p, hcost_s⟩ (by v5_fast_perm)
      · dsimp only [cliSpqrSendEnvCtx]
        exact Or.inl ⟨ab 0 + 0x590#64, ab 0 + 0x1260#64, ch1, ch2, sOut.msg.epoch - 1#64, .ok (idx, keyBs), pa1, sa1, rfl⟩
      · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map]; rfl
      · dsimp only [chainSendKeyCallSpec]
        elim_ex pa2; elim_ex sa2; elim_pure ⟨hpa2, hsa2⟩
        refine Entails.trans (by v5_fast_perm : _ ⊢ SendKeyResultOwn m.Block (ab 0 + 0x1260#64) .full (.ok (idx, keyBs)) ∗ _) ?_
        dsimp only [SendKeyResultOwn]; elim_ex pad4; elim_pure ⟨_, hpad4⟩
        have hsp_tag := ptsTo_split2 (ab 0 + 0x1260#64) (leBytes64 0#64) 4 4 (by decide) (by fast_bv)
        rw [show ab 0 + 0x1260#64 + 4#64 = ab 0 + 0x1264#64 by fast_bv] at hsp_tag
        rw [show ab 0 + 0x1260#64 + 8#64 = ab 0 + 0x1268#64 by fast_bv]
        change (ptsTo (ab 0 + 0x1260#64) .full (leBytes64 0#64) ∗ _) ⊢ _
        sep_rw [hsp_tag]
        have hle_t : ((leBytes64 0#64).take 4).length = 4 := by decide
        prog_steps 11
        refine wp_if_split (fun _ => ?_) (fun hbit0 => ?_)
        · have h1260_16 : (ptsTo (ab 0 + 0x1260#64) .full ((leBytes64 0#64).take 4) ∗
              ptsTo (ab 0 + 0x1264#64) .full ((leBytes64 0#64).drop 4) ∗
              ptsToU32 (ab 0 + 0x1268#64) .full idx ∗
              ptsTo (ab 0 + 0x1260#64 + 0x0c#64) .full pad4) ⊢ |==> ptsToUninit (ab 0 + 0x1260#64) 16 := by
            refine Entails.trans (bupd_pair (ptsTo_full_to_uninit_len _ _ 4 hle_t)
              (bupd_pair (ptsTo_full_to_uninit_len _ _ 4 (by decide))
                (bupd_pair (ptsTo_full_to_uninit_len _ _ 4 (by simp [leBytes32]))
                  (ptsTo_full_to_uninit_len _ _ 4 hpad4)))) (bupd_mono ?_)
            refine Entails.trans (by v5_fast_perm : _ ⊢
              ((ptsToUninit (ab 0 + 0x1260#64) 4 ∗ ptsToUninit (ab 0 + 0x1264#64) 4) ∗
               ptsToUninit (ab 0 + 0x1268#64) 4) ∗ ptsToUninit (ab 0 + 0x1260#64 + 0x0c#64) 4) ?_
            rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1264#64) 4 4 (by fast_bv) (by omega),
                ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1268#64) 8 4 (by fast_bv) (by omega),
                ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1260#64 + 0x0c#64) 12 4 rfl (by omega)]
            exact Entails.rfl
          refine apply_lhs (by v5_fast_perm) h1260_16 ?_
          -- Split `ab 0` (0x30): `[4, 4, 0x28]`
          have hu_0a := ptsToUninit_split2 (ab 0) 4 0x2c (by omega)
          have hu_0b := ptsToUninit_split2 (ab 0 + 4#64) 4 0x28 (by omega)
          rw [show ab 0 + 4#64 + 4#64 = ab 0 + 0x08#64 by fast_bv] at hu_0b
          -- Split `ab 0 + 0x5e8` (`0xc78`): `[0x88, 0x720, 72, 0x218, 24, 0x58, 0x50, 0x1b0]`
          have hu_m0 := ptsToUninit_split2 (ab 0 + 0x5e8#64) 0x88 0xbf0 (by omega)
          have hu_m1 := ptsToUninit_split2 (ab 0 + 0x670#64) 0x720 0x4d0 (by omega)
          have hu_m2 := ptsToUninit_split2 (ab 0 + 0xd90#64) 72 0x488 (by omega)
          have hu_m3 := ptsToUninit_split2 (ab 0 + 0xdd8#64) 0x218 0x270 (by omega)
          have hu_m4 := ptsToUninit_split2 (ab 0 + 0xff0#64) 24 0x258 (by omega)
          have hu_m5 := ptsToUninit_split2 (ab 0 + 0x1008#64) 0x58 0x200 (by omega)
          have hu_m6 := ptsToUninit_split2 (ab 0 + 0x1060#64) 0x50 0x1b0 (by omega)
          rw [show ab 0 + 0x5e8#64 + 0x88#64 = ab 0 + 0x670#64 by fast_bv] at hu_m0
          rw [show ab 0 + 0x670#64 + 0x720#64 = ab 0 + 0xd90#64 by fast_bv] at hu_m1
          rw [show ab 0 + 0xd90#64 + 72#64 = ab 0 + 0xdd8#64 by fast_bv] at hu_m2
          rw [show ab 0 + 0xdd8#64 + 0x218#64 = ab 0 + 0xff0#64 by fast_bv] at hu_m3
          rw [show ab 0 + 0xff0#64 + 24#64 = ab 0 + 0x1008#64 by fast_bv] at hu_m4
          rw [show ab 0 + 0x1008#64 + 0x58#64 = ab 0 + 0x1060#64 by fast_bv] at hu_m5
          rw [show ab 0 + 0x1060#64 + 0x50#64 = ab 0 + 0x10b0#64 by fast_bv] at hu_m6
          -- Split `ab 0 + 0x1288` (`0x938`): `[0x378, 0x5c0]`
          have hu_hi := ptsToUninit_split2 (ab 0 + 0x1288#64) 0x378 0x5c0 (by omega)
          rw [show ab 0 + 0x1288#64 + 0x378#64 = ab 0 + 0x1600#64 by fast_bv] at hu_hi
          -- Split `ab 0 + 0x1bd0` (`0x1a0`): `[0x10, 0x10, 0x180]`
          have hu_bd0 := ptsToUninit_split2 (ab 0 + 0x1bd0#64) 0x10 0x190 (by omega)
          have hu_bd1 := ptsToUninit_split2 (ab 0 + 0x1be0#64) 0x10 0x180 (by omega)
          rw [show ab 0 + 0x1bd0#64 + 0x10#64 = ab 0 + 0x1be0#64 by fast_bv] at hu_bd0
          rw [show ab 0 + 0x1be0#64 + 0x10#64 = ab 0 + 0x1bf0#64 by fast_bv] at hu_bd1
          sep_rw [hu_0a, hu_0b, hu_m0, hu_m1, hu_m2, hu_m3, hu_m4, hu_m5, hu_m6, hu_hi, hu_bd0, hu_bd1]
          rw [show ab 0 + 0x1260#64 + 0x10#64 = ab 0 + 0x1270#64 by fast_bv]
          have hch1_len : ch1.links.length ≤ ch0.links.length + 1 := by
            cases hkey : sOut.key with
            | none => simp only [hkey] at hadd1; rw [hadd1]; omega
            | some es =>
              simp only [hkey] at hadd1
              obtain ⟨ch1', hadd', hlen'⟩ := addEpoch_ok_of_chain0 hc0 hkey hnp
              rw [hadd1] at hadd'; injection hadd' with hEq; rw [hEq]; omega
          have hch2_mal : 112 * ch2.links.length ≤ MAX_MALLOC_REQ := by
            rcases hc0 with ⟨cPb, hch, hfp⟩ | ⟨_, vn, _, _, hcv⟩
            · have := hmax_links cPb ch0 hch hfp; omega
            · have := chainFromVn_links_len hcv; unfold MAX_MALLOC_REQ; omega
          have hpb_len : (encodeState { inner := some (.v1 sOut.state.into_pb), versionNegotiation := stPb.versionNegotiation, chain := some ch2.intoPb }).length ≤ 1360000 :=
            hst_le _ hres_eq
          have hfit : (encodeState { inner := some (.v1 sOut.state.into_pb), versionNegotiation := stPb.versionNegotiation, chain := some ch2.intoPb }).length ≤ MAX_MALLOC_REQ := by
            unfold MAX_MALLOC_REQ; omega
          have hle_full :
              (match stPb.chain with | some _ => 0 | none => B.chainFromVnPhys) +
                (match sOut.key with | none => 0 | some _ => B.chainAddEpochPhys ch0.links.length) +
                B.chainSendKeyPhys +
                (optAllocPhysCost (112 * ch2.links.length) + B.msgSerializePhys + B.statesIntoPbPhys + encodePhysNeed) ≤
                sendChainPhysNeed F B encodePhysNeed stPb sOut ∧
              (match stPb.chain with | some _ => 0 | none => B.chainFromVnSlots) +
                (match sOut.key with | none => 0 | some _ => B.chainAddEpochSlots ch0.links.length) +
                B.chainSendKeySlots +
                (optAllocSlotsCost (112 * ch2.links.length) + B.msgSerializeSlots + B.statesIntoPbSlots + encodeSlotsNeed) ≤
                sendChainSlotsNeed F B encodeSlotsNeed stPb sOut := by
            constructor <;>
            · have hsc : ∀ (addF : Nat → Nat) (sk : Nat) (allocF : Nat → Nat) (tail : Nat),
                  sendAfterChain0Cost F addF sk allocF tail sOut ch0 =
                  (match sOut.key with | none => 0 | some _ => addF ch0.links.length) + sk +
                  (allocF (112 * ch2.links.length) + tail) := by
                intro addF sk allocF tail; unfold sendAfterChain0Cost
                cases hkey : sOut.key <;> simp only [hkey] at hadd1 ⊢
                · rw [← hadd1, hsk]
                · rw [hadd1]; dsimp only [Except.toOption]; rw [hsk]
              rcases hc0 with ⟨cPb, hch, hfp⟩ | ⟨hch, vn, hvn, hgt, hcv⟩
              · cases hkey' : sOut.key <;>
                  simp only [sendChainPhysNeed, sendChainSlotsNeed, hch, hfp, hsc, hkey', Nat.zero_add, Nat.add_zero, Nat.add_assoc] <;>
                  exact Nat.le_refl _
              · cases hkey' : sOut.key <;>
                  simp only [sendChainPhysNeed, sendChainSlotsNeed, hch, hvn, hgt, ↓reduceIte, hcv, hsc, hkey', Nat.zero_add, Nat.add_zero, Nat.add_assoc] <;>
                  exact Nat.le_refl _
          have hif_emp : (if dropFlag.toNat % 2 = 1 ∧ dropCap ≠ 0 ∧ BitVec.ofNat 64 dropCap ≠ 0xffffffffffffffff#64
              then ptsToUninit x27 dropCap ∗ m.Block x27 dropCap else emp) = emp := by
            split_ifs with h
            · exfalso; rcases hdrop_none h.1 with h0 | hff; exact h.2.1 h0; exact h.2.2 hff
            · rfl
          have h590_58 : ab 0 + 0x590#64 + 0x58#64 = ab 0 + 0x5e8#64 := by fast_bv
          refine Entails.trans (by rw [hif_emp, h590_58]; v5_fast_perm)
            (b65_into_pb_to_b74 pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
              dqJt hab_al hab_bnd sretPtr hsret_bnd sOut.msg idx keyBs ch2 hch2_mal sOut.state hbok
              stPb.versionNegotiation dropCap x27 dropFlag x23 hdc hnz1 encodePhysNeed encodeSlotsNeed pa2 sa2
              { inner := some (.v1 sOut.state.into_pb), versionNegotiation := stPb.versionNegotiation, chain := some ch2.intoPb }
              rfl hfit (henc_p _ hpb_len) (henc_s _ hpb_len)
              (by cases hch' : stPb.chain <;> cases hkey' : sOut.key <;> simp only [hch', hkey'] at hle_full hpa1 <;> omega)
              (by cases hch' : stPb.chain <;> cases hkey' : sOut.key <;> simp only [hch', hkey'] at hle_full hsa1 <;> omega) _ ?_)
          intro pa3 sa3 hpa3 hsa3
          refine apply_lhs (by v5_fast_perm) (messageOwn_to_uninit (ab 0 + 0x1d70#64) sOut.msg) ?_
          refine Entails.trans (by v5_fast_perm)
            (b100_finish_chain pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ x23 isNone pa3 sa3 _ hx23 hElim ?_)
          refine Entails.trans (by v5_fast_perm : _ ⊢ (|==> (ptsToUninit (ab 0 + 0x08#64) 0x28 ∗ ptsToUninit (ab 0 + 0x590#64) 0xe0 ∗
            ptsToUninit (ab 0 + 0xff0#64) 24 ∗ ptsToUninit (ab 0 + 0x1060#64) 0x50 ∗
            ptsToUninit (ab 0 + 0x1260#64) 0x3a0 ∗ ptsToUninit (ab 0 + 0x1be0#64) 0x10)) ∗ _) (bupd_elim_l ?_)
          refine Entails.trans (by v5_fast_perm : _ ⊢ (|==> ptsToUninit (ab 0 + 0x1bc0#64) 16) ∗ _) (bupd_elim_l ?_)
          refine Entails.trans (by v5_fast_perm : _ ⊢ (|==> ptsToUninit (ab 0 + 0x1d70#64) 48) ∗ _) (bupd_elim_l ?_)
          have hre_0 : (ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 4#64) 4 ∗ ptsToUninit (ab 0 + 0x08#64) 0x28) ⊢
              ptsToUninit (ab 0) 0x30 := by
            rw [← sepConj_assoc, ptsToUninit_join2 (ab 0) (ab 0 + 4#64) 4 4 rfl (by omega),
                ptsToUninit_join2 (ab 0) (ab 0 + 0x08#64) 8 0x28 (by fast_bv) (by omega)]
            exact Entails.rfl
          have hre_530 : (ptsToUninit (ab 0 + 0x530#64) 0x60 ∗ ptsToUninit (ab 0 + 0x590#64) 0xe0 ∗
              ptsToUninit (ab 0 + 0x670#64) 0x720 ∗ ptsToUninit (ab 0 + 0xd90#64) 72 ∗
              ptsToUninit (ab 0 + 0xdd8#64) 0x218 ∗ ptsToUninit (ab 0 + 0xff0#64) 24 ∗
              ptsToUninit (ab 0 + 0x1008#64) 0x58 ∗ ptsToUninit (ab 0 + 0x1060#64) 0x50 ∗
              ptsToUninit (ab 0 + 0x10b0#64) 0x1b0 ∗ ptsToUninit (ab 0 + 0x1260#64) 0x3a0 ∗
              ptsToUninit (ab 0 + 0x1600#64) 0x5c0) ⊢ ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530) := by
            refine Entails.trans (by v5_fast_perm : _ ⊢
              (((((((((ptsToUninit (ab 0 + 0x530#64) 0x60 ∗ ptsToUninit (ab 0 + 0x590#64) 0xe0) ∗
                ptsToUninit (ab 0 + 0x670#64) 0x720) ∗ ptsToUninit (ab 0 + 0xd90#64) 72) ∗
                ptsToUninit (ab 0 + 0xdd8#64) 0x218) ∗ ptsToUninit (ab 0 + 0xff0#64) 24) ∗
                ptsToUninit (ab 0 + 0x1008#64) 0x58) ∗ ptsToUninit (ab 0 + 0x1060#64) 0x50) ∗
                ptsToUninit (ab 0 + 0x10b0#64) 0x1b0) ∗ ptsToUninit (ab 0 + 0x1260#64) 0x3a0) ∗
                ptsToUninit (ab 0 + 0x1600#64) 0x5c0) ?_
            rw [ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x590#64) 0x60 0xe0 (by fast_bv) (by omega),
                ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x670#64) 0x140 0x720 (by fast_bv) (by omega),
                ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0xd90#64) 0x860 72 (by fast_bv) (by omega),
                ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0xdd8#64) 0x8a8 0x218 (by fast_bv) (by omega),
                ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0xff0#64) 0xac0 24 (by fast_bv) (by omega),
                ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x1008#64) 0xad8 0x58 (by fast_bv) (by omega),
                ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x1060#64) 0xb30 0x50 (by fast_bv) (by omega),
                ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x10b0#64) 0xb80 0x1b0 (by fast_bv) (by omega),
                ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x1260#64) 0xd30 0x3a0 (by fast_bv) (by omega),
                ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x1600#64) 0x10d0 0x5c0 (by fast_bv) (by omega)]
            exact Entails.rfl
          have hre_bd0 : (ptsToUninit (ab 0 + 0x1bd0#64) 0x10 ∗ ptsToUninit (ab 0 + 0x1be0#64) 0x10 ∗
              ptsToUninit (ab 0 + 0x1bf0#64) 0x180) ⊢ ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) := by
            rw [← sepConj_assoc, ptsToUninit_join2 (ab 0 + 0x1bd0#64) (ab 0 + 0x1be0#64) 0x10 0x10 (by fast_bv) (by omega),
                ptsToUninit_join2 (ab 0 + 0x1bd0#64) (ab 0 + 0x1bf0#64) 0x20 0x180 (by fast_bv) (by omega)]
            exact Entails.rfl
          refine apply_lhs (by v5_fast_perm) hre_0 ?_
          refine apply_lhs (by v5_fast_perm) hre_530 ?_
          refine apply_lhs (by v5_fast_perm) hre_bd0 ?_
          have hret0 := hret pa3 sa3
            (by cases hch' : stPb.chain <;> cases hkey' : sOut.key <;> simp only [hch', hkey'] at hle_full hpa1 <;> omega)
            (by cases hch' : stPb.chain <;> cases hkey' : sOut.key <;> simp only [hch', hkey'] at hle_full hsa1 <;> omega)
          rw [hres_eq] at hret0
          exact Entails.trans (by v5_fast_perm) (finish_b100_ret (ab0 := ab 0) (Entails.trans (by v5_fast_perm) hret0))
        · exfalso; simp [Val.decodeLE, leBytes64, word32OfBytesLE] at hbit0
  refine Entails.trans (bupd_mono (by v5_fast_perm))
    (b51_dispatch_core pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
      hab_al hab_bnd stPb sOut epoch msgTag esCap x27 sretPtr _ ?_ ?_)
  · intro hch_none
    refine Entails.trans (by v5_fast_perm)
      (b61_from_vn_core pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
        hab_al hab_bnd stPb.versionNegotiation sOut msgTag esCap x27 sretPtr pa sa _ ?_ ?_ ?_ ?_ ?_)
    · intro hvn_none
      have hres_eq := sendAfterStates_missing_chain_vn (F := F) (K := K) (sOut := sOut) hch_none hvn_none
      refine apply_lhs (by v5_fast_perm) (drop_es_1bc0 m.Block (ab 0) esCap x27 sOut.key) ?_
      refine apply_lhs (by v5_fast_perm) (messageOwn_to_uninit (ab 0 + 0x1d70#64) sOut.msg) ?_
      refine Entails.trans (by cases sOut.key <;> (dsimp only; v5_fast_perm))
        (b69_chain_not_avail_to_b100 pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
          sretPtr hsret_bnd sOut.state sOut.key esCap x27 vecNoneNicheWord none pa sa
          (ptsToUninit (ab 0) 0x30 ∗ OptChainPBOwn m.Block (ab 0 + 0x60#64) .full none ∗
           ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗ ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530) ∗
           (|==> ptsToUninit (ab 0 + 0x1bc0#64) 16) ∗ ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗
           (|==> ptsToUninit (ab 0 + 0x1d70#64) 48) ∗ ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗
           ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) ?_)
      refine Entails.trans (by simp only [↓reduceIte]; v5_fast_perm)
        (b100_finish_chain pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
          vecNoneNicheWord true pa sa _ ⟨fun _ => rfl, fun h => by cases h⟩ hElim ?_)
      refine Entails.trans (by v5_fast_perm : _ ⊢ (|==> ptsToUninit (ab 0 + 0x30#64) 0x30) ∗ _) (bupd_elim_l ?_)
      refine Entails.trans (by v5_fast_perm : _ ⊢ (|==> ptsToUninit (ab 0 + 0x1bc0#64) 16) ∗ _) (bupd_elim_l ?_)
      refine Entails.trans (by v5_fast_perm : _ ⊢ (|==> ptsToUninit (ab 0 + 0x1d70#64) 48) ∗ _) (bupd_elim_l ?_)
      have hret0 := hret pa sa (by omega) (by omega); rw [hres_eq] at hret0
      exact Entails.trans (by v5_fast_perm) (finish_b100_ret (ab0 := ab 0) (Entails.trans (by v5_fast_perm) hret0))
    · intro vn dummyTail hvn_some hle hdummyTail
      obtain ⟨hkey_none, hres_eq⟩ := sendAfterStates_vn_le_zero (F := F) (K := K) hch_none hvn_some hle hnp
      rw [hkey_none]
      refine Entails.trans (by v5_fast_perm : _ ⊢ OptEsAt1bc0 m.Block (ab 0) esCap x27 none ∗ _) ?_
      unfold OptEsAt1bc0; dsimp only; elim_pure hesCap; subst hesCap
      prog_steps 5
      refine wp_if_split (fun hbr72 => ?_) (fun _ => ?_)
      · exfalso; revert hbr72; decide
      · -- Split `ab 0` (0x30): `[4, 4, 8, 24, 8]`
        have hu_0a := ptsToUninit_split2 (ab 0) 4 0x2c (by omega)
        have hu_0b := ptsToUninit_split2 (ab 0 + 4#64) 4 0x28 (by omega)
        have hu_0c := ptsToUninit_split2 (ab 0 + 0x08#64) 8 0x20 (by omega)
        have hu_0d := ptsToUninit_split2 (ab 0 + 0x10#64) 0x18 8 (by omega)
        rw [show ab 0 + 4#64 + 4#64 = ab 0 + 0x08#64 by fast_bv] at hu_0b
        rw [show ab 0 + 0x08#64 + 8#64 = ab 0 + 0x10#64 by fast_bv] at hu_0c
        rw [show ab 0 + 0x10#64 + 0x18#64 = ab 0 + 0x28#64 by fast_bv] at hu_0d
        -- Split `ab 0 + 0x530` (`0x860`): `[0x60, 0xe0, 0x720]`
        have hu_50 := ptsToUninit_split2 (ab 0 + 0x530#64) 0x60 0x800 (by omega)
        have hu_51 := ptsToUninit_split2 (ab 0 + 0x590#64) 0xe0 0x720 (by omega)
        rw [show ab 0 + 0x530#64 + 0x60#64 = ab 0 + 0x590#64 by fast_bv] at hu_50
        rw [show ab 0 + 0x590#64 + 0xe0#64 = ab 0 + 0x670#64 by fast_bv] at hu_51
        -- Split `ab 0 + 0xdd8` (`0xde8`): `[0x218, 24, 0x58, 0x30, 0x1d0, 0x3a0, 0x5c0]`
        have hu_54 := ptsToUninit_split2 (ab 0 + 0xdd8#64) 0x218 0xbd0 (by omega)
        have hu_55 := ptsToUninit_split2 (ab 0 + 0xff0#64) 24 0xbb8 (by omega)
        have hu_56 := ptsToUninit_split2 (ab 0 + 0x1008#64) 0x58 0xb60 (by omega)
        have hu_57 := ptsToUninit_split2 (ab 0 + 0x1060#64) 0x30 0xb30 (by omega)
        have hu_58 := ptsToUninit_split2 (ab 0 + 0x1090#64) 0x1d0 0x960 (by omega)
        have hu_59 := ptsToUninit_split2 (ab 0 + 0x1260#64) 0x3a0 0x5c0 (by omega)
        rw [show ab 0 + 0xdd8#64 + 0x218#64 = ab 0 + 0xff0#64 by fast_bv] at hu_54
        rw [show ab 0 + 0xff0#64 + 24#64 = ab 0 + 0x1008#64 by fast_bv] at hu_55
        rw [show ab 0 + 0x1008#64 + 0x58#64 = ab 0 + 0x1060#64 by fast_bv] at hu_56
        rw [show ab 0 + 0x1060#64 + 0x30#64 = ab 0 + 0x1090#64 by fast_bv] at hu_57
        rw [show ab 0 + 0x1090#64 + 0x1d0#64 = ab 0 + 0x1260#64 by fast_bv] at hu_58
        rw [show ab 0 + 0x1260#64 + 0x3a0#64 = ab 0 + 0x1600#64 by fast_bv] at hu_59
        -- Split `ab 0 + 0x1bd0` (`0x1a0`): `[0x10, 0x10, 0x180]`
        have hu_bd0 := ptsToUninit_split2 (ab 0 + 0x1bd0#64) 0x10 0x190 (by omega)
        have hu_bd1 := ptsToUninit_split2 (ab 0 + 0x1be0#64) 0x10 0x180 (by omega)
        rw [show ab 0 + 0x1bd0#64 + 0x10#64 = ab 0 + 0x1be0#64 by fast_bv] at hu_bd0
        rw [show ab 0 + 0x1be0#64 + 0x10#64 = ab 0 + 0x1bf0#64 by fast_bv] at hu_bd1
        sep_rw [hu_0a, hu_0b, hu_0c, hu_0d, hu_50, hu_51, hu_54, hu_55, hu_56, hu_57, hu_58, hu_59, hu_bd0, hu_bd1]
        prog_steps 7
        have hpb_len : (encodeState { inner := some (.v1 sOut.state.into_pb), versionNegotiation := some vn, chain := none }).length ≤ 1360000 :=
          hst_le _ hres_eq
        have hfit : (encodeState { inner := some (.v1 sOut.state.into_pb), versionNegotiation := some vn, chain := none }).length ≤ MAX_MALLOC_REQ := by
          unfold MAX_MALLOC_REQ; omega
        have hrem_p : B.msgSerializePhys + B.statesIntoPbPhys + encodePhysNeed ≤ pa := by
          simp only [sendChainPhysNeed, hch_none, hvn_some, hle, Bool.false_eq_true, ↓reduceIte] at hpa; omega
        have hrem_s : B.msgSerializeSlots + B.statesIntoPbSlots + encodeSlotsNeed ≤ sa := by
          simp only [sendChainSlotsNeed, hch_none, hvn_some, hle, Bool.false_eq_true, ↓reduceIte] at hsa; omega
        rw [show (vecNoneNicheWord : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl]
        refine Entails.trans ?_
          (b74_serialize_encode_drop_ok pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
            dqJt hab_al hab_bnd sretPtr hsret_bnd sOut.msg 0#32 sOut.state hbok (some vn) none
            (BitVec.ofNat 64 (2 ^ 64 - 1)) dummyTail emp hdummyTail
            ⟨fun _ => rfl, fun _ h => by cases h⟩
            (fun dst hdst => by
              unfold OptChainPBOwn; refine Entails.trans ?_ (sepExists_intro _ dummyTail)
              exact pure_sepConj_intro_left ⟨hdst, hdummyTail⟩ (by v5_fast_perm))
            [] 0 1#64 ⟨Nat.le_refl _, by decide, by decide, by decide⟩
            (2 ^ 64 - 1) x27 1#64 (BitVec.ofNat 64 (2 ^ 64 - 1))
            (Or.inr (Or.inl (by decide))) (fun _ _ h => absurd (by decide) h)
            encodePhysNeed encodeSlotsNeed pa sa _ rfl hfit (henc_p _ hpb_len) (henc_s _ hpb_len) hrem_p hrem_s
            (ptsToUninit (ab 0) 4 ∗ OptChainPBOwn m.Block (ab 0 + 0x60#64) .full none ∗
             ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗ ptsToUninit (ab 0 + 0x530#64) 0x60 ∗
             ptsToUninit (ab 0 + 0x670#64) 0x720 ∗ ptsToUninit (ab 0 + 0xdd8#64) 0x218 ∗
             ptsToUninit (ab 0 + 0x1008#64) 0x58 ∗ ptsToUninit (ab 0 + 0x1090#64) 0x1d0 ∗
             ptsToUninit (ab 0 + 0x1600#64) 0x5c0 ∗ (|==> ptsToUninit (ab 0 + 0x1bc0#64) 16) ∗
             ptsToUninit (ab 0 + 0x1bd0#64) 0x10 ∗ ptsToUninit (ab 0 + 0x1bf0#64) 0x180 ∗
             ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗ R) ?_)
        · have hnot : ¬((1#64 : BitVec 64).toNat % 2 = 1 ∧ 2 ^ 64 - 1 ≠ 0 ∧
            BitVec.ofNat 64 (2 ^ 64 - 1) ≠ 0xffffffffffffffff#64) := by decide
          simp only [hnot, ↓reduceIte, ptsToU64, Val.encodeLE, Val.as64]
          v5_fast_perm
        intro pa1 sa1 hpa1 hsa1
        refine apply_lhs (by v5_fast_perm) (messageOwn_to_uninit (ab 0 + 0x1d70#64) sOut.msg) ?_
        refine Entails.trans (by simp only [↓reduceIte]; v5_fast_perm)
          (b100_finish_chain pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
            vecNoneNicheWord true pa1 sa1 _ ⟨fun _ => rfl, fun h => by cases h⟩ hElim ?_)
        refine Entails.trans (by v5_fast_perm : _ ⊢ (|==> (ptsToUninit (ab 0 + 0x08#64) 0x28 ∗ ptsToUninit (ab 0 + 0x590#64) 0xe0 ∗
          ptsToUninit (ab 0 + 0xff0#64) 24 ∗ ptsToUninit (ab 0 + 0x1060#64) 0x30 ∗
          ptsToUninit (ab 0 + 0x1260#64) 0x3a0 ∗ ptsToUninit (ab 0 + 0x1be0#64) 0x10)) ∗ _) (bupd_elim_l ?_)
        refine Entails.trans (by v5_fast_perm : _ ⊢ (|==> ptsToUninit (ab 0 + 0x1bc0#64) 16) ∗ _) (bupd_elim_l ?_)
        refine Entails.trans (by v5_fast_perm : _ ⊢ (|==> ptsToUninit (ab 0 + 0x1d70#64) 48) ∗ _) (bupd_elim_l ?_)
        have hre_0 : (ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 4#64) 4 ∗ ptsToUninit (ab 0 + 0x08#64) 0x28) ⊢
            ptsToUninit (ab 0) 0x30 := by
          rw [← sepConj_assoc, ptsToUninit_join2 (ab 0) (ab 0 + 4#64) 4 4 rfl (by omega),
              ptsToUninit_join2 (ab 0) (ab 0 + 0x08#64) 8 0x28 (by fast_bv) (by omega)]
          exact Entails.rfl
        have hre_530 : (ptsToUninit (ab 0 + 0x530#64) 0x60 ∗ ptsToUninit (ab 0 + 0x590#64) 0xe0 ∗
            ptsToUninit (ab 0 + 0x670#64) 0x720 ∗ ptsToUninit (ab 0 + 0xd90#64) 72 ∗
            ptsToUninit (ab 0 + 0xdd8#64) 0x218 ∗ ptsToUninit (ab 0 + 0xff0#64) 24 ∗
            ptsToUninit (ab 0 + 0x1008#64) 0x58 ∗ ptsToUninit (ab 0 + 0x1060#64) 0x30 ∗
            ptsToUninit (ab 0 + 0x1090#64) 0x1d0 ∗ ptsToUninit (ab 0 + 0x1260#64) 0x3a0 ∗
            ptsToUninit (ab 0 + 0x1600#64) 0x5c0) ⊢ ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530) := by
          refine Entails.trans (by v5_fast_perm : _ ⊢
            (((((((((ptsToUninit (ab 0 + 0x530#64) 0x60 ∗ ptsToUninit (ab 0 + 0x590#64) 0xe0) ∗
              ptsToUninit (ab 0 + 0x670#64) 0x720) ∗ ptsToUninit (ab 0 + 0xd90#64) 72) ∗
              ptsToUninit (ab 0 + 0xdd8#64) 0x218) ∗ ptsToUninit (ab 0 + 0xff0#64) 24) ∗
              ptsToUninit (ab 0 + 0x1008#64) 0x58) ∗ ptsToUninit (ab 0 + 0x1060#64) 0x30) ∗
              ptsToUninit (ab 0 + 0x1090#64) 0x1d0) ∗ ptsToUninit (ab 0 + 0x1260#64) 0x3a0) ∗
              ptsToUninit (ab 0 + 0x1600#64) 0x5c0) ?_
          rw [ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x590#64) 0x60 0xe0 (by fast_bv) (by omega),
              ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x670#64) 0x140 0x720 (by fast_bv) (by omega),
              ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0xd90#64) 0x860 72 (by fast_bv) (by omega),
              ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0xdd8#64) 0x8a8 0x218 (by fast_bv) (by omega),
              ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0xff0#64) 0xac0 24 (by fast_bv) (by omega),
              ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x1008#64) 0xad8 0x58 (by fast_bv) (by omega),
              ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x1060#64) 0xb30 0x30 (by fast_bv) (by omega),
              ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x1090#64) 0xb60 0x1d0 (by fast_bv) (by omega),
              ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x1260#64) 0xd30 0x3a0 (by fast_bv) (by omega),
              ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x1600#64) 0x10d0 0x5c0 (by fast_bv) (by omega)]
          exact Entails.rfl
        have hre_bd0 : (ptsToUninit (ab 0 + 0x1bd0#64) 0x10 ∗ ptsToUninit (ab 0 + 0x1be0#64) 0x10 ∗
            ptsToUninit (ab 0 + 0x1bf0#64) 0x180) ⊢ ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) := by
          rw [← sepConj_assoc, ptsToUninit_join2 (ab 0 + 0x1bd0#64) (ab 0 + 0x1be0#64) 0x10 0x10 (by fast_bv) (by omega),
              ptsToUninit_join2 (ab 0 + 0x1bd0#64) (ab 0 + 0x1bf0#64) 0x20 0x180 (by fast_bv) (by omega)]
          exact Entails.rfl
        refine apply_lhs (by v5_fast_perm) hre_0 ?_
        refine apply_lhs (by v5_fast_perm) hre_530 ?_
        refine apply_lhs (by v5_fast_perm) hre_bd0 ?_
        have hpa1_le : pa - sendChainPhysNeed F B encodePhysNeed stPb sOut ≤ pa1 := by
          have := henc_p _ hpb_len; simp only [sendChainPhysNeed, hch_none, hvn_some, hle, Bool.false_eq_true, ↓reduceIte]; omega
        have hsa1_le : sa - sendChainSlotsNeed F B encodeSlotsNeed stPb sOut ≤ sa1 := by
          have := henc_s _ hpb_len; simp only [sendChainSlotsNeed, hch_none, hvn_some, hle, Bool.false_eq_true, ↓reduceIte]; omega
        have hret0 := hret pa1 sa1 hpa1_le hsa1_le; rw [hres_eq] at hret0
        exact Entails.trans (by v5_fast_perm) (finish_b100_ret (ab0 := ab 0) (Entails.trans (by v5_fast_perm) hret0))
    · intro vn err errBs pa1 sa1 hvn_some hgt hcv herrBs hpa1 hsa1
      have hres_eq := sendAfterStates_chainFromVn_err (F := F) (K := K) (sOut := sOut) hch_none hvn_some hgt hcv
      refine apply_lhs (by v5_fast_perm) (drop_es_1bc0 m.Block (ab 0) esCap x27 sOut.key) ?_
      refine apply_lhs (by v5_fast_perm) (messageOwn_to_uninit (ab 0 + 0x1d70#64) sOut.msg) ?_
      refine Entails.trans (by dsimp only [OptVersionNegotiationPBOwn]; cases sOut.key <;> (dsimp only; v5_fast_perm))
        (b67_err_drop_to_b100 pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
          sretPtr hsret_bnd err errBs herrBs sOut.state sOut.key esCap x27 vecNoneNicheWord (some vn) pa1 sa1
          (ptsToUninit (ab 0) 0x30 ∗ OptChainPBOwn m.Block (ab 0 + 0x60#64) .full none ∗
           ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗ (|==> ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530)) ∗
           (|==> ptsToUninit (ab 0 + 0x1bc0#64) 16) ∗ ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗
           (|==> ptsToUninit (ab 0 + 0x1d70#64) 48) ∗ ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗
           ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) ?_)
      refine Entails.trans (by simp only [↓reduceIte]; v5_fast_perm)
        (b100_finish_chain pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
          vecNoneNicheWord true pa1 sa1 _ ⟨fun _ => rfl, fun h => by cases h⟩ hElim ?_)
      refine Entails.trans (by v5_fast_perm : _ ⊢ (|==> ptsToUninit (ab 0 + 0x30#64) 0x30) ∗ _) (bupd_elim_l ?_)
      refine Entails.trans (by v5_fast_perm : _ ⊢ (|==> ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530)) ∗ _) (bupd_elim_l ?_)
      refine Entails.trans (by v5_fast_perm : _ ⊢ (|==> ptsToUninit (ab 0 + 0x1bc0#64) 16) ∗ _) (bupd_elim_l ?_)
      refine Entails.trans (by v5_fast_perm : _ ⊢ (|==> ptsToUninit (ab 0 + 0x1d70#64) 48) ∗ _) (bupd_elim_l ?_)
      have hpa1_le : pa - sendChainPhysNeed F B encodePhysNeed stPb sOut ≤ pa1 := by
        simp only [sendChainPhysNeed, hch_none, hvn_some, hgt, ↓reduceIte, hcv]; omega
      have hsa1_le : sa - sendChainSlotsNeed F B encodeSlotsNeed stPb sOut ≤ sa1 := by
        simp only [sendChainSlotsNeed, hch_none, hvn_some, hgt, ↓reduceIte, hcv]; omega
      have hret0 := hret pa1 sa1 hpa1_le hsa1_le; rw [hres_eq] at hret0
      exact Entails.trans (by v5_fast_perm) (finish_b100_ret (ab0 := ab 0) (Entails.trans (by v5_fast_perm) hret0))
    · intro vn ch0 ch1 pa2 sa2 dropCap dropFlag hvn_some hgt hcv hadd1 hpa2 hsa2 hdc hnz1 hdrop_none
      have hc0 : Chain0Reached F stPb ch0 := Or.inr ⟨hch_none, vn, hvn_some, hgt, hcv⟩
      rw [← hvn_some]
      refine Entails.trans (by simp only [↓reduceIte]; v5_fast_perm)
        (h57_ok ch0 ch1 vecNoneNicheWord true pa2 sa2 dropCap dropFlag hc0 hadd1
          ⟨fun _ => rfl, fun h => by cases h⟩ hdc hnz1 hdrop_none (by simp [hch_none]; omega) (by simp [hch_none]; omega))
    · intro vn hvn_some hgt
      refine ⟨by simp only [sendChainPhysNeed, hch_none, hvn_some, hgt, ↓reduceIte] at hpa; cases chainFromVersionNegotiation (spqrHkdfWith F) vn <;> omega,
        by simp only [sendChainSlotsNeed, hch_none, hvn_some, hgt, ↓reduceIte] at hsa; cases chainFromVersionNegotiation (spqrHkdfWith F) vn <;> omega, ?_⟩
      intro ch0 hcv
      have hc0 : Chain0Reached F stPb ch0 := Or.inr ⟨hch_none, vn, hvn_some, hgt, hcv⟩
      have hlen0 := chainFromVn_links_len hcv
      cases hkey : sOut.key with
      | none =>
        obtain ⟨hep_ne, _⟩ := sendKey_step_of_chain1 (ch1 := ch0) ⟨ch0, hc0, by simp [hkey]⟩ hnp
        refine ⟨⟨ch0, rfl⟩, hep_ne,
          by simp only [sendChainPhysNeed, hch_none, hvn_some, hgt, ↓reduceIte, hcv, sendAfterChain0Cost, hkey] at hpa ⊢; omega,
          by simp only [sendChainSlotsNeed, hch_none, hvn_some, hgt, ↓reduceIte, hcv, sendAfterChain0Cost, hkey] at hsa ⊢; omega⟩
      | some es =>
        obtain ⟨ch1, hadd_ok, _⟩ := addEpoch_ok_of_chain0 hc0 hkey hnp
        obtain ⟨hep_ne, _⟩ := sendKey_step_of_chain1 (ch1 := ch1) ⟨ch0, hc0, by simp [hkey, hadd_ok]⟩ hnp
        obtain ⟨hle_p, hle_s⟩ := sendChainCost_ge_step (B := B) (sOut := sOut) (encP := encodePhysNeed) (encS := encodeSlotsNeed) hc0
        simp only [hch_none, hkey] at hle_p hle_s
        dsimp only at hle_p hle_s ⊢
        exact ⟨⟨ch1, ⟨hadd_ok, by rw [hlen0]; unfold MAX_MALLOC_REQ; decide⟩⟩, hep_ne, by omega, by omega⟩
  · intro cPb chCap hch_some hchCap
    have hne : BitVec.ofNat 64 chCap + 1#64 ≠ 0#64 := cap_add1_ne_zero (by omega)
    refine Entails.trans (by dsimp only [OptChainPBOwn]; v5_fast_perm)
      (b52_from_pb_core pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
        hab_al hab_bnd cPb chCap hchCap sOut stPb.versionNegotiation esCap x27 sretPtr pa sa _ ?_ ?_ ?_)
    · intro err errBs hfp herrBs
      have hres_eq := sendAfterStates_chainFromPb_err (F := F) (K := K) (sOut := sOut) hch_some hfp
      refine apply_lhs (by v5_fast_perm) (drop_es_1bc0 m.Block (ab 0) esCap x27 sOut.key) ?_
      refine apply_lhs (by v5_fast_perm) (messageOwn_to_uninit (ab 0 + 0x1d70#64) sOut.msg) ?_
      refine Entails.trans (by cases sOut.key <;> (dsimp only; v5_fast_perm))
        (b67_err_drop_to_b100 pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
          sretPtr hsret_bnd err errBs herrBs sOut.state sOut.key esCap x27 (BitVec.ofNat 64 chCap)
          stPb.versionNegotiation pa sa
          (ptsToUninit (ab 0) 0x30 ∗ ptsToUninit (ab 0 + 0x60#64) 0x50 ∗
           ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗ (|==> ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530)) ∗
           (|==> ptsToUninit (ab 0 + 0x1bc0#64) 16) ∗ ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗
           (|==> ptsToUninit (ab 0 + 0x1d70#64) 48) ∗ ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗
           ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) ?_)
      refine Entails.trans (by simp only [Bool.false_eq_true, ↓reduceIte]; v5_fast_perm)
        (b100_finish_chain pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
          (BitVec.ofNat 64 chCap) false pa sa _ ⟨(fun h => by cases h), fun _ => hne⟩ hElim ?_)
      refine Entails.trans (by v5_fast_perm : _ ⊢ (|==> ptsToUninit (ab 0 + 0x30#64) 0x30) ∗ _) (bupd_elim_l ?_)
      refine Entails.trans (by v5_fast_perm : _ ⊢ (|==> ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530)) ∗ _) (bupd_elim_l ?_)
      refine Entails.trans (by v5_fast_perm : _ ⊢ (|==> ptsToUninit (ab 0 + 0x1bc0#64) 16) ∗ _) (bupd_elim_l ?_)
      refine Entails.trans (by v5_fast_perm : _ ⊢ (|==> ptsToUninit (ab 0 + 0x1d70#64) 48) ∗ _) (bupd_elim_l ?_)
      have hret0 := hret pa sa (by omega) (by omega); rw [hres_eq] at hret0
      exact Entails.trans (by v5_fast_perm) (finish_b100_ret (ab0 := ab 0) (Entails.trans (by v5_fast_perm) hret0))
    · intro ch0 ch1 pa1 sa1 dropCap dropFlag hfp hadd1 hpa1 hsa1 hdc hnz1 hdrop_none
      have hc0 : Chain0Reached F stPb ch0 := Or.inl ⟨cPb, hch_some, hfp⟩
      refine Entails.trans (by simp only [Bool.false_eq_true, ↓reduceIte]; v5_fast_perm)
        (h57_ok ch0 ch1 (BitVec.ofNat 64 chCap) false pa1 sa1 dropCap dropFlag hc0 hadd1
          ⟨(fun h => by cases h), fun _ => hne⟩ hdc hnz1 hdrop_none (by simp [hch_some]; omega) (by simp [hch_some]; omega))
    · intro ch0 hfp
      have hc0 : Chain0Reached F stPb ch0 := Or.inl ⟨cPb, hch_some, hfp⟩
      cases hkey : sOut.key with
      | none =>
        obtain ⟨hep_ne, _⟩ := sendKey_step_of_chain1 (ch1 := ch0) ⟨ch0, hc0, by simp [hkey]⟩ hnp
        refine ⟨⟨ch0, rfl⟩, hep_ne,
          by simp only [sendChainPhysNeed, hch_some, hfp, sendAfterChain0Cost, hkey] at hpa ⊢; omega,
          by simp only [sendChainSlotsNeed, hch_some, hfp, sendAfterChain0Cost, hkey] at hsa ⊢; omega⟩
      | some es =>
        obtain ⟨ch1, hadd_ok, _⟩ := addEpoch_ok_of_chain0 hc0 hkey hnp
        obtain ⟨hep_ne, _⟩ := sendKey_step_of_chain1 (ch1 := ch1) ⟨ch0, hc0, by simp [hkey, hadd_ok]⟩ hnp
        refine ⟨⟨ch1, ⟨hadd_ok, hmax_links cPb ch0 hch_some hfp⟩⟩, hep_ne,
          by simp only [sendChainPhysNeed, hch_some, hfp, sendAfterChain0Cost, hkey] at hpa ⊢; omega,
          by simp only [sendChainSlotsNeed, hch_some, hfp, sendAfterChain0Cost, hkey] at hsa ⊢; omega⟩

/-- Top-level V5 `B51 -> B57` panic theorem (`Chain::send_key` counter-overflow panic -> `⌜False⌝`).
Accepts a `|==>`-wrapped precondition directly. -/
theorem b51_chain_panic
    (hab_al : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64)
    (sretPtr : BitVec 64)
    (stPb : PqRatchetState) (sOut : V1Send spqrPolyApi (spqrAuthApi F))
    (ch0 ch1 : Chain) (epoch msgTag esCap x27 : BitVec 64) (pa sa : Nat)
    (hc0 : Chain0Reached F stPb ch0)
    (hadd_ok : match sOut.key with | none => ch1 = ch0 | some es => Chain.addEpoch (spqrHkdfWith F) ch0 es = .ok ch1)
    (hep_ne : sOut.msg.epoch ≠ 0#64)
    (hsk_err : Chain.sendKey (spqrHkdfWith F) ch1 (sOut.msg.epoch - 1#64) = .error (.panic .ctrOverflow))
    (hmax_links : ∀ cPb ch, stPb.chain = some cPb → Chain.fromPb cPb = .ok ch →
      (ch.links.length + 1) * 112 ≤ MAX_MALLOC_REQ)
    (hpa : B.chainFromVnPhys + (match sOut.key with | none => 0 | some _ => B.chainAddEpochPhys ch0.links.length) +
      B.chainSendKeyPhys ≤ pa)
    (hsa : B.chainFromVnSlots + (match sOut.key with | none => 0 | some _ => B.chainAddEpochSlots ch0.links.length) +
      B.chainSendKeySlots ≤ sa)
    (R : SepProp) :
    (|==> (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full stPb.versionNegotiation ∗
     OptChainPBOwn m.Block (ab 0 + 0x60#64) .full stPb.chain ∗ ptsToUninit (ab 0 + 0xb0#64) (0x550 - 0xb0) ∗
     MsgSlotAt0c00 (ab 0) epoch msgTag sOut.msg ∗ ptsToUninit (ab 0 + 0x576#64) 10 ∗
     OptEsSlotAt0c00 m.Block (ab 0) esCap x27 sOut.key ∗
     StatesBodyOwn m.Block (ab 0 + 0x590#64) .full sOut.state ∗
     ptsToUninit (ab 0 + 0x928#64) (0x1f20 - 0x928) ∗ m.Heap pa sa ∗ abortPre ∗ R)) ⊢
      spqrWP 51, [.int .w64 sretPtr, .int .w64 esCap, .int .w64 (ab 0 + 0x1260#64),
        .int .w64 (statesTagWord sOut.state), .int .w64 msgTag, .int .w64 (ab 0 + 0x1060#64),
        .int .w64 (ab 0 + 0x550#64), .int .w64 epoch, .int .w64 x27] := by
  have h57_pan : ∀ (x23 dropFlag dropCap : BitVec 64) (pa1 sa1 : Nat) (Q : SepProp),
      B.chainSendKeyPhys ≤ pa1 → B.chainSendKeySlots ≤ sa1 →
      (ChainOwn m.Block (ab 0 + 0x590#64) .full ch1 ∗
       ptsToUninit (ab 0 + 0x590#64 + 0x58#64) (0x1bc0 - (0x590 + 0x58)) ∗ m.Heap pa1 sa1 ∗ abortPre ∗ Q) ⊢
        spqrWP 57, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23,
          .int .w64 (ab 0 + 0x1260#64), .int .w64 dropFlag, .int .w64 (ab 0 + 0x1060#64),
          .int .w64 sOut.msg.epoch, .int .w64 x27] := by
    intro x23 dropFlag dropCap pa1 sa1 Q hpa1 hsa1
    have hus1 := ptsToUninit_split2 (ab 0 + 0x5e8#64) 0xc78 0x960 (by omega)
    have hus2 := ptsToUninit_split2 (ab 0 + 0x1260#64) 0x28 0x938 (by omega)
    rw [show ab 0 + 0x590#64 + 0x58#64 = ab 0 + 0x5e8#64 by fast_bv,
        show 0x1bc0 - (0x590 + 0x58) = 0x15d8 from rfl]
    rw [show ab 0 + 0x5e8#64 + 0xc78#64 = ab 0 + 0x1260#64 by fast_bv] at hus1
    rw [show ab 0 + 0x1260#64 + 0x28#64 = ab 0 + 0x1288#64 by fast_bv] at hus2
    sep_rw [hus1, hus2]
    prog_steps 8
    apply call_sret (xs := [ab 0 + 0x590#64, sOut.msg.epoch - 1#64]) (x8 := ab 0 + 0x1260#64)
      (abi := chainSendKeyPanicSpec F m.Heap m.Block (ab 0 + 0x590#64) (ab 0 + 0x1260#64)
        ch1 (sOut.msg.epoch - 1#64) .ctrOverflow abortPre pa1 sa1
        B.chainSendKeyPhys B.chainSendKeySlots B.chainSendKeyStack)
    · dsimp only [chainSendKeyPanicSpec, regsOfGpr, listAt]
      exact frame_pure_pre ⟨rfl, rfl, rfl, hsk_err, by fast_bv, by fast_bv, by fast_bv, by fast_bv, hpa1, hsa1⟩ (by v5_fast_perm)
    · dsimp only [cliSpqrSendEnvCtx]
      exact Or.inr ⟨ab 0 + 0x590#64, ab 0 + 0x1260#64, ch1, sOut.msg.epoch - 1#64, pa1, sa1, rfl⟩
    · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map]; rfl
    · dsimp only [chainSendKeyPanicSpec]
      exact pure_sepConj_elim_left fun h => False.elim h
  refine Entails.trans (bupd_mono (by v5_fast_perm))
    (b51_dispatch_core pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
      hab_al hab_bnd stPb sOut epoch msgTag esCap x27 sretPtr _ ?_ ?_)
  · intro hch_none
    rcases hc0 with ⟨cPb, hch_s, _⟩ | ⟨_, vn0, hvn0, hgt0, hcv0⟩
    · rw [hch_none] at hch_s; cases hch_s
    · refine Entails.trans (by v5_fast_perm)
        (b61_from_vn_core pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
          hab_al hab_bnd stPb.versionNegotiation sOut msgTag esCap x27 sretPtr pa sa _ ?_ ?_ ?_ ?_ ?_)
      · intro hvn_n; rw [hvn0] at hvn_n; cases hvn_n
      · intro vn _ hvn_s hle _; rw [hvn0] at hvn_s; injection hvn_s with heq; subst heq; rw [hgt0] at hle; cases hle
      · intro vn err _ _ _ hvn_s _ hcv_e; rw [hvn0] at hvn_s; injection hvn_s with heq; subst heq; rw [hcv0] at hcv_e; cases hcv_e
      · intro vn ch0' ch1' pa2 sa2 dropCap dropFlag hvn_s _ hcv' hadd' hpa2 hsa2 _ _ _
        rw [hvn0] at hvn_s; injection hvn_s with heq; subst heq
        rw [hcv0] at hcv'; injection hcv' with hch0_eq; subst hch0_eq
        have hch1_eq := chain1_unique hadd' hadd_ok; subst hch1_eq
        exact Entails.trans (by v5_fast_perm)
          (h57_pan vecNoneNicheWord dropFlag (BitVec.ofNat 64 dropCap) pa2 sa2 _
            (by cases hkey : sOut.key <;> simp only [hkey] at hpa hpa2 <;> omega)
            (by cases hkey : sOut.key <;> simp only [hkey] at hsa hsa2 <;> omega))
      · intro vn hvn_s _
        rw [hvn0] at hvn_s; injection hvn_s with heq; subst heq
        refine ⟨by omega, by omega, fun ch0' hcv' => ?_⟩
        rw [hcv0] at hcv'; injection hcv' with hch0_eq; subst hch0_eq
        have hlen0 := chainFromVn_links_len hcv0
        refine ⟨⟨ch1, ?_⟩, hep_ne,
          by cases hkey : sOut.key <;> simp only [hkey] at hpa ⊢ <;> omega,
          by cases hkey : sOut.key <;> simp only [hkey] at hsa ⊢ <;> omega⟩
        cases hkey : sOut.key <;> simp only [hkey] at hadd_ok ⊢
        · exact hadd_ok
        · exact ⟨hadd_ok, by rw [hlen0]; unfold MAX_MALLOC_REQ; decide⟩
  · intro cPb chCap hch_some hchCap
    rcases hc0 with ⟨cPb0, hch0, hfp0⟩ | ⟨hch_n, _⟩
    · rw [hch_some] at hch0; injection hch0 with heq; subst heq
      refine Entails.trans (by dsimp only [OptChainPBOwn]; v5_fast_perm)
        (b52_from_pb_core pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
          hab_al hab_bnd cPb chCap hchCap sOut stPb.versionNegotiation esCap x27 sretPtr pa sa _ ?_ ?_ ?_)
      · intro err _ hfp_e; rw [hfp0] at hfp_e; cases hfp_e
      · intro ch0' ch1' pa1 sa1 dropCap dropFlag hfp' hadd' hpa1 hsa1 _ _ _
        rw [hfp0] at hfp'; injection hfp' with hch0_eq; subst hch0_eq
        have hch1_eq := chain1_unique hadd' hadd_ok; subst hch1_eq
        exact Entails.trans (by v5_fast_perm)
          (h57_pan (BitVec.ofNat 64 chCap) dropFlag (BitVec.ofNat 64 dropCap) pa1 sa1 _
            (by cases hkey : sOut.key <;> simp only [hkey] at hpa hpa1 <;> omega)
            (by cases hkey : sOut.key <;> simp only [hkey] at hsa hsa1 <;> omega))
      · intro ch0' hfp'
        rw [hfp0] at hfp'; injection hfp' with hch0_eq; subst hch0_eq
        refine ⟨⟨ch1, ?_⟩, hep_ne,
          by cases hkey : sOut.key <;> simp only [hkey] at hpa ⊢ <;> omega,
          by cases hkey : sOut.key <;> simp only [hkey] at hsa ⊢ <;> omega⟩
        cases hkey : sOut.key <;> simp only [hkey] at hadd_ok ⊢
        · exact hadd_ok
        · exact ⟨hadd_ok, hmax_links cPb ch0 hch_some hfp0⟩
    · rw [hch_some] at hch_n; cases hch_n

end Chain

end LibsignalBinary.Proofs.Cli.SpqrSendVDecChain
