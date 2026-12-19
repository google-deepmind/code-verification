/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import Lean
public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import VerifiedLibraries.RustStd -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendRelocStates -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import GeneratedLean.CliAtoms
import LibsignalBinary.Proofs.Crypto.Spec
import LibsignalBinary.Proofs.Cli.SpqrSendKemHelpers
import LibsignalBinary.Proofs.Cli.SpqrSendPrologueBase
import LibsignalBinary.Proofs.Cli.SpqrSendPureBridge
import LibsignalBinary.Proofs.Cli.SpqrSendArmsSimple
import LibsignalBinary.Proofs.Cli.SpqrSendPanic

/-! # `spqr::send::<Coins>` Panic Deps, Valid Prologue, & Stuckness (`Cli.SpqrSend1a`)
[LibsignalBinary](../../../README.md). -/

set_option autoImplicit false
public section
namespace LibsignalBinary.Proofs.Cli.SpqrSend1a

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs StackBelow
  emp regsOwn ptsTo ptsToU64 ptsToUninit Reaches pers_dup sepConj_emp sepConj_assoc
  sepConj_mono sepConj_mono_right sepExists_intro sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left ptsTo_append ptsToUninit_add stackBelow_alloc)
open AtomSep.ABI.Rust (symBrTableUnitTac)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (CALLOC_ALLZEROP_ZERO_MAX MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.RustStd (callocNonOomSpec)
open CryptoGames.MLKEM (Mlkem768FromSeedTerminates Mlkem768Encaps1Terminates)
open CryptoGames.LibsignalSession (ShaCompress ChainKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem ChainPanic Epoch EpochSecret
  Chain V1State PqRatchetState States spqrPolyApi spqrAuthApi spqrDecodeState spqrHkdfWith)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Spec (mlkemFromSeedSym mlkemEncaps1Sym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own ChainKeyAt)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState coinsDraw coinsDraw_fst_length)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (SampleNttStuckPost sampleNttStuckPost_absorb)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (spqrSendCoinsAtom spqrSendCoinsJtAtom
  spqrChainSendKeySym chainKeyNextChainKeySym CliSpqrSendPlacement CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (AuthenticatorOwn ChainOwn OptVersionNegotiationPBOwn OptChainPBOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (nicheMinus2Word nicheMinus3Word UnchunkedKeysUnsampledOwn
  V1StatePBOwn OptPqRatchetInnerPBOwn PqRatchetStatePBOwn PqRatchetStateResultOwn StatesOwn StatesResultOwn SpqrSendSampleNttTerminates)
open LibsignalBinary.Proofs.Cli.SpqrSendReloc (relocatable_optChainPBOwn relocatable_ptsTo bytes_eq_leBytes64)
open LibsignalBinary.Proofs.Cli.SpqrSendRelocStates (statesTagWord StatesBodyOwn relocatable_statesBodyOwn
  statesOwn_iff_tag_and_body relocatable_optPqRatchetInnerPBOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (coinsTapePad step_atom_call26_enter)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (CliSpqrSendBudgets CliSpqrSendExtDeps SignalMessageBuilder MkgGenerator)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (TopStateTight)
open CryptoVerification.SpqrV1Sync.SendTotal (BOkTight)
open LibsignalBinary.Proofs.Cli.SpqrSendPureBridge (topStateTight_v1Pb_exists_tight)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (CliSpqrSendArmsExtraDeps
  SimdCalleeSaved simdCalleeSaved_refl simdCalleeSaved_of_call SavedCalleeRegsOwn OptEsSlotAt0c00 armEntryOffset)
open LibsignalBinary.Proofs.Cli.SpqrSendKemHelpers (ctx_send_code ctx_coins_fill_drop_ok
  coinsFillDropSpec_frameX16 coinsFillDropSpec_frameX30 reaches_materialize_pull leBytes128_word128_exact authenticatorOwn_to_chunks)
open LibsignalBinary.Proofs.Cli.SpqrSendPrologueBase (ctx_send_jt reaches_with_roData stackBelow_sp_bound
  OptVnRest optVnOwn_to_split optVnOwn_of_split v1StatePBOwn_peek_head statesTagWord_ne_minus1
  cmn2_bne_of_ne cmn3_bne_of_ne cmn1_beq_false_of_ne pack_savedCalleeRegs)
open LibsignalBinary.Proofs.Cli.SpqrSendArmsSimple (arm_ctx_send_code arm_ctx_memcpy_ok arm_simd_eq
  arm_mat arm_forget arm_merge arm_absorb ptsTo_split2 ptsTo_join2)
open LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived1 (headerReceivedStuckPhys headerReceivedStuckSlots header_received_to_05d4)
open LibsignalBinary.Proofs.Cli.SpqrSendPanic (spqrSend_not_terminates_cases)

attribute [local simp] memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 coinsFillDropSpec_frameX16 coinsFillDropSpec_frameX30
attribute [local irreducible] CliSpqrSendLoadedCtx Mlkem768FromSeedTerminates Mlkem768Encaps1Terminates spqrHkdfWith
  RustVecU8Own CoinsState OptChainPBOwn
set_option maxRecDepth 100000

private meta def isArithProp (ty : Lean.Expr) : Bool :=
  let h := ty.cleanupAnnotations.getAppFn
  h.isConstOf ``LE.le || h.isConstOf ``LT.lt || h.isConstOf ``GE.ge ||
  h.isConstOf ``GT.gt || h.isConstOf ``Eq || h.isConstOf ``Ne ||
  h.isConstOf ``Not || h.isConstOf ``And || h.isConstOf ``Or

private meta def fvarsOverlap (a b : Lean.FVarIdSet) : Bool :=
  a.any fun fv => b.contains fv

private meta def pmOmegaCore (g : Lean.MVarId) : Lean.MetaM Unit := do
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
      if s == "onExit" || s == "pl" || s == "ctx" || s == "F" || s == "K" || s == "m" || s == "B" || s == "R_frame" || s == "deps" || s == "pdeps" || s == "hpl" || s == "hctx" || s == "hrt_ctx" then
        ignoreSet := ignoreSet.insert decl.fvarId
    let seedTight := seed0.foldl (init := ({} : Lean.FVarIdSet)) fun acc fv =>
      if ignoreSet.contains fv then acc else acc.insert fv
    for decl in lctx do
      if decl.isImplementationDetail || decl.fvarId == negFVar then continue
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
    let mut t1a : Array Lean.Expr := #[negExpr]
    let mut t1b : Array Lean.Expr := #[negExpr]
    let mut fvs1 := seedTight
    for (e, _, fvs, nonAnd) in cands do
      if fvarsOverlap fvs seedTight then
        t1b := t1b.push e
        if nonAnd then t1a := t1a.push e
        fvs1 := fvs.foldl (init := fvs1) fun acc fv => if ignoreSet.contains fv then acc else acc.insert fv
    if t1a.size > 1 && (← tryFacts t1a.toList) then return
    if t1b.size > t1a.size && (← tryFacts t1b.toList) then return
    let mut t2 : Array Lean.Expr := #[negExpr]
    for (e, _, fvs, _) in cands do
      if fvarsOverlap fvs fvs1 then
        t2 := t2.push e
    if t2.size > t1b.size && (← tryFacts t2.toList) then return
    let mut t3 : Array Lean.Expr := #[negExpr]
    for (e, _, fvs, _) in cands do
      if fvarsOverlap fvs seed0 then
        t3 := t3.push e
    if t3.size > 1 && (← tryFacts t3.toList) then return
    let allFacts := #[negExpr] ++ cands.map (·.1)
    if (← tryFacts allFacts.toList) then return
    throwError "pm_omega: failed"

local elab "pm_omega" : tactic => Lean.Elab.Tactic.liftMetaFinishingTactic pmOmegaCore

private theorem bv_sub_al16 (x : BitVec 64) {d0 : Nat} (d : Nat) (hx : x.toNat % 16 = 0) (hle : d + d0 ≤ x.toNat)
    (hd : d % 16 = 0 := by decide) (hd64 : d < 2 ^ 64 := by decide) :
    (x - BitVec.ofNat 64 d).toNat % 16 = 0 := by
  have hle' : d ≤ x.toNat := Nat.le_trans (Nat.le_add_right d d0) hle
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd64]; exact hle')]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd64]; omega

private theorem bv_sub_add_al8 (x : BitVec 64) {d0 : Nat} (d k : Nat) (hx : x.toNat % 16 = 0) (hle : d + d0 ≤ x.toNat)
    (hdk : k ≤ d := by decide) (hd16 : d % 16 = 0 := by decide) (hk8 : k % 8 = 0 := by decide)
    (hd64 : d < 2 ^ 64 := by decide) :
    ((x - BitVec.ofNat 64 d) + BitVec.ofNat 64 k).toNat % 8 = 0 := by
  have hle' : d ≤ x.toNat := Nat.le_trans (Nat.le_add_right d d0) hle
  have hd_le : BitVec.ofNat 64 d ≤ x := by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd64]; exact hle'
  have hk64 : k < 2 ^ 64 := by omega
  have hsub : (x - BitVec.ofNat 64 d).toNat = x.toNat - d := by
    rw [BitVec.toNat_sub_of_le hd_le, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd64]
  have hsum : (x - BitVec.ofNat 64 d).toNat + k < 2 ^ 64 := by rw [hsub]; have := x.isLt; omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt hsum, hsub]; omega

private theorem bv_sub_add_bnd (x : BitVec 64) {d0 : Nat} (d k sz : Nat) (hle : d + d0 ≤ x.toNat)
    (hfit : k + sz ≤ d := by decide) (hd64 : d < 2 ^ 64 := by decide) :
    ((x - BitVec.ofNat 64 d) + BitVec.ofNat 64 k).toNat + sz ≤ 2 ^ 64 := by
  have hle' : d ≤ x.toNat := Nat.le_trans (Nat.le_add_right d d0) hle
  have hd_le : BitVec.ofNat 64 d ≤ x := by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd64]; exact hle'
  have hk64 : k < 2 ^ 64 := by omega
  have hsub : (x - BitVec.ofNat 64 d).toNat = x.toNat - d := by
    rw [BitVec.toNat_sub_of_le hd_le, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd64]
  have hsum : (x - BitVec.ofNat 64 d).toNat + k < 2 ^ 64 := by rw [hsub]; have := x.isLt; omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt hsum, hsub]
  have := x.isLt; omega

private theorem bv_sub_add_add_bnd (x : BitVec 64) {d0 : Nat} (d k1 k2 sz : Nat) (hle : d + d0 ≤ x.toNat)
    (hfit : k1 + k2 + sz ≤ d := by decide) (hd64 : d < 2 ^ 64 := by decide) :
    (((x - BitVec.ofNat 64 d) + BitVec.ofNat 64 k1) + BitVec.ofNat 64 k2).toNat + sz ≤ 2 ^ 64 := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact bv_sub_add_bnd x d (k1 + k2) sz hle (by omega) (by omega)

private theorem bv_add_assoc_eq (x a b c : BitVec 64) (h : a + b = c := by decide) :
    (x + a) + b = x + c := by
  rw [BitVec.add_assoc, h]

private theorem bv_add_add_eq (x a b c d : BitVec 64) (h : a + b = c + d := by decide) :
    (x + a) + b = (x + c) + d := by
  rw [BitVec.add_assoc, BitVec.add_assoc, h]

private theorem bv_add_add3_eq (x a b c d e : BitVec 64) (h : a + b = c + d + e := by decide) :
    (x + a) + b = ((x + c) + d) + e := by
  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, h, BitVec.add_assoc]

private theorem bv_sub_add_eq_sub (x a b c : BitVec 64) (h : a - b = c := by decide) :
    (x - a) + b = x - c := by
  rw [← h]; bv_omega

private theorem bv_sub3_eq_sub (x a b c d : BitVec 64) (h : a + b + c = d := by decide) :
    x - a - b - c = x - d := by
  rw [← h]; bv_omega

/-! ## 1. External Panic Callee `AbiSpec`s & `CliSpqrSendPanicExtDeps` -/

@[expose] def chainSendKeyPanicSpec (F : ShaCompress) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr sretPtr : BitVec 64) (ch : Chain) (ep : Epoch)
    (cp : ChainPanic) (abortPre : SepProp) (pa sa pn sln sn : Nat) : AbiSpec where
  stackNeed := sn
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = ep ∧ rb.x8 = sretPtr ∧ Chain.sendKey (spqrHkdfWith F) ch ep = .error (.panic cp) ∧
      selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x28 ≤ 2 ^ 64 ∧ pn ≤ pa ∧ sln ≤ sa⌝ ∗
    ptsToUninit sretPtr 0x28 ∗ ChainOwn block selfPtr .full ch ∗ heap pa sa ∗ abortPre
  post := fun _ _ => ⌜False⌝

#derive_abi_frames chainSendKeyPanicSpec

@[expose] def chainKeyNextChainKeyPanicSpec (heap : Nat → Nat → SepProp)
    (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey)
    (abortPre : SepProp) (pa sa sn : Nat) : AbiSpec where
  stackNeed := sn
  pre := fun rb =>
    ⌜rb.x0 = ckPtr ∧ rb.x8 = sretPtr ∧ ck.index = BitVec.allOnes 32 ∧ sretPtr.toNat + 36 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 36 ∗ ChainKeyAt ckPtr dqCk ck ∗ heap pa sa ∗ abortPre
  post := fun _ _ => ⌜False⌝

#derive_abi_frames chainKeyNextChainKeyPanicSpec

/-- Reachable external `Spqr`, `Protocol`, and `Mallocng` contracts complementing `CliSpqrSendExtDeps`
for `spqr::send::<Coins>` and `<OutgoingTripleRatchet>::encrypt::<Coins>`. -/
structure CliSpqrSendPanicExtDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl)
    (F : ShaCompress) (B : CliSpqrSendBudgets) (callocStack _hookStack : Nat) (abortPre : SepProp)
    (allowOtr : Prop := True) (allowMlKem : Prop := True) : Prop where
  arms_extra : CliSpqrSendArmsExtraDeps onExit pl ctx m B allowMlKem
  calloc_ok : ∀ pa sa, AbiCallOk onExit (pl.symAddr "calloc") ctx (callocNonOomSpec m.Heap m.Block CALLOC_ALLZEROP_ZERO_MAX pa sa callocStack)
  chain_send_key_panic : ∀ (selfPtr sretPtr : BitVec 64) (ch : Chain) (ep : Epoch) (pa sa : Nat),
    AbiCallOk onExit (pl.symAddr spqrChainSendKeySym) ctx
      (chainSendKeyPanicSpec F m.Heap m.Block selfPtr sretPtr ch ep .ctrOverflow abortPre pa sa B.chainSendKeyPhys B.chainSendKeySlots B.chainSendKeyStack)
  ck_next_chain_key_panic : allowOtr →
    ∀ (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey) (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr chainKeyNextChainKeySym) ctx (chainKeyNextChainKeyPanicSpec m.Heap ckPtr sretPtr dqCk ck abortPre pa sa B.ckNextChainKeyStack)

/-! ## 2. Framing Combinators, `WeakChainAt0c00`, & Valid-State Prologue (`0x0000..0x0174`) -/

theorem reaches_false_drop {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P Keep Drop : SepProp}
    (hsplit : P ⊢ Keep ∗ Drop) (hk : Reaches onExit pc Keep (fun _ => ⌜False⌝)) :
    Reaches onExit pc P (fun _ => ⌜False⌝) :=
  Reaches.mono_post (fun _ => pure_sepConj_elim_left False.elim) (Reaches.mono_pre hsplit (Reaches.frame Drop hk))

theorem reaches_false_elim {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P : SepProp}
    {post : BitVec 64 → SepProp} (hpull : P ⊢ ⌜False⌝ ∗ emp := by sep_frame) : Reaches onExit pc P post :=
  Reaches.mono_pre hpull (Reaches.pure_left False.elim)

@[expose] def WeakChainAt0c00 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (chainPhys chainSlots calleeStack : Nat) (rb0 rb : MachineRegs)
    (stPb : PqRatchetState) (epoch : BitVec 64) (optKey : Option EpochSecret) (abortPre : SepProp) : SepProp :=
  let sp := rb0.sp - 0x1f80#64
  ∃ₛ pa sa : Nat,
    ⌜rb.sp = sp ∧ rb0.sp.toNat % 16 = 0 ∧ 0x1f80 + calleeStack ≤ rb0.sp.toNat ∧ rb.x22 = epoch ∧ rb.x25 = sp + 0x550#64 ∧
      rb.x26 = sp + 0x1260#64 ∧ rb.x28 = sp + 0x1060#64 ∧ rb.x29 = rb0.sp - 0x60#64 ∧ chainPhys ≤ pa ∧ chainSlots ≤ sa⌝ ∗
    regsOwn rb ∗ StackBelow sp calleeStack ∗ OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full stPb.versionNegotiation ∗
    OptChainPBOwn m.Block (sp + 0x60#64) .full stPb.chain ∗ ptsToUninit (sp + 0xb0#64) (0x580 - 0xb0) ∗
    OptEsSlotAt0c00 m.Block sp rb.x21 rb.x27 optKey ∗ ptsToUninit (sp + 0x590#64) (0x1f20 - 0x590) ∗ m.Heap pa sa ∗ abortPre

@[expose] def PrologueArmCont {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) (m : MallocngIface onExit pl) (F : ShaCompress)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac) (stateBs tape : List (BitVec 8))
    (remPhys remSlots calleeStack : Nat) (rb0 : MachineRegs) (stPb : PqRatchetState) (v1Pb : V1State)
    (R_extra : SepProp) (post : BitVec 64 → SepProp) : Prop :=
  ∀ (rb : MachineRegs) (st0 : States spqrPolyApi (spqrAuthApi F)) (pa2 sa2 : Nat),
    let sp := rb0.sp - 0x1f80#64
    States.from_pb spqrPolyApi (spqrAuthApi F) v1Pb = .ok st0 → 0x1f80 + calleeStack ≤ rb0.sp.toNat → rb.sp = sp →
    SimdCalleeSaved rb0 rb → rb.x19 = sretPtr → rb.x20 = statesTagWord st0 → rb.x24 = sp + 0x950#64 →
    rb.x25 = sp + 0x550#64 → rb.x26 = sp + 0x1260#64 → rb.x28 = sp + 0x1060#64 → rb.x29 = rb0.sp - 0x60#64 →
    remPhys ≤ pa2 → remSlots ≤ sa2 →
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + armEntryOffset st0)
      (ctx ∗ regsOwn rb ∗ StackBelow sp calleeStack ∗ ptsToUninit sp 0x30 ∗
        OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full stPb.versionNegotiation ∗
        OptChainPBOwn m.Block (sp + 0x60#64) .full stPb.chain ∗ ptsToUninit (sp + 0xb0#64) (0x950 - 0xb0) ∗
        StatesOwn m.Block (sp + 0x950#64) .full st0 ∗ ptsToUninit (sp + 0xcf0#64) (0x1f20 - 0xcf0) ∗
        SavedCalleeRegsOwn (rb0.sp - 0x60#64) rb0 ∗ ptsToUninit sretPtr 0x48 ∗
        RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗ CoinsState pl dqTape nextPtr tape ∗ m.Heap pa2 sa2 ∗ R_extra) post

section PrologueValid
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
  {smBuild : SignalMessageBuilder} {allowOtr : Prop} {mkgGen : MkgGenerator} {allowMlKem : Prop}
  (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac) (stateBs tape : List (BitVec 8))

section PrologueValid00f8
attribute [local irreducible] OptVersionNegotiationPBOwn SavedCalleeRegsOwn StackBelow StatesOwn V1StatePBOwn OptVnRest

set_option maxHeartbeats 300000 in
private theorem step_send_jt_0138 (rb0 rb138 : MachineRegs) (st0 : States spqrPolyApi (spqrAuthApi F))
    (b0 b1 d0 d1 d2 : List (BitVec 8)) (R_jt : SepProp) {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 0x1f80 ≤ rb0.sp.toNat) (hsimd : SimdCalleeSaved rb0 rb138)
    (hb0 : b0.length = 16) (hb1 : b1.length = 8) (hd0 : d0.length = 8) (hd1 : d1.length = 16) (hd2 : d2.length = 8)
    (hsp : rb138.sp = rb0.sp - 0x1f80#64) (hx20 : rb138.x20 = statesTagWord st0)
    (hk : ∀ rbEnd : MachineRegs,
      rbEnd.sp = rb0.sp - 0x1f80#64 → SimdCalleeSaved rb0 rbEnd → rbEnd.x19 = rb138.x19 →
      rbEnd.x20 = statesTagWord st0 → rbEnd.x24 = rb138.x24 → rbEnd.x25 = rb138.x25 →
      rbEnd.x26 = rb138.x26 → rbEnd.x28 = rb138.x28 → rbEnd.x29 = rb138.x29 →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + armEntryOffset st0)
        (ctx ∗ regsOwn rbEnd ∗ ptsTo ((rb0.sp - 0x1f80#64) + 0x930#64) .full b0 ∗
          ptsTo ((rb0.sp - 0x1f80#64) + 0x940#64) .full b1 ∗
          ptsToU64 ((rb0.sp - 0x1f80#64) + 0x950#64) .full (statesTagWord st0) ∗
          ptsTo ((rb0.sp - 0x1f80#64) + 0x958#64) .full b0 ∗
          ptsTo ((rb0.sp - 0x1f80#64) + 0x968#64) .full b1 ∗ R_jt) post) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0138#64)
      (ctx ∗ regsOwn rb138 ∗ ptsTo (sp + 0x930#64) .full b0 ∗ ptsTo (sp + 0x940#64) .full b1 ∗
        ptsTo (sp + 0x950#64) .full d0 ∗ ptsTo (sp + 0x958#64) .full d1 ∗
        ptsTo (sp + 0x968#64) .full d2 ∗ R_jt) post := by
  intro sp; have hcode := arm_ctx_send_code hctx; have hjt := ctx_send_jt hctx
  have hsp_al : sp.toNat % 16 = 0 := bv_sub_al16 rb0.sp 0x1f80 hsp0 (d0 := 0) (by rw [Nat.add_zero]; exact hsp_bnd)
  have hrb : rb138 = { rb138 with sp := sp, x20 := statesTagWord st0 } := by
    cases rb138; dsimp only [sp] at *; subst_vars; rfl
  rw [hrb]; sym_steps to 0x16c
  have hb0_eq : leBytes128 (word128OfBytesLE b0 0) = b0 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by pm_omega), List.drop_zero, List.take_of_length_le (by pm_omega)]
  rw [hb0_eq, show leBytes64 (word64OfBytesLE b1 0) = b1 from (bytes_eq_leBytes64 hb1).symm,
    show ptsTo (sp + 0x950#64) .full (leBytes64 (statesTagWord st0)) = ptsToU64 (sp + 0x950#64) .full (statesTagWord st0) from rfl]
  refine reaches_with_roData spqrSendCoinsJtAtom (by (conv_lhs => rw [← sepConj_assoc, pers_dup ctx]); sep_perm) hjt (fun _ _ => ?_)
  have hsimd_16c := arm_simd_eq hsimd
  cases st0 with
  | ct1Sampled s =>
    rcases s with ⟨uc, ⟨idx, pts | polys⟩, dec⟩ <;> {
      dsimp only [statesTagWord, armEntryOffset]; sym_br_table; sym_bind_regs rbEnd
      exact AtomSep.Reaches.drop_discarded_after_regs (Reaches.mono_pre (by sep_cancel)
        (hk rbEnd rfl (by dsimp [rbEnd]; exact arm_simd_eq hsimd_16c) rfl rfl rfl rfl rfl rfl rfl))
    }
  | _ =>
    dsimp only [statesTagWord, armEntryOffset]; sym_br_table; sym_bind_regs rbEnd
    exact AtomSep.Reaches.drop_discarded_after_regs (Reaches.mono_pre (by sep_cancel)
      (hk rbEnd rfl (by dsimp [rbEnd]; exact arm_simd_eq hsimd_16c) rfl rfl rfl rfl rfl rfl rfl))

set_option maxHeartbeats 300000 in
private theorem send_prologue_valid_from_00f8 (pa1 sa1 remPhys remSlots calleeStack : Nat)
    (rb0 rb_fpb : MachineRegs) (stPb : PqRatchetState) (v1Pb : V1State)
    (w0 : BitVec 64) (v0 v1 v2 : List (BitVec 8)) (R_extra : SepProp) {post : BitVec 64 → SepProp}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B smBuild allowOtr mkgGen allowMlKem)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hsimd2 : SimdCalleeSaved rb0 rb_fpb) (hsp_fpb : rb_fpb.sp = rb0.sp - 0x1f80#64) (hx19_f : rb_fpb.x19 = sretPtr)
    (hx21_f : rb_fpb.x21 = (rb0.sp - 0x1f80#64) + 0x1260#64) (hx26_f : rb_fpb.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64)
    (hx29_f : rb_fpb.x29 = rb0.sp - 0x60#64) (hx0_f : rb_fpb.x0 = (rb0.sp - 0x1f80#64) + 0xb0#64)
    (hx8_f : rb_fpb.x8 = (rb0.sp - 0x1f80#64) + 0x1260#64)
    (hv0 : v0.length = 16) (hv1 : v1.length = 8) (hv2 : v2.length = 16)
    (hex_tight : ∃ st0, BOkTight (F := F) st0 ∧ v1Pb = st0.into_pb)
    (herr : ∀ err0, States.from_pb spqrPolyApi (spqrAuthApi F) v1Pb = .error (.err err0) → False)
    (hpa1 : B.statesFromPbPhys + remPhys ≤ pa1) (hsa1 : B.statesFromPbSlots + remSlots ≤ sa1)
    (hstack_fpb : B.statesFromPbStack ≤ calleeStack)
    (hcont : PrologueArmCont ctx m F sretPtr stateHdrPtr nextPtr dqState dqTape stateBs tape remPhys remSlots calleeStack rb0 stPb v1Pb R_extra post) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x00f8#64)
      (ctx ∗ regsOwn rb_fpb ∗ StackBelow sp calleeStack ∗ ptsToUninit sp 0x30 ∗
        ptsToU64 (sp + 0x30#64) .full w0 ∗ ptsTo (sp + 0x38#64) .full v0 ∗
        ptsTo (sp + 0x48#64) .full v1 ∗ ptsTo (sp + 0x50#64) .full v2 ∗
        OptVnRest m.Block stPb.versionNegotiation w0 v0 v1 v2 ∗
        OptChainPBOwn m.Block (sp + 0x60#64) .full stPb.chain ∗
        V1StatePBOwn m.Block (sp + 0xb0#64) .full v1Pb ∗ ptsToUninit (sp + 0x190#64) (0x1f20 - 0x190) ∗
        SavedCalleeRegsOwn (rb0.sp - 0x60#64) rb0 ∗ ptsToUninit sretPtr 0x48 ∗
        RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
        CoinsState pl dqTape nextPtr tape ∗ m.Heap pa1 sa1 ∗ R_extra) post := by
  intro sp; have hcode := arm_ctx_send_code hctx
  have hvenf8 := hpl.no_veneers spqrSendCoinsAtom.id 0xf8; have hven134 := hpl.no_veneers spqrSendCoinsAtom.id 0x134
  have hsp_al : sp.toNat % 16 = 0 := bv_sub_al16 rb0.sp 0x1f80 hsp0 hsp_bnd
  have hrb_in : rb_fpb = { rb_fpb with sp := sp, x0 := sp + 0xb0#64, x8 := sp + 0x1260#64, x19 := sretPtr, x21 := sp + 0x1260#64, x26 := sp + 0x1260#64, x29 := rb0.sp - 0x60#64 } := by
    cases rb_fpb; dsimp only [sp] at *; subst_vars; rfl
  rw [hrb_in]; clear hrb_in
  have hsplit_fpb : ptsToUninit (sp + 0x190#64) (0x1f20 - 0x190) =
      (ptsToUninit (sp + 0x190#64) 0x7a0 ∗ ptsToUninit (sp + 0x930#64) 16 ∗ ptsToUninit (sp + 0x940#64) 8 ∗
        ptsToUninit (sp + 0x948#64) (0x1260 - 0x948) ∗ ptsToUninit (sp + 0x1260#64) 0x3a0 ∗ ptsToUninit (sp + 0x1600#64) 0x920) := by
    rw [ptsToUninit_add (m := 0x1470) (n := 0x920) (by decide), ptsToUninit_add (m := 0x10d0) (n := 0x3a0) (by decide),
      ptsToUninit_add (m := 0x7b8) (n := 0x1260 - 0x948) (by decide), ptsToUninit_add (m := 0x7b0) (n := 8) (by decide),
      ptsToUninit_add (m := 0x7a0) (n := 16) (by decide)]
    simp only [BitVec.add_assoc, sepConj_assoc]; rfl
  refine Reaches.mono_pre (by sep_rw [hsplit_fpb]; exact Entails.rfl) ?_
  have hfpb_bnds : (sp + 0xb0#64).toNat + 0xe0 ≤ 2 ^ 64 ∧ (sp + 0xb0#64).toNat % 8 = 0 ∧
      (sp + 0x1260#64).toNat + 0x3a0 ≤ 2 ^ 64 ∧ (sp + 0x1260#64).toNat % 8 = 0 := by
    exact ⟨bv_sub_add_bnd rb0.sp 0x1f80 0xb0 0xe0 hsp_bnd, bv_sub_add_al8 rb0.sp 0x1f80 0xb0 hsp0 hsp_bnd, bv_sub_add_bnd rb0.sp 0x1f80 0x1260 0x3a0 hsp_bnd, bv_sub_add_al8 rb0.sp 0x1f80 0x1260 hsp0 hsp_bnd⟩
  sym_call (deps.states_from_pb_ok (sp + 0xb0#64) (sp + 0x1260#64) v1Pb pa1 sa1 hex_tight)
  have hsimd3 : SimdCalleeSaved rb0 rb_ret := simdCalleeSaved_of_call (arm_simd_eq hsimd2) hcs
  refine Reaches.mono_pre (by simp only [sepExists_sepConj_left, sepExists_sepConj_right]; exact Entails.rfl) ?_
  apply Reaches.exists_left; intro pa2; apply Reaches.exists_left; intro sa2
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
    ⌜pa1 - B.statesFromPbPhys ≤ pa2 ∧ sa1 - B.statesFromPbSlots ≤ sa2⌝ ∗ _) ?_
  apply Reaches.pure_left; intro ⟨hpa2, hsa2⟩
  refine arm_merge (sp + 0xb0#64) (sp + 0x190#64) 0xe0 0x7a0 ?_
  refine arm_mat (sp + 0x930#64) 16 (hk := fun _ _ => ?_); refine arm_mat (sp + 0x940#64) 8 (hk := fun _ _ => ?_)
  cases hfpb : States.from_pb spqrPolyApi (spqrAuthApi F) v1Pb with
  | error sErr =>
    cases sErr with
    | err err0 => exact False.elim (herr err0 hfpb)
    | panic _ => dsimp only [StatesResultOwn]; exact reaches_false_elim
  | ok st0 =>
    dsimp only [StatesResultOwn]
    have hpack_vn := optVnOwn_of_split m.Block (sp + 0x30#64) stPb.versionNegotiation w0 v0 v1 v2 (bv_sub_add_bnd rb0.sp 0x1f80 0x30 48 hsp_bnd) hv0 hv1 hv2
    rw [bv_add_assoc_eq sp 0x30#64 8#64 0x38#64, bv_add_assoc_eq sp 0x30#64 24#64 0x48#64,
      bv_add_assoc_eq sp 0x30#64 32#64 0x50#64] at hpack_vn
    have h1260_bnd : (sp + 0x1260#64).toNat + 0x3a0 ≤ 2 ^ 64 := bv_sub_add_bnd rb0.sp 0x1f80 0x1260 0x3a0 hsp_bnd
    have h950_bnd : (sp + 0x950#64).toNat + 0x3a0 ≤ 2 ^ 64 := bv_sub_add_bnd rb0.sp 0x1f80 0x950 0x3a0 hsp_bnd
    have hsplit_st := Entails.trans ((statesOwn_iff_tag_and_body m.Block (sp + 0x1260#64) .full st0 h1260_bnd).1)
      (sepConj_mono_right _ (relocatable_statesBodyOwn m.Block st0 ((sp + 0x1260#64) + 8#64) (bv_sub_add_add_bnd rb0.sp 0x1f80 0x1260 8 0x398 hsp_bnd)))
    refine Reaches.mono_pre (by
      sep_rw [hpack_vn, hsplit_st]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]; exact Entails.rfl) ?_
    apply Reaches.exists_left; intro bs920; apply Reaches.exists_left; intro H920
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
      ⌜bs920.length = 0x398 ∧ (∀ dst : BitVec 64, dst.toNat + 0x398 ≤ 2 ^ 64 →
        (ptsTo dst .full bs920 ∗ H920) ⊢ StatesBodyOwn m.Block dst .full st0)⌝ ∗ _) ?_
    apply Reaches.pure_left; intro ⟨hbs920, hrec920⟩
    let b0 := bs920.take 16; let b1 := (bs920.drop 16).take 8; let b2 := (bs920.drop 16).drop 8
    have hb0 : b0.length = 16 := by simp [b0, hbs920]
    have hb1 : b1.length = 8 := by simp [b1, hbs920]
    have hb2 : b2.length = 0x380 := by simp [b2, hbs920]
    have hbs920_split : ptsTo ((sp + 0x1260#64) + 8#64) .full bs920 =
        (ptsTo (sp + 0x1268#64) .full b0 ∗ ptsTo (sp + 0x1278#64) .full b1 ∗ ptsTo (sp + 0x1280#64) .full b2) := by
      rw [bv_add_assoc_eq sp 0x1260#64 8#64 0x1268#64]
      have hs1 := ptsTo_split2 (sp + 0x1268#64) bs920 16 904 hbs920 (bv_sub_add_bnd rb0.sp 0x1f80 0x1268 920 hsp_bnd)
      have hs2 := ptsTo_split2 (sp + 0x1278#64) (bs920.drop 16) 8 896 (by simp [hbs920]) (bv_sub_add_bnd rb0.sp 0x1f80 0x1278 904 hsp_bnd)
      rw [bv_add_assoc_eq sp 0x1268#64 16#64 0x1278#64] at hs1
      rw [bv_add_assoc_eq sp 0x1278#64 8#64 0x1280#64] at hs2
      dsimp only [b0, b1, b2]; rw [hs1, hs2]
    have huninit_split : ptsToUninit (sp + 0x948#64) (0x1260 - 0x948) =
        (ptsToUninit (sp + 0x948#64) 8 ∗ ptsToUninit (sp + 0x950#64) 8 ∗ ptsToUninit (sp + 0x958#64) 16 ∗
          ptsToUninit (sp + 0x968#64) 8 ∗ ptsToUninit (sp + 0x970#64) 0x380 ∗ ptsToUninit (sp + 0xcf0#64) (0x1260 - 0xcf0)) := by
      rw [ptsToUninit_add (m := 0x3a8) (n := 0x1260 - 0xcf0) (by decide),
        ptsToUninit_add (m := 0x28) (n := 0x380) (by decide), ptsToUninit_add (m := 0x20) (n := 8) (by decide),
        ptsToUninit_add (m := 0x10) (n := 16) (by decide), ptsToUninit_add (m := 8) (n := 8) (by decide)]
      simp only [BitVec.add_assoc, sepConj_assoc]; rfl
    refine Reaches.mono_pre (by sep_rw [hbs920_split, huninit_split]; exact Entails.rfl) ?_
    refine arm_mat (sp + 0x950#64) 8 (hk := fun d0 hd0 => ?_); refine arm_mat (sp + 0x958#64) 16 (hk := fun d1 hd1 => ?_)
    refine arm_mat (sp + 0x968#64) 8 (hk := fun d2 hd2 => ?_)
    have hcmn1 := cmn1_beq_false_of_ne (statesTagWord_ne_minus1 st0)
    have h970_b : (sp + 0x970#64).toNat + 896 ≤ 2 ^ 64 := bv_sub_add_bnd rb0.sp 0x1f80 0x970 896 hsp_bnd
    have h1280_b : (sp + 0x1280#64).toNat + 896 ≤ 2 ^ 64 := bv_sub_add_bnd rb0.sp 0x1f80 0x1280 896 hsp_bnd
    sym_steps to 0x134; sym_call (arm_ctx_memcpy_ok .full b2 hpl hctx)
    have hsimd_mc : SimdCalleeSaved rb0 rb_ret := simdCalleeSaved_of_call (arm_simd_eq hsimd3) hcs
    sym_bind_regs rb138
    have hb0_s : (leBytes128 (word128OfBytesLE b0 0)).length = 16 := by simp
    have hb1_s : (leBytes64 (word64OfBytesLE b1 0)).length = 8 := by simp
    refine Reaches.mono_pre (AtomSep.sepConj_mono_right ctx (by sep_cancel; exact Entails.rfl))
      (step_send_jt_0138 F rb0 rb138 st0 _ _ d0 d1 d2 _ hctx hsp0 (by pm_omega)
        (by dsimp [rb138]; exact arm_simd_eq hsimd_mc) hb0_s hb1_s hd0 hd1 hd2 rfl rfl
        fun rbEnd hsp' hsimd' hx19' hx20' hx24' hx25' hx26' hx28' hx29' => ?_)
    have hb0_eq : leBytes128 (word128OfBytesLE b0 0) = b0 := by
      rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by pm_omega), List.drop_zero, List.take_of_length_le (by pm_omega)]
    rw [hb0_eq, show leBytes64 (word64OfBytesLE b1 0) = b1 from (bytes_eq_leBytes64 hb1).symm]
    have hpack_st : (ptsToU64 (sp + 0x950#64) .full (statesTagWord st0) ∗ ptsTo (sp + 0x958#64) .full b0 ∗
        ptsTo (sp + 0x968#64) .full b1 ∗ ptsTo (sp + 0x970#64) .full b2 ∗ H920) ⊢ StatesOwn m.Block (sp + 0x950#64) .full st0 := by
      have hj12 := ptsTo_join2 (sp + 0x968#64) b1 b2 8 896 hb1 hb2 (bv_sub_add_bnd rb0.sp 0x1f80 0x968 904 hsp_bnd)
      have hj0 := ptsTo_join2 (sp + 0x958#64) b0 (b1 ++ b2) 16 904 hb0 (by simp [hb1, hb2]) (bv_sub_add_bnd rb0.sp 0x1f80 0x958 920 hsp_bnd)
      rw [bv_add_assoc_eq sp 0x968#64 8#64 0x970#64] at hj12
      rw [bv_add_assoc_eq sp 0x958#64 16#64 0x968#64] at hj0
      have hcat : b0 ++ (b1 ++ b2) = bs920 := by dsimp only [b0, b1, b2]; rw [List.take_append_drop, List.take_append_drop]
      have hbody := hrec920 (sp + 0x958#64) (bv_sub_add_bnd rb0.sp 0x1f80 0x958 0x398 hsp_bnd)
      have hiff := (statesOwn_iff_tag_and_body m.Block (sp + 0x950#64) .full st0 h950_bnd).2
      rw [bv_add_assoc_eq sp 0x950#64 8#64 0x958#64] at hiff
      sep_rw [hj12, hj0]; rw [hcat]; sep_rw [hbody]; exact Entails.trans (by sep_perm) hiff
    refine Reaches.mono_pre (by sep_rw [hpack_st]; exact Entails.rfl) ?_; dsimp only [ptsToU64]
    refine arm_absorb (sp + 0xb0#64) (sp + 0x930#64) 0x880 16 hb0 ?_; refine arm_absorb (sp + 0xb0#64) (sp + 0x940#64) 0x890 8 hb1 ?_
    refine arm_merge (sp + 0xb0#64) (sp + 0x948#64) 0x898 8 ?_
    refine arm_absorb (sp + 0xcf0#64) (sp + 0x1260#64) (0x1260 - 0xcf0) 8 rfl ?_
    refine arm_absorb (sp + 0xcf0#64) (sp + 0x1268#64) (0x1268 - 0xcf0) 16 hb0 ?_
    refine arm_absorb (sp + 0xcf0#64) (sp + 0x1278#64) (0x1278 - 0xcf0) 8 hb1 ?_
    refine arm_absorb (sp + 0xcf0#64) (sp + 0x1280#64) (0x1280 - 0xcf0) 0x380 hb2 ?_
    refine arm_merge (sp + 0xcf0#64) (sp + 0x1600#64) (0x1600 - 0xcf0) 0x920 ?_
    exact Reaches.mono_pre (by sep_cancel)
      (hcont rbEnd st0 pa2 sa2 hfpb hsp_bnd hsp' hsimd' hx19' hx20' hx24' hx25' hx26' hx28' hx29' (by pm_omega) (by pm_omega))

end PrologueValid00f8

set_option maxHeartbeats 300000 in
private theorem send_prologue_valid_from_0050 (pa1 sa1 remPhys remSlots calleeStack : Nat)
    (rb0 rb_dec : MachineRegs) (stPb : PqRatchetState) (v1Pb : V1State) (R_extra : SepProp) {post : BitVec 64 → SepProp}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B smBuild allowOtr mkgGen allowMlKem)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hsimd1 : SimdCalleeSaved rb0 rb_dec) (hsp_dec : rb_dec.sp = rb0.sp - 0x1f80#64) (hx19_d : rb_dec.x19 = sretPtr)
    (hx21_d : rb_dec.x21 = (rb0.sp - 0x1f80#64) + 0x1260#64) (hx26_d : rb_dec.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64)
    (hx29_d : rb_dec.x29 = rb0.sp - 0x60#64) (hinner : stPb.inner = some (.v1 v1Pb))
    (hex_tight : ∃ st0, BOkTight (F := F) st0 ∧ v1Pb = st0.into_pb)
    (herr : ∀ err0, States.from_pb spqrPolyApi (spqrAuthApi F) v1Pb = .error (.err err0) → False)
    (hpa1 : B.statesFromPbPhys + remPhys ≤ pa1) (hsa1 : B.statesFromPbSlots + remSlots ≤ sa1)
    (hstack_fpb : B.statesFromPbStack ≤ calleeStack)
    (hcont : PrologueArmCont ctx m F sretPtr stateHdrPtr nextPtr dqState dqTape stateBs tape remPhys remSlots calleeStack rb0 stPb v1Pb R_extra post) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0050#64)
      (ctx ∗ regsOwn rb_dec ∗ StackBelow sp calleeStack ∗ ptsToUninit sp 0x1260 ∗
        PqRatchetStatePBOwn m.Block (sp + 0x1260#64) .full stPb ∗ ptsToUninit (sp + 0x13c0#64) 0xb60 ∗
        SavedCalleeRegsOwn (rb0.sp - 0x60#64) rb0 ∗ ptsToUninit sretPtr 0x48 ∗
        RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
        CoinsState pl dqTape nextPtr tape ∗ m.Heap pa1 sa1 ∗ R_extra) post := by
  intro sp; have hcode := arm_ctx_send_code hctx; have hven98 := hpl.no_veneers spqrSendCoinsAtom.id 0x98
  have hsp_al : sp.toNat % 16 = 0 := bv_sub_al16 rb0.sp 0x1f80 hsp0 hsp_bnd
  have hrb_d : rb_dec = { rb_dec with sp := sp, x19 := sretPtr, x21 := sp + 0x1260#64, x26 := sp + 0x1260#64, x29 := rb0.sp - 0x60#64 } := by
    cases rb_dec; dsimp only [sp] at *; subst_vars; rfl
  rw [hrb_d]; clear hrb_d; dsimp only [PqRatchetStatePBOwn]
  have hsplit_tmp : ptsToUninit sp 0x1260 = (ptsToUninit sp 0x30 ∗ ptsToUninit (sp + 0x30#64) 8 ∗
      ptsToUninit (sp + 0x38#64) 16 ∗ ptsToUninit (sp + 0x48#64) 8 ∗ ptsToUninit (sp + 0x50#64) 0x140 ∗
      ptsToUninit (sp + 0x190#64) 16 ∗ ptsToUninit (sp + 0x1a0#64) 8 ∗ ptsToUninit (sp + 0x1a8#64) (0x1260 - 0x1a8)) := by
    rw [ptsToUninit_add (m := 0x1a8) (n := 0x1260 - 0x1a8) (by decide),
      ptsToUninit_add (m := 0x1a0) (n := 8) (by decide), ptsToUninit_add (m := 0x190) (n := 16) (by decide),
      ptsToUninit_add (m := 0x50) (n := 0x140) (by decide), ptsToUninit_add (m := 0x48) (n := 8) (by decide),
      ptsToUninit_add (m := 0x38) (n := 16) (by decide), ptsToUninit_add (m := 0x30) (n := 8) (by decide)]
    simp only [sepConj_assoc]
  refine Reaches.mono_pre (by
    sep_rw [hsplit_tmp, optVnOwn_to_split m.Block (sp + 0x1260#64) stPb.versionNegotiation (bv_sub_add_bnd rb0.sp 0x1f80 0x1260 48 hsp_bnd)]
    simp only [sepExists_sepConj_left]; exact Entails.rfl) ?_
  apply Reaches.exists_left; intro w0; apply Reaches.exists_left; intro v0
  apply Reaches.exists_left; intro v1; apply Reaches.exists_left; intro v2
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
    ⌜(sp + 0x1260#64).toNat + 0x160 ≤ 2 ^ 64⌝ ∗
    (⌜w0 ≠ nicheMinus2Word ∧ v0.length = 16 ∧ v1.length = 8 ∧ v2.length = 16⌝ ∗ _)) ?_
  apply Reaches.pure_left; intro _; apply Reaches.pure_left; intro ⟨hw0_ne, hv0, hv1, hv2⟩
  have hrel320 := ((relocatable_ptsTo v2 hv2).seq
    ((relocatable_optChainPBOwn m.Block stPb.chain).seq (relocatable_optPqRatchetInnerPBOwn m.Block stPb.inner)))
    (sp + 0x1280#64) (bv_sub_add_bnd rb0.sp 0x1f80 0x1280 320 hsp_bnd)
  dsimp only at hrel320
  refine Reaches.mono_pre (by
    rw [bv_add_assoc_eq sp 0x1260#64 32#64 0x1280#64,
      bv_add_add_eq sp 0x1260#64 0x30#64 0x1280#64 (BitVec.ofNat 64 16),
      bv_add_add3_eq sp 0x1260#64 0x80#64 0x1280#64 (BitVec.ofNat 64 16) (BitVec.ofNat 64 80),
      bv_add_assoc_eq sp 0x1260#64 8#64 0x1268#64,
      bv_add_assoc_eq sp 0x1260#64 24#64 0x1278#64]
    sep_rw [hrel320]; simp only [sepExists_sepConj_left]; exact Entails.rfl) ?_
  apply Reaches.exists_left; intro bs320; apply Reaches.exists_left; intro H320
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
    ⌜bs320.length = 16 + (80 + 224) ∧ (∀ dst : BitVec 64, dst.toNat + (16 + (80 + 224)) ≤ 2 ^ 64 →
      (ptsTo dst .full bs320 ∗ H320) ⊢ ptsTo dst .full v2 ∗ OptChainPBOwn m.Block (dst + BitVec.ofNat 64 16) .full stPb.chain ∗
        OptPqRatchetInnerPBOwn m.Block ((dst + BitVec.ofNat 64 16) + BitVec.ofNat 64 80) .full stPb.inner)⌝ ∗ _) ?_
  apply Reaches.pure_left; intro ⟨hbs320, hrec320⟩
  refine arm_mat (sp + 0x190#64) 16 (hk := fun _ _ => ?_); refine arm_mat (sp + 0x1a0#64) 8 (hk := fun _ _ => ?_)
  have hcmn2 := cmn2_bne_of_ne hw0_ne
  have h50_b : (sp + 0x50#64).toNat + 320 ≤ 2 ^ 64 := bv_sub_add_bnd rb0.sp 0x1f80 0x50 320 hsp_bnd
  have h1280_b2 : (sp + 0x1280#64).toNat + 320 ≤ 2 ^ 64 := bv_sub_add_bnd rb0.sp 0x1f80 0x1280 320 hsp_bnd
  have hv0_eq : leBytes128 (word128OfBytesLE v0 0) = v0 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by pm_omega), List.drop_zero, List.take_of_length_le (by pm_omega)]
  have hv1_eq : leBytes64 (word64OfBytesLE v1 0) = v1 := (bytes_eq_leBytes64 hv1).symm
  sym_steps to 0x98; sym_call (arm_ctx_memcpy_ok .full bs320 hpl hctx)
  have hsimd2 : SimdCalleeSaved rb0 rb_ret := simdCalleeSaved_of_call (arm_simd_eq hsimd1) hcs
  have hout320 := hrec320 (sp + 0x50#64) (bv_sub_add_bnd rb0.sp 0x1f80 0x50 320 hsp_bnd)
  rw [bv_add_assoc_eq sp 0x50#64 (BitVec.ofNat 64 16) 0x60#64,
    bv_add_assoc_eq sp 0x60#64 (BitVec.ofNat 64 80) 0xb0#64] at hout320
  refine Reaches.mono_pre (by sep_rw [hout320]; exact Entails.rfl) ?_; dsimp only [ptsToU64]
  refine arm_absorb (sp + 0x1a8#64) (sp + 0x1260#64) (0x1260 - 0x1a8) 8 rfl ?_
  refine arm_absorb (sp + 0x1a8#64) (sp + 0x1268#64) (0x1268 - 0x1a8) 16 hv0 ?_
  refine arm_absorb (sp + 0x1a8#64) (sp + 0x1278#64) (0x1278 - 0x1a8) 8 hv1 ?_
  refine arm_absorb (sp + 0x1a8#64) (sp + 0x1280#64) (0x1280 - 0x1a8) 320 hbs320 ?_
  refine arm_merge (sp + 0x1a8#64) (sp + 0x13c0#64) (0x13c0 - 0x1a8) 0xb60 ?_
  refine arm_mat (sp + 0x30#64) 8 (hk := fun _ _ => ?_); refine arm_mat (sp + 0x38#64) 16 (hk := fun _ _ => ?_)
  refine arm_mat (sp + 0x48#64) 8 (hk := fun _ _ => ?_)
  rw [hv0_eq, hv1_eq, hinner]; dsimp only [OptPqRatchetInnerPBOwn]
  refine Reaches.mono_pre (by
    sep_rw [v1StatePBOwn_peek_head m.Block (sp + 0xb0#64) v1Pb]; simp only [sepExists_sepConj_left]; exact Entails.rfl) ?_
  apply Reaches.exists_left; intro wInner; apply Reaches.exists_left; intro Rv1
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
    ⌜wInner ≠ nicheMinus3Word ∧ ((ptsToU64 (sp + 0xb0#64) .full wInner ∗ Rv1) ⊢ V1StatePBOwn m.Block (sp + 0xb0#64) .full v1Pb)⌝ ∗ _) ?_
  apply Reaches.pure_left; intro ⟨hwInner_ne, hrec_v1⟩
  have hcmn3 := cmn3_bne_of_ne hwInner_ne; sym_steps to 0xf8
  rw [hv0_eq, hv1_eq, show ptsTo (sp + 0x30#64) .full (leBytes64 w0) = ptsToU64 (sp + 0x30#64) .full w0 from rfl]
  refine Reaches.mono_pre (by sep_rw [hrec_v1]; exact Entails.rfl) ?_
  refine arm_forget (sp + 0x190#64) 16 hv0 ?_; refine arm_absorb (sp + 0x190#64) (sp + 0x1a0#64) 16 8 hv1 ?_
  refine arm_merge (sp + 0x190#64) (sp + 0x1a8#64) 24 (0x1f20 - 0x1a8) ?_; sym_bind_regs rbFpb
  exact Reaches.mono_pre (by sep_cancel)
    (send_prologue_valid_from_00f8 m F K B sretPtr stateHdrPtr nextPtr dqState dqTape stateBs tape
      pa1 sa1 remPhys remSlots calleeStack rb0 rbFpb stPb v1Pb w0 v0 v1 v2 R_extra hpl hctx deps
      hsp0 hsp_bnd (by dsimp [rbFpb]; exact arm_simd_eq hsimd2) rfl rfl rfl rfl rfl rfl rfl
      hv0 hv1 hv2 hex_tight herr hpa1 hsa1 hstack_fpb hcont)

set_option maxHeartbeats 300000 in
/-- Shared `0x0000..0x0174` prologue for valid `(stPb, v1Pb)` states (`spqrDecodeState = .ok stPb`,
`stPb.inner = some (.v1 v1Pb)`). -/
theorem send_prologue_valid_0000_to_0174 (pa0 sa0 remPhys remSlots calleeStack cap : Nat)
    (rb0 : MachineRegs) (stPb : PqRatchetState) (v1Pb : V1State) (R_extra : SepProp) {post : BitVec 64 → SepProp}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B smBuild allowOtr mkgGen allowMlKem)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hcap : 0x1f80 + calleeStack ≤ cap) (hx0 : rb0.x0 = sretPtr) (hx1 : rb0.x1 = stateHdrPtr)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x48 ≤ 2 ^ 64)
    (hhdr_al : stateHdrPtr.toNat % 8 = 0) (hhdr_bnd : stateHdrPtr.toNat + 24 ≤ 2 ^ 64)
    (hbs_len : stateBs.length ≤ 300000) (htight : TopStateTight F K stateBs)
    (hdec : spqrDecodeState stateBs = .ok stPb) (hinner : stPb.inner = some (.v1 v1Pb))
    (herr : ∀ err0, States.from_pb spqrPolyApi (spqrAuthApi F) v1Pb = .error (.err err0) → False)
    (hpa : B.decodeStatePhys stateBs.length + B.statesFromPbPhys + remPhys ≤ pa0)
    (hsa : B.decodeStateSlots stateBs.length + B.statesFromPbSlots + remSlots ≤ sa0)
    (hstack_dec : B.decodeStateStack ≤ calleeStack) (hstack_fpb : B.statesFromPbStack ≤ calleeStack)
    (hcont : PrologueArmCont ctx m F sretPtr stateHdrPtr nextPtr dqState dqTape stateBs tape remPhys remSlots calleeStack rb0 stPb v1Pb R_extra post) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗ ptsToUninit sretPtr 0x48 ∗
        RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
        CoinsState pl dqTape nextPtr tape ∗ m.Heap pa0 sa0 ∗ R_extra) post := by
  have hcode := arm_ctx_send_code hctx; have hven4c := hpl.no_veneers spqrSendCoinsAtom.id 0x4c
  refine Reaches.mono_pre (by
    sep_rw [AtomSep.stackBelow_shrink (sp := rb0.sp) (need := 0x1f80 + calleeStack) (cap := cap) hcap,
      stackBelow_sp_bound rb0.sp (0x1f80 + calleeStack)]
    sep_frame; exact Entails.rfl : _ ⊢ ⌜0x1f80 + calleeStack ≤ rb0.sp.toNat⌝ ∗ _) ?_
  apply Reaches.pure_left; intro hsp_bnd
  let sp := rb0.sp - 0x1f80#64; let sp1 := rb0.sp - 0x60#64
  have hsp_al : sp.toNat % 16 = 0 := bv_sub_al16 rb0.sp 0x1f80 hsp0 hsp_bnd
  have halloc : StackBelow rb0.sp (0x1f80 + calleeStack) ⊢
      StackBelow sp calleeStack ∗ ptsToUninit sp 8 ∗ ptsToUninit (sp + 8#64) 0xf18 ∗
      ptsToUninit (sp + 0xf20#64) 8 ∗ ptsToUninit (sp + 0xf28#64) 0x338 ∗
      ptsToUninit (sp + 0x1260#64) 0x160 ∗ ptsToUninit (sp + 0x13c0#64) 0xb60 ∗
      ptsToUninit sp1 16 ∗ ptsToUninit (sp1 + 16#64) 16 ∗ ptsToUninit (sp1 + 32#64) 16 ∗
      ptsToUninit (sp1 + 48#64) 16 ∗ ptsToUninit (sp1 + 64#64) 16 ∗ ptsToUninit (sp1 + 80#64) 16 := by
    refine Entails.trans (stackBelow_alloc (sp := rb0.sp) (cap := 0x1f80 + calleeStack) (frame := 0x1f80) (by pm_omega)) ?_
    apply pure_sepConj_elim_left; intro _
    rw [show (0x1f80 + calleeStack) - 0x1f80 = calleeStack by pm_omega,
      show rb0.sp - BitVec.ofNat 64 0x1f80 = sp from rfl, ptsToUninit_add (m := 0x1f20) (n := 0x60) (by decide),
      bv_sub_add_eq_sub rb0.sp 0x1f80#64 (BitVec.ofNat 64 0x1f20) 0x60#64,
      ptsToUninit_add (m := 0x13c0) (n := 0xb60) (by decide), ptsToUninit_add (m := 0x1260) (n := 0x160) (by decide),
      ptsToUninit_add (m := 0xf28) (n := 0x338) (by decide), ptsToUninit_add (m := 0xf20) (n := 8) (by decide),
      ptsToUninit_add (m := 8) (n := 0xf18) (by decide), ptsToUninit_add (addr := sp1) (m := 80) (n := 16) (by decide),
      ptsToUninit_add (addr := sp1) (m := 64) (n := 16) (by decide), ptsToUninit_add (addr := sp1) (m := 48) (n := 16) (by decide),
      ptsToUninit_add (addr := sp1) (m := 32) (n := 16) (by decide), ptsToUninit_add (addr := sp1) (m := 16) (n := 16) (by decide)]
    sep_perm
  refine Reaches.mono_pre (by sep_rw [halloc]; exact Entails.rfl) ?_
  refine arm_mat sp1 16 (hk := fun _ _ => ?_); refine arm_mat (sp1 + 16#64) 16 (hk := fun _ _ => ?_)
  refine arm_mat (sp1 + 32#64) 16 (hk := fun _ _ => ?_); refine arm_mat (sp1 + 48#64) 16 (hk := fun _ _ => ?_)
  refine arm_mat (sp1 + 64#64) 16 (hk := fun _ _ => ?_); refine arm_mat (sp1 + 80#64) 16 (hk := fun _ _ => ?_)
  refine arm_mat (sp + 0xf20#64) 8 (hk := fun _ _ => ?_); refine arm_mat sp 8 (hk := fun _ _ => ?_)
  have hrb0_regs : regsOwn rb0 = regsOwn { rb0 with x0 := sretPtr, x1 := stateHdrPtr } := by
    cases rb0; dsimp only at hx0 hx1 ⊢; subst hx0 hx1; rfl
  dsimp only [sp, sp1]; rw [hrb0_regs]; sym_steps to 0x4c
  have hsave := pack_savedCalleeRegs (rb0.sp - 0x60#64) rb0
  rw [bv_sub3_eq_sub rb0.sp 96#64 4096#64 3872#64 0x1f80#64]
  rw [show rb0.sp - 0x1f80#64 = sp from rfl]
  refine Reaches.mono_pre (by sep_rw [hsave]; exact Entails.rfl) ?_
  refine arm_forget sp 8 rfl ?_; refine arm_merge sp (sp + 8#64) 8 0xf18 ?_
  refine arm_absorb sp (sp + 0xf20#64) 0xf20 8 rfl ?_; refine arm_merge sp (sp + 0xf28#64) 0xf28 0x338 ?_
  have hdec_bnd : (sp + 0x1260#64).toNat + 0x160 ≤ 2 ^ 64 ∧ (sp + 0x1260#64).toNat % 8 = 0 := by
    exact ⟨bv_sub_add_bnd rb0.sp 0x1f80 0x1260 0x160 hsp_bnd, bv_sub_add_al8 rb0.sp 0x1f80 0x1260 hsp0 hsp_bnd⟩
  have hbs_lt30 : stateBs.length < 2 ^ 30 := by pm_omega
  sym_call (deps.decode_state_ok stateHdrPtr (sp + 0x1260#64) dqState stateBs pa0 sa0 hbs_len htight)
  have hsimd1 : SimdCalleeSaved rb0 rb_ret :=
    simdCalleeSaved_of_call (arm_simd_eq (simdCalleeSaved_refl rb0)) hcs
  refine Reaches.mono_pre (by simp only [sepExists_sepConj_left, sepExists_sepConj_right]; exact Entails.rfl) ?_
  apply Reaches.exists_left; intro pa1; apply Reaches.exists_left; intro sa1
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
    ⌜pa0 - B.decodeStatePhys stateBs.length ≤ pa1 ∧ sa0 - B.decodeStateSlots stateBs.length ≤ sa1⌝ ∗ _) ?_
  apply Reaches.pure_left; intro ⟨hpa1, hsa1⟩
  rw [hdec]; dsimp only [PqRatchetStateResultOwn]; sym_bind_regs rbDec
  exact Reaches.mono_pre (by sep_cancel)
    (send_prologue_valid_from_0050 m F K B sretPtr stateHdrPtr nextPtr dqState dqTape stateBs tape
      pa1 sa1 remPhys remSlots calleeStack rb0 rbDec stPb v1Pb R_extra hpl hctx deps
      hsp0 hsp_bnd (by dsimp [rbDec]; exact arm_simd_eq hsimd1)
      rfl rfl rfl rfl rfl hinner (topStateTight_v1Pb_exists_tight htight hdec hinner) herr (by pm_omega) (by pm_omega) hstack_fpb hcont)

end PrologueValid

/-! ## 3. `SampleNTT` Divergence Propagation (`spqr_send_coins_stuck`) -/

private theorem split_64_into_4x16 (xs : List (BitVec 8)) (h : xs.length = 64) :
    ∃ x0 x1 x2 x3 : List (BitVec 8),
      x0.length = 16 ∧ x1.length = 16 ∧ x2.length = 16 ∧ x3.length = 16 ∧ xs = x0 ++ (x1 ++ (x2 ++ x3)) := by
  refine ⟨xs.take 16, (xs.drop 16).take 16, (xs.drop 32).take 16, xs.drop 48,
    by simp [h], by simp [h], by simp [h], by simp [h], ?_⟩
  have c1 := (List.take_append_drop 16 xs).symm; have c2 := (List.take_append_drop 16 (xs.drop 16)).symm
  have c3 := (List.take_append_drop 16 (xs.drop 32)).symm
  rw [List.drop_drop] at c2 c3; conv => lhs; rw [c1, c2, c3]

private theorem ptsTo64_split_4x16 (p : BitVec 64) {xs x0 x1 x2 x3 : List (BitVec 8)}
    (h0 : x0.length = 16) (h1 : x1.length = 16) (h2 : x2.length = 16) (h3 : x3.length = 16) (hcat : xs = x0 ++ (x1 ++ (x2 ++ x3))) :
    ptsTo p .full xs = (ptsTo p .full x0 ∗ ptsTo (p + 16#64) .full x1 ∗ ptsTo (p + 32#64) .full x2 ∗ ptsTo (p + 48#64) .full x3) := by
  subst hcat; rw [ptsTo_append (by simp [h0, h1, h2, h3]), h0, ptsTo_append (by simp [h1, h2, h3]), h1,
      ptsTo_append (by simp [h2, h3]), h2]; simp only [BitVec.add_assoc]; rfl

set_option maxHeartbeats 300000 in
theorem send_arm_keys_unsampled_reaches_extStuck {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (F : ShaCompress) (K : MlKem) (m : MallocngIface onExit pl)
    (B : CliSpqrSendBudgets) {smBuild : SignalMessageBuilder} {allowOtr : Prop} {mkgGen : MkgGenerator} {allowMlKem : Prop} (sretPtr nextPtr : BitVec 64) (dqTape : Dfrac) (tape : List (BitVec 8))
    (calleeStack : Nat) (rb0 rb : MachineRegs)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled (spqrAuthApi F))
    (R_frame : SepProp) (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B smBuild allowOtr mkgGen allowMlKem)
    (hmlkem : allowMlKem)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_cap : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hsn_80 : 80 ≤ calleeStack) (hsn_fs : B.mlkemFromSeedStack ≤ calleeStack)
    (hdiv : ¬ Mlkem768FromSeedTerminates ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩)
    (hsp_eq : rb.sp = rb0.sp - 0x1f80#64) (hx19 : rb.x19 = sretPtr)
    (hx24 : rb.x24 = (rb0.sp - 0x1f80#64) + 0x950#64) (hx25 : rb.x25 = (rb0.sp - 0x1f80#64) + 0x550#64)
    (hx26 : rb.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64) (hx28 : rb.x28 = (rb0.sp - 0x1f80#64) + 0x1060#64) (hx29 : rb.x29 = rb0.sp - 0x60#64) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0178#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp calleeStack ∗ StatesOwn m.Block (sp + 0x950#64) .full (.keysUnsampled s) ∗
        ptsToUninit (sp + 0xcf0#64) (0x1f20 - 0xcf0) ∗ CoinsState pl dqTape nextPtr tape ∗ R_frame)
      (SampleNttStuckPost pl) := by
  intro sp; have hcode := ctx_send_code hctx; have hsp_al16 : sp.toNat % 16 = 0 := bv_sub_al16 rb0.sp 0x1f80 hsp_al hsp_cap
  have hven_cf := hpl.no_veneers spqrSendCoinsAtom.id 0x01bc; have hven_fs := hpl.no_veneers spqrSendCoinsAtom.id 0x01f0
  dsimp only [StatesOwn, UnchunkedKeysUnsampledOwn]
  refine Reaches.mono_pre (by simp only [sepExists_sepConj_left, sepExists_sepConj_right]; exact Entails.rfl) ?_
  apply Reaches.exists_left; intro tail864
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
    ⌜(sp + 0x950#64).toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail864.length = 864⌝ ∗ (⌜(sp + 0x950#64 + 8#64).toNat + 0x38 ≤ 2 ^ 64⌝ ∗ _)) ?_
  apply Reaches.pure_left; intro _; apply Reaches.pure_left; intro _
  rw [bv_add_assoc_eq sp 0x950#64 8#64 0x958#64, bv_add_assoc_eq sp 0x958#64 0x30#64 0x988#64]
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
    AuthenticatorOwn m.Block (sp + 0x958#64) .full s.uc.auth ∗ _)
    (sepConj_mono (authenticatorOwn_to_chunks m.Block (sp + 0x958#64) s.uc.auth) Entails.rfl)) ?_
  iterate 4 (rw [sepExists_sepConj_left]; refine Reaches.exists_left fun _ => ?_)
  dsimp only; rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨_, ha0_len, ha1_len, ha2_len⟩ => ?_
  rw [bv_add_assoc_eq sp 0x958#64 16#64 0x968#64, bv_add_assoc_eq sp 0x958#64 32#64 0x978#64]
  have hcarve_cf0 : ptsToUninit (sp + 0xcf0#64) (0x1f20 - 0xcf0) =
      (ptsToUninit (sp + 0xcf0#64) (0xfd8 - 0xcf0) ∗ ptsToUninit (sp + 0xfd8#64) 8 ∗
       ptsToUninit (sp + 0xfe0#64) (0x1060 - 0xfe0) ∗ ptsToUninit (sp + 0x1060#64) 64 ∗
       ptsToUninit (sp + 0x10a0#64) (0x1260 - 0x10a0) ∗ ptsToUninit (sp + 0x1260#64) 2400 ∗
       ptsToUninit (sp + 0x1bc0#64) 32 ∗ ptsToUninit (sp + 0x1be0#64) 56 ∗
       ptsToUninit (sp + 0x1c18#64) (0x1d70 - 0x1c18) ∗ ptsToUninit (sp + 0x1d70#64) 64 ∗
       ptsToUninit (sp + 0x1db0#64) (0x1f20 - 0x1db0)) := by
    conv => lhs; rw [show (0x1f20 - 0xcf0 : Nat) = (0xfd8 - 0xcf0) + (8 + ((0x1060 - 0xfe0) + (64 + ((0x1260 - 0x10a0) + (2400 + (32 + (56 + ((0x1d70 - 0x1c18) + (64 + (0x1f20 - 0x1db0)))))))))) by decide]
    repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  rw [hcarve_cf0]
  refine reaches_materialize_pull (sp + 0xfd8#64) 8 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x1be0#64) 16 (by rw [ptsToUninit_add (addr := sp + 0x1be0#64) (m := 16) (n := 40) (by decide)]; sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x1bf0#64) 16 (by rw [bv_add_assoc_eq sp 0x1be0#64 16#64 0x1bf0#64, ptsToUninit_add (addr := sp + 0x1bf0#64) (m := 16) (n := 24) (by decide)]; sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x1c00#64) 16 (by rw [bv_add_assoc_eq sp 0x1bf0#64 16#64 0x1c00#64, ptsToUninit_add (addr := sp + 0x1c00#64) (m := 16) (n := 8) (by decide)]; sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x1c10#64) 8 (by rw [bv_add_assoc_eq sp 0x1c00#64 16#64 0x1c10#64]; sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x1d70#64) 16 (by rw [ptsToUninit_add (addr := sp + 0x1d70#64) (m := 16) (n := 48) (by decide)]; sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x1d80#64) 16 (by rw [bv_add_assoc_eq sp 0x1d70#64 16#64 0x1d80#64, ptsToUninit_add (addr := sp + 0x1d80#64) (m := 16) (n := 32) (by decide)]; sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x1d90#64) 16 (by rw [bv_add_assoc_eq sp 0x1d80#64 16#64 0x1d90#64, ptsToUninit_add (addr := sp + 0x1d90#64) (m := 16) (n := 16) (by decide)]; sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x1da0#64) 16 (by rw [bv_add_assoc_eq sp 0x1d90#64 16#64 0x1da0#64]; sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x1060#64) 16 (by rw [ptsToUninit_add (addr := sp + 0x1060#64) (m := 16) (n := 48) (by decide)]; sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x1070#64) 16 (by rw [bv_add_assoc_eq sp 0x1060#64 16#64 0x1070#64, ptsToUninit_add (addr := sp + 0x1070#64) (m := 16) (n := 32) (by decide)]; sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x1080#64) 16 (by rw [bv_add_assoc_eq sp 0x1070#64 16#64 0x1080#64, ptsToUninit_add (addr := sp + 0x1080#64) (m := 16) (n := 16) (by decide)]; sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x1090#64) 16 (by rw [bv_add_assoc_eq sp 0x1080#64 16#64 0x1090#64]; sep_cancel; exact Entails.rfl) fun _ _ => ?_
  have hrb_in :
      rb = { rb with sp := sp, x19 := sretPtr, x24 := sp + 0x950#64, x25 := sp + 0x550#64, x26 := sp + 0x1260#64, x28 := sp + 0x1060#64, x29 := rb0.sp - 0x60#64 } := by
    cases rb; dsimp only [sp] at *; subst_vars; rfl
  rw [hrb_in]; clear hrb_in; sym_steps; let z16 := leBytes128 0#128
  have hz64_join : (ptsTo (sp + 0x1d70#64) .full z16 ∗ ptsTo (sp + 0x1d80#64) .full z16 ∗
       ptsTo (sp + 0x1d90#64) .full z16 ∗ ptsTo (sp + 0x1da0#64) .full z16) = ptsTo (sp + 0x1d70#64) .full (List.replicate 64 0#8) := by
    have hz_len : z16.length = 16 := AtomSep.Pure.leBytes128_length 0#128
    have hz2_len : (z16 ++ z16).length = 32 := by simp [hz_len]
    have hz3_len : (z16 ++ z16 ++ z16).length = 48 := by simp [hz_len]
    rw [show List.replicate 64 (0#8 : BitVec 8) = z16 ++ z16 ++ z16 ++ z16 by decide,
        ptsTo_append (by rw [hz3_len, hz_len]; decide), hz3_len, ptsTo_append (by rw [hz2_len, hz_len]; decide), hz2_len,
        ptsTo_append (by rw [hz_len]; decide), hz_len,
        bv_add_assoc_eq sp 0x1d70#64 (BitVec.ofNat 64 16) 0x1d80#64,
        bv_add_assoc_eq sp 0x1d70#64 (BitVec.ofNat 64 32) 0x1d90#64,
        bv_add_assoc_eq sp 0x1d70#64 (BitVec.ofNat 64 48) 0x1da0#64, sepConj_assoc, sepConj_assoc]
  have h1d70_top : (sp + 0x1d70#64).toNat + 64 ≤ 2 ^ 64 := bv_sub_add_bnd rb0.sp 0x1f80 0x1d70 64 hsp_cap
  sep_rw [Entails.of_eq hz64_join]
  sym_call (ctx_coins_fill_drop_ok (onExit := onExit) dqTape (sp + 0x1d70#64) nextPtr (List.replicate 64 0#8) tape hpl hctx)
  let seedBs := (coinsDraw tape 64).1; have hseed_len : seedBs.length = 64 := coinsDraw_fst_length tape 64
  obtain ⟨s0, s1, s2, s3, hls0, hls1, hls2, hls3, hseed_cat⟩ := split_64_into_4x16 seedBs hseed_len
  have hseed_1d70 := ptsTo64_split_4x16 (sp + 0x1d70#64) hls0 hls1 hls2 hls3 hseed_cat
  simp only [BitVec.add_assoc, show (0x1d70#64 : BitVec 64) + 16#64 = 0x1d80#64 from rfl,
    show (0x1d70#64 : BitVec 64) + 32#64 = 0x1d90#64 from rfl, show (0x1d70#64 : BitVec 64) + 48#64 = 0x1da0#64 from rfl] at hseed_1d70
  sep_rw [Entails.of_eq hseed_1d70]; sym_steps to 0x01f0
  rw [leBytes128_word128_exact hls0, leBytes128_word128_exact hls1, leBytes128_word128_exact hls2, leBytes128_word128_exact hls3]
  have hseed_1060 := (ptsTo64_split_4x16 (sp + 0x1060#64) hls0 hls1 hls2 hls3 hseed_cat).symm
  simp only [BitVec.add_assoc, show (0x1060#64 : BitVec 64) + 16#64 = 0x1070#64 from rfl,
    show (0x1060#64 : BitVec 64) + 32#64 = 0x1080#64 from rfl, show (0x1060#64 : BitVec 64) + 48#64 = 0x1090#64 from rfl] at hseed_1060
  sep_rw [Entails.of_eq hseed_1060]; sym_bind_regs rb1f0
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢ ctx ∗ regsOwn rb1f0 ∗ _) (step_atom_call26_enter (rb := rb1f0)
    (r := { offset := 0x01f0, kind := .call26, target := .sym mlkemFromSeedSym false, addend := 0 })
    hcode (by decide) (by decide) (by decide) rfl hven_fs (by decide) (by decide) ?_)
  sym_bind_regs rb'
  have hcall := deps.mlkem_from_seed_stuck hmlkem rb' (sp + 0x1060#64) (sp + 0x1260#64) .full
    ⟨seedBs, hseed_len⟩ calleeStack hsp_al16 hsn_fs rfl rfl hdiv
    (bv_sub_add_bnd rb0.sp 0x1f80 0x1060 64 hsp_cap) (bv_sub_add_bnd rb0.sp 0x1f80 0x1260 2400 hsp_cap)
  have hsp_rb' : rb'.sp = sp := rfl
  exact Reaches.mono_post (fun pc' => sampleNttStuckPost_absorb pl pc' _)
    (Reaches.mono_pre (by rw [hsp_rb']; dsimp only [seedBs]; sep_frame; exact Entails.rfl) (Reaches.frame _ hcall))

theorem send_arm_header_received_reaches_extStuck {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (F : ShaCompress) (K : MlKem) (m : MallocngIface onExit pl)
    (B : CliSpqrSendBudgets) {smBuild : SignalMessageBuilder} {allowOtr : Prop} {mkgGen : MkgGenerator} {allowMlKem : Prop} (callocStack hookStack : Nat) (abortPre : SepProp)
    (nextPtr : BitVec 64) (dqTape : Dfrac) (tape : List (BitVec 8)) (pa2 sa2 calleeStack : Nat) (rb0 rb : MachineRegs)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived spqrPolyApi (spqrAuthApi F))
    (R_frame : SepProp) (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (deps : CliSpqrSendExtDeps onExit pl ctx m F K B smBuild allowOtr mkgGen allowMlKem)
    (pdeps : CliSpqrSendPanicExtDeps onExit pl ctx m F B callocStack hookStack abortPre allowOtr allowMlKem)
    (hmlkem : allowMlKem)
    (hsp_eq : rb.sp = rb0.sp - 0x1f80#64) (hsp_al : rb0.sp.toNat % 16 = 0)
    (hsp_cap : 0x1f80 + calleeStack ≤ rb0.sp.toNat) (hsimd0 : SimdCalleeSaved rb0 rb)
    (hx24 : rb.x24 = (rb0.sp - 0x1f80#64) + 0x950#64) (hx26 : rb.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64)
    (hx29 : rb.x29 = rb0.sp - 0x60#64) (hhdr_len : s.uc.hdr.length = 64) (hdiv : ¬ Mlkem768Encaps1Terminates s.uc.hdr)
    (hpa_req : headerReceivedStuckPhys ≤ pa2) (hsa_req : headerReceivedStuckSlots ≤ sa2)
    (hsn_80 : 80 ≤ calleeStack) (hsn_cz : Nat.max 48 callocStack ≤ calleeStack)
    (hsn_ec : B.mlkemEncaps1Stack ≤ calleeStack) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0524#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x1f80#64) calleeStack ∗
       StatesOwn m.Block ((rb0.sp - 0x1f80#64) + 0x950#64) .full (.headerReceived s) ∗
       ptsToUninit ((rb0.sp - 0x1f80#64) + 0xcf0#64) (0x1f20 - 0xcf0) ∗
       CoinsState pl dqTape nextPtr tape ∗ m.Heap pa2 sa2 ∗ R_frame)
      (SampleNttStuckPost pl) := by
  let sp := rb0.sp - 0x1f80#64
  have hcode := ctx_send_code hctx; have hven_ec := hpl.no_veneers spqrSendCoinsAtom.id 0x05d4
  have hsp_al16 : sp.toNat % 16 = 0 := bv_sub_al16 rb0.sp 0x1f80 hsp_al hsp_cap
  refine header_received_to_05d4 F m nextPtr dqTape tape pa2 sa2 calleeStack CALLOC_ALLZEROP_ZERO_MAX callocStack
    rb0 rb s R_frame hpl hctx hrt_ctx deps.runtime (by decide) pdeps.calloc_ok hsp_eq hsp_al hsp_cap hsimd0
    hx24 hx26 hx29 hhdr_len hpa_req hsa_req hsn_80 hsn_cz
    fun rb5d4 esPtr ssPtr hdrPtr hdrCap _ _ _ _ _
      hsp5 _ hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx8
      _ _ _ _ _ _ _ _ _ _ _ _ _ hhdr_ge _ _ hhdr_bnd _ hes_bnd _ hss_bnd => ?_
  refine step_atom_call26_enter (r := { offset := 0x05d4, kind := .call26, target := .sym mlkemEncaps1Sym false, addend := 0 })
    hcode (by decide) (by decide) (by decide) rfl hven_ec (by decide) (by decide) ?_
  sym_bind_regs rb'
  let rand : List.Vector (BitVec 8) 32 := ⟨(coinsDraw tape 32).1, coinsDraw_fst_length tape 32⟩
  have hsp_rb' : rb'.sp = sp := hsp5
  have hcall := deps.mlkem_encaps1_stuck hmlkem rb' hdrPtr (sp + 0x1d70#64) esPtr ssPtr (sp + 0x1260#64)
    .full .full s.uc.hdr rand calleeStack
    (by rw [hsp_rb']; exact hsp_al16) hsn_ec hx0
    (by change rb5d4.x1 = _; rw [hx1, hhdr_len]) hx2 hx3 hx4 hx5 hx6 hx8
    hdiv (by pm_omega) (by pm_omega) (bv_sub_add_bnd rb0.sp 0x1f80 0x1d70 32 hsp_cap) hes_bnd hss_bnd (bv_sub_add_bnd rb0.sp 0x1f80 0x1260 961 hsp_cap)
  exact Reaches.mono_post (fun pc' => sampleNttStuckPost_absorb pl pc' _)
    (Reaches.mono_pre (by rw [hsp_rb']; dsimp only [sp, rand]; sep_frame; exact Entails.rfl) (Reaches.frame _ hcall))

/-- `spqr::send::<Coins>` (`spqrSendCoinsAtom`) reaches `SampleNttStuckPost pl` whenever
`¬ SpqrSendSampleNttTerminates F stateBs (coinsTapePad tape)`. -/
theorem spqr_send_coins_stuck {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets) {smBuild : SignalMessageBuilder} {allowOtr : Prop} {mkgGen : MkgGenerator} {allowMlKem : Prop} (callocStack hookStack : Nat)
    (abortPre : SepProp) (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (deps : CliSpqrSendExtDeps onExit pl ctx m F K B smBuild allowOtr mkgGen allowMlKem)
    (pdeps : CliSpqrSendPanicExtDeps onExit pl ctx m F B callocStack hookStack abortPre allowOtr allowMlKem)
    (hmlkem : allowMlKem)
    (rb : MachineRegs) (sretPtr stateHdrPtr nextPtr : BitVec 64)
    (dqState dqTape : Dfrac) (stateBs tape : List (BitVec 8)) (pa0 sa0 cap : Nat)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : 0x1f80 + Nat.max (Nat.max B.decodeStateStack B.statesFromPbStack)
      (Nat.max (Nat.max 80 callocStack) (Nat.max B.mlkemFromSeedStack B.mlkemEncaps1Stack)) ≤ cap)
    (hx0 : rb.x0 = sretPtr) (hx1 : rb.x1 = stateHdrPtr)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x48 ≤ 2 ^ 64)
    (hhdr_al : stateHdrPtr.toNat % 8 = 0) (hhdr_bnd : stateHdrPtr.toNat + 24 ≤ 2 ^ 64)
    (hlen : stateBs.length ≤ 300000) (htight : TopStateTight F K stateBs)
    (hdiv : ¬ SpqrSendSampleNttTerminates F stateBs (coinsTapePad tape))
    (hpa : B.decodeStatePhys stateBs.length + B.statesFromPbPhys + headerReceivedStuckPhys ≤ pa0)
    (hsa : B.decodeStateSlots stateBs.length + B.statesFromPbSlots + headerReceivedStuckSlots ≤ sa0) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 0x48 ∗
        RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
        CoinsState pl dqTape nextPtr tape ∗ m.Heap pa0 sa0)
      (SampleNttStuckPost pl) := by
  obtain ⟨stPb, v1Pb, hdec, hinner, hcases⟩ := spqrSend_not_terminates_cases hdiv
  let calleeStack := Nat.max (Nat.max B.decodeStateStack B.statesFromPbStack)
    (Nat.max (Nat.max 80 callocStack) (Nat.max B.mlkemFromSeedStack B.mlkemEncaps1Stack))
  have hsn1 : B.decodeStateStack ≤ calleeStack := by dsimp [calleeStack]; simp only [Nat.max_eq_max]; pm_omega
  have hsn2 : B.statesFromPbStack ≤ calleeStack := by dsimp [calleeStack]; simp only [Nat.max_eq_max]; pm_omega
  have hsn3 : 80 ≤ calleeStack := by dsimp [calleeStack]; simp only [Nat.max_eq_max]; pm_omega
  have hsn4 : Nat.max 48 callocStack ≤ calleeStack := by dsimp [calleeStack]; simp only [Nat.max_eq_max]; pm_omega
  have hsn_fs : B.mlkemFromSeedStack ≤ calleeStack := by dsimp [calleeStack]; simp only [Nat.max_eq_max]; pm_omega
  have hsn_ec : B.mlkemEncaps1Stack ≤ calleeStack := by dsimp [calleeStack]; simp only [Nat.max_eq_max]; pm_omega
  refine Reaches.mono_pre (by rw [← sepConj_emp (m.Heap pa0 sa0)]; sep_perm)
    (send_prologue_valid_0000_to_0174 m F K B sretPtr stateHdrPtr nextPtr dqState dqTape
      stateBs tape pa0 sa0 headerReceivedStuckPhys headerReceivedStuckSlots calleeStack cap
      rb stPb v1Pb emp hpl hctx deps hsp hcap hx0 hx1 hsret_al hsret_bnd hhdr_al hhdr_bnd
      hlen htight hdec hinner
      (fun err0 herr => by rcases hcases with ⟨_, hf, _⟩ | ⟨_, hf, _⟩ <;> rw [hf] at herr <;> nomatch herr)
      hpa hsa hsn1 hsn2
      fun rbArm st0 pa2 sa2 hfpb hsp_bnd hsp_eq hsimd hx19 _ hx24 hx25 hx26 hx28 hx29 hpa2 hsa2 => ?_)
  rcases hcases with ⟨s, hku, hnt⟩ | ⟨s, hhr, hhdr_len, hnt⟩
  · rw [hku] at hfpb; injection hfpb with hst0; subst hst0; dsimp only [armEntryOffset]
    exact Reaches.mono_pre (AtomSep.sepConj_mono_right ctx (by sep_cancel; exact Entails.rfl))
      (send_arm_keys_unsampled_reaches_extStuck F K m B sretPtr nextPtr dqTape tape calleeStack rb rbArm s _
        hpl hctx deps hmlkem hsp hsp_bnd hsn3 hsn_fs hnt hsp_eq hx19 hx24 hx25 hx26 hx28 hx29)
  · rw [hhr] at hfpb; injection hfpb with hst0; subst hst0; dsimp only [armEntryOffset]
    exact Reaches.mono_pre (AtomSep.sepConj_mono_right ctx (by sep_cancel; exact Entails.rfl))
      (send_arm_header_received_reaches_extStuck F K m B callocStack hookStack abortPre
        nextPtr dqTape tape pa2 sa2 calleeStack rb rbArm s _
        hpl hctx hrt_ctx deps pdeps hmlkem hsp_eq hsp hsp_bnd hsimd hx24 hx26 hx29 hhdr_len hnt hpa2 hsa2 hsn3 hsn4 hsn_ec)

end LibsignalBinary.Proofs.Cli.SpqrSend1a
