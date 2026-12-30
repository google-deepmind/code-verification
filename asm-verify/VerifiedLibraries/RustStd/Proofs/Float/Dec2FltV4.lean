/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltBase

/-!
# Shared ProofLib V5 `.erased` WP Helpers for `dec2flt` (`VerifiedLibraries.RustStd.Proofs.Float.Dec2FltV4`)

Compact `.erased`-mode WP stepping wrappers built on `ProofLib.Arm64.V5` (`ProofLib.Core.V4.WP.Algebra`
and `ProofLib.Core.V5.MidProg.Rules`), plus `Val.decodeLE`/`Val.encodeLE` bridges to
`Arm64.leBytes{16,32,64}`, typed `ptsToU{8,16,32,64}` / slice load-store combinators, pure-prefix
stepping, and `SepNoTpidr` instances shared across `Dec2FltDecimal`, `Dec2FltParse`, `Dec2FltLemire`,
and `Dec2FltFromStr`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

/-! ## 1. `SepNoTpidr` Instances -/

instance instSepNoTpidrDecimalSeqAt (ptr : BitVec 64) (dq : Dfrac) (ds : PureDecSeq) :
    SepNoTpidr (DecimalSeqAt ptr dq ds) := by
  rw [decimalSeqAt_def]
  infer_instance

/-! ## 2. `Val.decodeLE` / `Val.encodeLE` Bridges -/

theorem val_encodeLE_w8 (b : BitVec 8) :
    Val.encodeLE .w8 (.int .w8 b) = [b] := rfl

theorem val_encodeLE_w16 (v : BitVec 16) :
    Val.encodeLE .w16 (.int .w16 v) = Arm64.leBytes16 v := rfl

theorem val_encodeLE_w32 (v : BitVec 32) :
    Val.encodeLE .w32 (.int .w32 v) = Arm64.leBytes32 v := rfl

theorem val_encodeLE_w64 (v : BitVec 64) :
    Val.encodeLE .w64 (.int .w64 v) = Arm64.leBytes64 v := rfl

theorem val_decodeLE_w8_singleton (b : BitVec 8) :
    Val.decodeLE .w8 [b] = .int .w8 b := by
  simpa [val_encodeLE_w8] using Val.decodeLE_encodeLE .w8 (v := .int .w8 b) rfl

theorem val_decodeLE_w16_leBytes16 (v : BitVec 16) :
    Val.decodeLE .w16 (Arm64.leBytes16 v) = .int .w16 v := by
  simpa [val_encodeLE_w16] using Val.decodeLE_encodeLE .w16 (v := .int .w16 v) rfl

theorem val_decodeLE_w32_leBytes32 (v : BitVec 32) :
    Val.decodeLE .w32 (Arm64.leBytes32 v) = .int .w32 v := by
  simpa [val_encodeLE_w32] using Val.decodeLE_encodeLE .w32 (v := .int .w32 v) rfl

theorem val_decodeLE_w64_leBytes64 (v : BitVec 64) :
    Val.decodeLE .w64 (Arm64.leBytes64 v) = .int .w64 v := by
  simpa [val_encodeLE_w64] using Val.decodeLE_encodeLE .w64 (v := .int .w64 v) rfl

theorem val_decodeLE_w64_word64OfBytesLE (bs : List (BitVec 8)) (hLen : bs.length = 8) :
    Val.decodeLE .w64 bs = .int .w64 (Arm64.word64OfBytesLE bs 0) := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hLen
  rfl

theorem val_decodeLE_w16_word16OfBytesLE (b0 b1 : BitVec 8) :
    Val.decodeLE .w16 [b0, b1] = .int .w16 (Arm64.word16OfBytesLE [b0, b1] 0) := rfl

/-! ## 3. Leading Pure-Op Prefix Stepping (`Core.V4.WP.Algebra`) -/

/-- Split a leading prefix of `Op.pure` instructions from an op list. -/
@[expose] def splitPureOps : List Op → List (CorePureOp × List VarId) × List Op
  | .pure op args :: rest =>
      let (ps, tail) := splitPureOps rest
      ((op, args) :: ps, tail)
  | ops => ([], ops)

/-- Evaluate a list of pure operations left-to-right over an SSA environment. -/
@[expose] def evalPureOps (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tlsBase : BitVec 64) : List (CorePureOp × List VarId) → List Val → List Val
  | [], env => env
  | (op, args) :: ps, env =>
      evalPureOps symAddr ab tlsBase ps (evalCorePureOp symAddr ab tlsBase op (envGetList env args) :: env)

theorem evalPureOps_append (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tlsBase : BitVec 64) (ps1 ps2 : List (CorePureOp × List VarId)) (env : List Val) :
    evalPureOps symAddr ab tlsBase (ps1 ++ ps2) env =
      evalPureOps symAddr ab tlsBase ps2 (evalPureOps symAddr ab tlsBase ps1 env) := by
  induction ps1 generalizing env with
  | nil => rfl
  | cons p ps1 ih => exact ih _

private theorem wpOps_pure_erased_step
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {pop : CorePureOp} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp}
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (evalCorePureOp envCtx.symAddr ab cfg.tlsBase pop (envGetList env argVars) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure pop argVars :: rest) env k := by
  dsimp only [wpOps, wpOp]
  cases pop with
  | bin bop w =>
    dsimp only; split
    · rw [arm64V4Arch.emitLeak_erased, arm64V4Arch.logic.emp_sepConj]; exact hCont
    · exact hCont
  | _ => exact hCont

/-- Step the entire leading `Op.pure` prefix of `ops` directly into the reduced environment. -/
theorem wpOps_skipPure_direct {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ops rest : List Op} {pures : List (CorePureOp × List VarId)} {env : List Val}
    {k : List Val → SepProp} {P : SepProp}
    (hSplit : splitPureOps ops = (pures, rest))
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (evalPureOps envCtx.symAddr ab cfg.tlsBase pures env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit ops env k := by
  induction ops generalizing pures rest env with
  | nil =>
      simp only [splitPureOps, Prod.mk.injEq] at hSplit
      rcases hSplit with ⟨rfl, rfl⟩
      exact hCont
  | cons op tl ih =>
      cases op with
      | pure pop args =>
          simp only [splitPureOps] at hSplit
          rcases hTl : splitPureOps tl with ⟨ps', rest'⟩
          rw [hTl] at hSplit
          simp only [Prod.mk.injEq] at hSplit
          rcases hSplit with ⟨rfl, rfl⟩
          exact wpOps_pure_erased_step (ih hTl hCont)
      | undef _ | assert _ | load _ _ | store _ _ _ | loadAtm _ _ _ | storeAtm _ _ _ _
      | rmwAtm _ _ _ _ _ | casAtm _ _ _ _ _ _ | loadExcl _ _ _ | storeExcl _ _ _ _ | call _ _ _
      | callInd _ _ _ | syscall _ _ | isaRaw _ _ =>
          simp only [splitPureOps, Prod.mk.injEq] at hSplit
          rcases hSplit with ⟨rfl, rfl⟩
          exact hCont

/-! ## 4. Typed Load, Store, & Call WP Combinators (`.erased`) -/

theorem wpOps_load_ptsTo_v5
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P : SepProp} {a : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hAddr : (envGet env addrVar).as64 = a)
    (hLen : bs.length = w.bytes)
    (hCont : (ptsTo a dq bs ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (Val.decodeLE w bs :: env) k) :
    (ptsTo a dq bs ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k :=
  ProofLib.Core.V5.wpOps_load_ptsTo_pulled_erased (A := arm64V4Arch) rfl hAddr hLen hCont

theorem wpOps_store_uninit_v5
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P : SepProp} {a : BitVec 64}
    (hAddr : (envGet env addrVar).as64 = a)
    (hCont : (ptsTo a .full (Val.encodeLE w (envGet env valVar)) ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToUninit a w.bytes ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k :=
  ProofLib.Core.V5.wpOps_store_uninit_exact_pulled_erased (A := arm64V4Arch) rfl hAddr rfl hCont

theorem wpOps_call_v5
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {spec : V4CallSpec SepProp} {F P : SepProp}
    (hCall : envCtx.calls sym cc spec)
    (hPre : P ⊢ spec.pre (envGetList env argVars) ∗ F)
    (hPost : ∀ rets : List Val, (spec.post (envGetList env argVars) rets ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (rets.reverse ++ env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k :=
  Entails.trans hPre <|
    wpOp_call_intro arm64V4Arch .erased envCtx cfg ab onExit sym cc argVars env _ spec hCall
      fun rets => Entails.trans (Entails.of_eq (sepConj_comm _ _)) (hPost rets)

theorem wpOps_load_u64_erased
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (addrVar : VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp) (P : SepProp)
    (addr : BitVec 64) (dq : Dfrac) (v : BitVec 64)
    (hAddr : (envGet env addrVar).as64 = addr)
    (hRest : (ptsToU64 addr dq v ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 v :: env) k) :
    (ptsToU64 addr dq v ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.load .w64 addrVar :: rest) env k := by
  dsimp only [ptsToU64] at hRest ⊢
  refine wpOps_load_ptsTo_v5 hAddr (by simp [Arm64.leBytes64]) ?_
  rw [val_decodeLE_w64_leBytes64]
  exact hRest

theorem wpOps_load_u32_erased
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (addrVar : VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp) (P : SepProp)
    (addr : BitVec 64) (dq : Dfrac) (v : BitVec 32)
    (hAddr : (envGet env addrVar).as64 = addr)
    (hRest : (ptsToU32 addr dq v ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w32 v :: env) k) :
    (ptsToU32 addr dq v ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.load .w32 addrVar :: rest) env k := by
  dsimp only [ptsToU32] at hRest ⊢
  refine wpOps_load_ptsTo_v5 hAddr (by simp [Arm64.leBytes32]) ?_
  rw [val_decodeLE_w32_leBytes32]
  exact hRest

theorem wpOps_load_u8_erased
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (addrVar : VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp) (P : SepProp)
    (addr : BitVec 64) (dq : Dfrac) (b : BitVec 8)
    (hAddr : (envGet env addrVar).as64 = addr)
    (hRest : (ptsToU8 addr dq b ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w8 b :: env) k) :
    (ptsToU8 addr dq b ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.load .w8 addrVar :: rest) env k := by
  dsimp only [ptsToU8] at hRest ⊢
  refine wpOps_load_ptsTo_v5 hAddr rfl ?_
  rw [val_decodeLE_w8_singleton]
  exact hRest

theorem wpOps_load_byte_at_erased
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (addrVar : VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp) (P : SepProp)
    (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8)) (idx : Nat)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 idx)
    (hIdx : idx < buf.length)
    (hRest : (ptsTo base dq buf ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w8 (buf.getD idx 0#8) :: env) k) :
    (ptsTo base dq buf ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.load .w8 addrVar :: rest) env k := by
  have hSlice : (buf.drop idx).take 1 = [buf.getD idx 0#8] := by
    rcases hd : buf.drop idx with _ | ⟨b0, tail⟩
    · have := congrArg List.length hd; simp [List.length_drop] at this; omega
    · have h1 : (buf.drop idx)[0]? = some b0 := by rw [hd]; rfl
      rw [List.getElem?_drop, Nat.add_zero] at h1
      simp [List.getD_eq_getElem?_getD, h1]
  refine ProofLib.Core.V5.wpOps_load_slice_erased (A := arm64V4Arch) hAddr
    (by change idx + 1 ≤ buf.length; omega) ?_
  change (ptsTo base dq buf ∗ P) ⊢
    wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (Val.decodeLE .w8 ((buf.drop idx).take 1) :: env) k
  rw [hSlice, val_decodeLE_w8_singleton]
  exact hRest

theorem wpOps_store_u64_erased
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (addrVar valVar : VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp) (P : SepProp)
    (addr oldVal newVal : BitVec 64)
    (hAddr : (envGet env addrVar).as64 = addr)
    (hVal : envGet env valVar = .int .w64 newVal)
    (hRest : (ptsToU64 addr .full newVal ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToU64 addr .full oldVal ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.store .w64 addrVar valVar :: rest) env k := by
  dsimp only [ptsToU64] at hRest ⊢
  refine ProofLib.Core.V5.wpOps_store_full_pulled_erased (A := arm64V4Arch) rfl hAddr hVal
    (by simp [Arm64.leBytes64]) ?_
  rw [val_encodeLE_w64]
  exact hRest

theorem wpOps_store_u32_erased
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (addrVar valVar : VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp) (P : SepProp)
    (addr : BitVec 64) (oldVal newVal : BitVec 32)
    (hAddr : (envGet env addrVar).as64 = addr)
    (hVal : envGet env valVar = .int .w32 newVal)
    (hRest : (ptsToU32 addr .full newVal ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToU32 addr .full oldVal ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.store .w32 addrVar valVar :: rest) env k := by
  dsimp only [ptsToU32] at hRest ⊢
  refine ProofLib.Core.V5.wpOps_store_full_pulled_erased (A := arm64V4Arch) rfl hAddr hVal
    (by simp [Arm64.leBytes32]) ?_
  rw [val_encodeLE_w32]
  exact hRest

theorem wpOps_store_u8_erased
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (addrVar valVar : VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp) (P : SepProp)
    (addr : BitVec 64) (oldVal newVal : BitVec 8)
    (hAddr : (envGet env addrVar).as64 = addr)
    (hVal : envGet env valVar = .int .w8 newVal)
    (hRest : (ptsToU8 addr .full newVal ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToU8 addr .full oldVal ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.store .w8 addrVar valVar :: rest) env k := by
  dsimp only [ptsToU8] at hRest ⊢
  refine ProofLib.Core.V5.wpOps_store_full_pulled_erased (A := arm64V4Arch) rfl hAddr hVal rfl ?_
  rw [val_encodeLE_w8]
  exact hRest

theorem writeSlice_singleton_eq_set (buf : List (BitVec 8)) (idx : Nat) (b : BitVec 8)
    (hIdx : idx < buf.length) :
    AtomSep.Pure.writeSlice buf idx [b] = buf.set idx b := by
  unfold AtomSep.Pure.writeSlice
  simp only [List.length_singleton]
  induction buf generalizing idx with
  | nil => cases hIdx
  | cons x rest ih =>
    rcases idx with _ | k
    · rfl
    · simp only [List.length_cons] at hIdx
      simp only [List.take_succ_cons, List.drop_succ_cons, List.set_cons_succ, List.cons_append]
      exact congrArg (x :: ·) (ih k (by omega))

theorem wpOps_store_byte_at_erased
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (addrVar valVar : VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp) (P : SepProp)
    (base : BitVec 64) (buf : List (BitVec 8)) (idx : Nat) (b : BitVec 8)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 idx)
    (hVal : envGet env valVar = .int .w8 b)
    (hIdx : idx < buf.length)
    (hRest : (ptsTo base .full (buf.set idx b) ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsTo base .full buf ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.store .w8 addrVar valVar :: rest) env k :=
  ProofLib.Core.V5.wpOps_store_slice_u8_erased (A := arm64V4Arch) hAddr
    (by rw [hVal, val_encodeLE_w8]) hIdx hRest

/-! ## 5. Unpacked Block-Entry & Terminator Combinators -/

theorem wpOps_nil_erased
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (h : P ⊢ k env) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit [] env k :=
  h

theorem wpTerm_ret_erased
    {envCtx : Arm64EnvCtx} {blkId : BlockId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {retVars : List VarId} {env : List Val} {P : SepProp}
    (h : P ⊢ post (envGetList env retVars)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost (.ret retVars) env :=
  h

theorem wpTerm_br_erased
    {envCtx : Arm64EnvCtx} {blkId : BlockId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {tgt : BlockId} {argVars : List VarId} {env : List Val} {P : SepProp}
    (h : P ⊢ jump tgt (envGetList env argVars)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost (.br tgt argVars) env :=
  h

theorem wpTerm_condBr_erased
    {envCtx : Arm64EnvCtx} {blkId : BlockId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {cond : VarId} {tBlk : BlockId} {tArgs : List VarId} {eBlk : BlockId} {eArgs : List VarId}
    {env : List Val} {P : SepProp}
    (h : P ⊢ if (envGet env cond).asBool then jump tBlk (envGetList env tArgs)
             else jump eBlk (envGetList env eArgs)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost (.condBr cond tBlk tArgs eBlk eArgs) env := by
  dsimp only [wpTerm]
  rw [arm64V4Arch.emitLeak_erased, arm64V4Arch.logic.emp_sepConj]
  exact h

theorem wpBlockTerm_enter
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (blkId : BlockId) (args : List Val) (params : List Ty) (ops : List Op) (term : Term)
    (hBlk : fn.blocks[blkId]? = some ⟨params, ops, term⟩) (P : SepProp)
    (hBody : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit ops args.reverse fun env' =>
      wpTerm arm64V4Arch .erased envCtx blkId
        (wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit)
        post tailPost term env') :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit blkId args :=
  ProofLib.Core.V5.wpBlockTerm_enter_erased_eq (A := arm64V4Arch) hBlk rfl hBody

theorem envGet_cons_zero (v : Val) (vs : List Val) : envGet (v :: vs) 0 = v := rfl
theorem envGet_cons_succ (v : Val) (vs : List Val) (n : Nat) :
    envGet (v :: vs) (n + 1) = envGet vs n := rfl
theorem argAt_cons_zero (v : Val) (vs : List Val) : argAt (v :: vs) 0 = v := rfl
theorem argAt_cons_succ (v : Val) (vs : List Val) (n : Nat) :
    argAt (v :: vs) (n + 1) = argAt vs n := rfl
theorem val_asInt_int (w : W) (v : BitVec w.bits) : Val.asInt w (.int w v) = v := by simp [Val.asInt]

/-- Reduce `evalPureOps` / `envGet` / `envGetList` cleanly without touching `List.getD` on buffers. -/
macro "v4_eval" : tactic =>
  `(tactic| (
    dsimp only [evalPureOps, evalCorePureOp, evalBinOp, evalUnOp, evalCmpPred,
      evalOvfPred, envGetList, List.map, List.reverse, List.reverseAux,
      envGet_cons_zero, envGet_cons_succ, argAt_cons_zero, argAt_cons_succ,
      Val.asBool, Val.as64, Val.asNat, W.bits]
    try simp only [val_asInt_int]))

theorem entails_ite_true {P A B : SepProp} {b : Bool} (hb : b = true) (h : P ⊢ A) :
    P ⊢ if b = true then A else B := by
  simp only [hb, ↓reduceIte]; exact h

theorem entails_ite_false {P A B : SepProp} {b : Bool} (hb : b = false) (h : P ⊢ B) :
    P ⊢ if b = true then A else B := by
  simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact h

end VerifiedLibraries.RustStd
