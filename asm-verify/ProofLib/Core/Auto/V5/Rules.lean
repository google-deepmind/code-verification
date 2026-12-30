/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V5.MidProg.Rules
public import ProofLib.Core.Pure.Bytes
public import ProofLib.Core.V4.Tactics.ErasedStep
public import ProofLib.Core.Auto.SL.Rules
import ProofLib.Core.V5.MidProg.IpmBridge

/-!
# Native-IPM ProofLib V5 Soundness Rules (`ProofLib.Core.Auto.V5.Rules`)

- **Layer / Role**: Untrusted ISA-agnostic V5 proof rules (`ProofLibCoreAuto`, zero extra axioms).
- **Purpose**: Operate directly on `EnvsEntails Δp Δs Q` without exiting/re-entering IPM,
  preserving all user hypothesis names and keeping multi-leaf persistent `Δp` directly accessible:
  1. `Op.load`: spatial/persistent exact & slice loads (with normalized `resVal`), `ptsToUninit`
     load, and general wand-based load.
  2. `Op.store`: in-place spatial exact/slice stores (with normalized `newBs`) and general
     `|==>`-absorbing `ptsToUninit` wand store (backed by `MemAbduct` for carving, coalescing,
     reclaiming, and on-demand struct opening).
  3. `Op.call` / `Op.callInd` / `Term.tailCall` / `Term.tailCallInd`: uniform `SlCont`-wand rules
     covering `progArch` (with `|==>`), `progArchN` (with `|==>`), raw `V4Arch`, internal
     `wpProgCall`/`wpProgCallN` lemmas (with `|==>`), and indirect calls (with `|==>`).
  4. Branching (`ite` true/false/split), `uninitBupd`, and `wpBlockTerm` argument-equality rules.
-/

set_option autoImplicit false

public section

namespace ProofLib.Core.Auto.V5

open AtomSep AtomSep.IPM
open ProofLib.V4 ProofLib.Core.V5
open ProofLib.Core.Auto.SL

/-! ## 1. `uninitBupd`, `ite`, Opaque-LHS Lift, & `wpBlockTerm` Helpers -/

theorem envs_with_opaque_lhs {Prop_ : Type} [L : IpmLogic Prop_]
    {Δp Δs : Env Prop_} {Q : Prop_}
    (h : ∀ R : Prop_, R = L.sepConj (L.pers Δp.interp) Δs.interp → L.Entails R Q) :
    EnvsEntails Δp Δs Q :=
  h _ rfl

theorem envs_restore_opaque_lhs {Prop_ : Type} [L : IpmLogic Prop_]
    {Δp Δs : Env Prop_} {R Q : Prop_}
    (hR : R = L.sepConj (L.pers Δp.interp) Δs.interp)
    (h : EnvsEntails Δp Δs Q) :
    L.Entails R Q :=
  hR ▸ h

theorem envs_uninitBupd_of_bupd {Prop_ : Type} [L : IpmLogic Prop_]
    {Δp Δs : Env Prop_} {Q : Prop_}
    (h : EnvsEntails Δp Δs (L.bupd Q)) :
    EnvsEntails Δp Δs (uninitBupd L Q) :=
  L.entails_trans h (L.entails_trans (L.bupd_mono (uninitBupd_intro L Q)) (uninitBupd_bupd L Q))

theorem envs_ite_bool_true {Prop_ : Type} [L : IpmLogic Prop_]
    {Δp Δs : Env Prop_} {c : Bool} {T E : Prop_}
    (hc : c = true) (h : EnvsEntails Δp Δs T) :
    EnvsEntails Δp Δs (if c = true then T else E) := by
  simpa [hc] using h

theorem envs_ite_bool_false {Prop_ : Type} [L : IpmLogic Prop_]
    {Δp Δs : Env Prop_} {c : Bool} {T E : Prop_}
    (hc : c = false) (h : EnvsEntails Δp Δs E) :
    EnvsEntails Δp Δs (if c = true then T else E) := by
  simpa [hc] using h

theorem envs_ite_bool_split {Prop_ : Type} [L : IpmLogic Prop_]
    {Δp Δs : Env Prop_} {c : Bool} {T E : Prop_}
    (ht : c = true → EnvsEntails Δp Δs T)
    (hf : c = false → EnvsEntails Δp Δs E) :
    EnvsEntails Δp Δs (if c = true then T else E) := by
  cases hc : c with
  | true => simpa [hc] using ht hc
  | false => simpa [hc] using hf hc

theorem envs_ite_prop_true {Prop_ : Type} [L : IpmLogic Prop_]
    {Δp Δs : Env Prop_} {c : Prop} [Decidable c] {T E : Prop_}
    (hc : c) (h : EnvsEntails Δp Δs T) :
    EnvsEntails Δp Δs (if c then T else E) := by
  simpa [hc] using h

theorem envs_ite_prop_false {Prop_ : Type} [L : IpmLogic Prop_]
    {Δp Δs : Env Prop_} {c : Prop} [Decidable c] {T E : Prop_}
    (hc : ¬ c) (h : EnvsEntails Δp Δs E) :
    EnvsEntails Δp Δs (if c then T else E) := by
  simpa [hc] using h

theorem envs_ite_prop_split {Prop_ : Type} [L : IpmLogic Prop_]
    {Δp Δs : Env Prop_} {c : Prop} [Decidable c] {T E : Prop_}
    (ht : c → EnvsEntails Δp Δs T)
    (hf : ¬ c → EnvsEntails Δp Δs E) :
    EnvsEntails Δp Δs (if c then T else E) := by
  by_cases hc : c
  · simpa [hc] using ht hc
  · simpa [hc] using hf hc

/-! ## 2. Native-IPM `Op.load` Rules -/

section LoadStore

variable {Prop_ : Type} {A : V4Arch Prop_}
  {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
  {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}

theorem envs_wpOps_load_spatial
    {Δp Δs Δs' : Env Prop_} {w : MemW} {addrVar : VarId} {rest : List Op}
    {env : List Val} {k : List Val → Prop_}
    {a : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {resVal : Val}
    (hpull : @Env.interp Prop_ A.logic Δs = A.logic.sepConj (A.logic.ptsTo a dq bs) (@Env.interp Prop_ A.logic Δs'))
    (hAddr : (envGet env addrVar).as64 = a)
    (hLen : bs.length = w.bytes)
    (hDec : Val.decodeLE w bs = resVal)
    (hCont : @EnvsEntails Prop_ A.logic Δp Δs
      (wpOps A .erased envCtx cfg ab onExit rest (resVal :: env) k)) :
    @EnvsEntails Prop_ A.logic Δp Δs
      (wpOps A .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k) := by
  letI : IpmLogic Prop_ := A.logic
  have hP : A.logic.sepConj (A.logic.pers Δp.interp) Δs.interp =
      A.logic.sepConj (A.logic.ptsTo a dq bs) (A.logic.sepConj (A.logic.pers Δp.interp) Δs'.interp) := by
    rw [hpull, IpmLogic.sepConj_left_comm]
  exact wpOps_load_ptsTo_val_pulled_erased hP hAddr hLen hDec hCont

theorem envs_wpOps_load_pers
    {Δp Δp' Δs : Env Prop_} {w : MemW} {addrVar : VarId} {rest : List Op}
    {env : List Val} {k : List Val → Prop_}
    {a : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {resVal : Val}
    (hpull : @Env.interp Prop_ A.logic Δp = A.logic.sepConj (A.logic.ptsTo a dq bs) (@Env.interp Prop_ A.logic Δp'))
    (hAddr : (envGet env addrVar).as64 = a)
    (hLen : bs.length = w.bytes)
    (hDec : Val.decodeLE w bs = resVal)
    (hCont : @EnvsEntails Prop_ A.logic Δp Δs
      (wpOps A .erased envCtx cfg ab onExit rest (resVal :: env) k)) :
    @EnvsEntails Prop_ A.logic Δp Δs
      (wpOps A .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k) := by
  letI : IpmLogic Prop_ := A.logic
  unfold EnvsEntails at hCont ⊢
  refine A.logic.entails_trans (IpmLogic.sepConj_mono_left _ (Env.pers_dup_of_pull hpull)) ?_
  rw [A.logic.sepConj_assoc]
  refine A.logic.entails_trans (IpmLogic.sepConj_mono_left _ (A.logic.pers_elim _)) ?_
  refine wpOps_load_ptsTo_val_pulled_erased rfl hAddr hLen hDec ?_
  exact A.logic.entails_trans (IpmLogic.sepConj_elim_right _ _) hCont

theorem envs_wpOps_load_slice_spatial
    {Δp Δs Δs' : Env Prop_} {w : MemW} {addrVar : VarId} {rest : List Op}
    {env : List Val} {k : List Val → Prop_}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {resVal : Val}
    (hpull : @Env.interp Prop_ A.logic Δs = A.logic.sepConj (A.logic.ptsTo base dq bs) (@Env.interp Prop_ A.logic Δs'))
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hBnd : off + w.bytes ≤ bs.length)
    (hDec : Val.decodeLE w ((bs.drop off).take w.bytes) = resVal)
    (hCont : @EnvsEntails Prop_ A.logic Δp Δs
      (wpOps A .erased envCtx cfg ab onExit rest (resVal :: env) k)) :
    @EnvsEntails Prop_ A.logic Δp Δs
      (wpOps A .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k) := by
  letI : IpmLogic Prop_ := A.logic
  unfold EnvsEntails at hCont ⊢
  have hP : A.logic.sepConj (A.logic.pers Δp.interp) Δs.interp =
      A.logic.sepConj (A.logic.ptsTo base dq bs) (A.logic.sepConj (A.logic.pers Δp.interp) Δs'.interp) := by
    rw [hpull, IpmLogic.sepConj_left_comm]
  rw [hP]
  refine ProofLib.V4.Tactics.wpOps_load_slice_erased hAddr hBnd ?_
  rw [hDec, ← hP]
  exact hCont

theorem envs_wpOps_load_slice_pers
    {Δp Δp' Δs : Env Prop_} {w : MemW} {addrVar : VarId} {rest : List Op}
    {env : List Val} {k : List Val → Prop_}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {resVal : Val}
    (hpull : @Env.interp Prop_ A.logic Δp = A.logic.sepConj (A.logic.ptsTo base dq bs) (@Env.interp Prop_ A.logic Δp'))
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hBnd : off + w.bytes ≤ bs.length)
    (hDec : Val.decodeLE w ((bs.drop off).take w.bytes) = resVal)
    (hCont : @EnvsEntails Prop_ A.logic Δp Δs
      (wpOps A .erased envCtx cfg ab onExit rest (resVal :: env) k)) :
    @EnvsEntails Prop_ A.logic Δp Δs
      (wpOps A .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k) := by
  letI : IpmLogic Prop_ := A.logic
  unfold EnvsEntails at hCont ⊢
  refine A.logic.entails_trans (IpmLogic.sepConj_mono_left _ (Env.pers_dup_of_pull hpull)) ?_
  rw [A.logic.sepConj_assoc]
  refine A.logic.entails_trans (IpmLogic.sepConj_mono_left _ (A.logic.pers_elim _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_slice_erased hAddr hBnd ?_
  rw [hDec]
  exact A.logic.entails_trans (IpmLogic.sepConj_elim_right _ _) hCont

theorem decodeLE_w8_slice_getElem (bs : List (BitVec 8)) (off : Nat) (h : off < bs.length) :
    Val.decodeLE .w8 ((bs.drop off).take MemW.w8.bytes) = .int .w8 bs[off] := by
  change Val.decodeLE .w8 ((bs.drop off).take 1) = .int .w8 bs[off]
  rw [List.drop_eq_getElem_cons h]
  rfl

/-- General wand-based `Op.load` (supports `|==>` and `MemAbduct` coalescing / struct opening). -/
theorem envs_wpOps_load_wand
    {Δp Δs : Env Prop_} {w : MemW} {addrVar : VarId} {rest : List Op}
    {env : List Val} {k : List Val → Prop_}
    {a : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hAddr : (envGet env addrVar).as64 = a)
    (hLen : bs.length = w.bytes)
    (h : @EnvsEntails Prop_ A.logic Δp Δs
      (A.logic.bupd (A.logic.sepConj (A.logic.ptsTo a dq bs)
        (SlCont (A.logic.sepImp (A.logic.ptsTo a dq bs)
          (wpOps A .erased envCtx cfg ab onExit rest (Val.decodeLE w bs :: env) k)))))) :
    @EnvsEntails Prop_ A.logic Δp Δs
      (wpOps A .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k) := by
  letI : IpmLogic Prop_ := A.logic
  unfold EnvsEntails at h ⊢
  dsimp only [wpOps, wpOp]
  rw [A.emitLeak_erased, A.logic.emp_sepConj, hAddr]
  refine A.logic.entails_trans h (A.logic.entails_trans (A.logic.bupd_mono ?_) (uninitBupd_bupd A.logic _))
  refine A.logic.entails_trans ?_ (uninitBupd_intro A.logic _)
  refine A.logic.entails_trans ?_ (A.logic.sepOr_intro_left _ _)
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ dq)
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ bs)
  exact A.logic.pure_sepConj_intro_left hLen (A.logic.entails_refl _)

/-- Native-IPM `Op.load` directly from an exact `ptsToUninit a uLen` (`uLen = w.bytes`),
    materializing `ptsTo a .full bs` in place without exiting IPM or renaming other leaves. -/
theorem envs_wpOps_load_uninit_spatial (nm : String)
    {Δp Δs Δs' : Env Prop_} {w : MemW} {addrVar : VarId} {rest : List Op}
    {env : List Val} {k : List Val → Prop_}
    {a : BitVec 64} {uLen wLen : Nat}
    (hpull : @Env.interp Prop_ A.logic Δs =
      A.logic.sepConj (A.logic.ptsToUninit a uLen) (@Env.interp Prop_ A.logic Δs'))
    (hAddr : (envGet env addrVar).as64 = a)
    (hWLen : w.bytes = wLen)
    (hLen : uLen = wLen)
    (hCont : ∀ bs : List (BitVec 8), bs.length = wLen →
      @EnvsEntails Prop_ A.logic Δp (Env.mkNode Δs' (.leaf nm (A.logic.ptsTo a .full bs)))
        (wpOps A .erased envCtx cfg ab onExit rest (Val.decodeLE w bs :: env) k)) :
    @EnvsEntails Prop_ A.logic Δp Δs
      (wpOps A .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k) := by
  letI : IpmLogic Prop_ := A.logic
  subst hWLen; subst hLen
  unfold EnvsEntails
  rw [hpull, IpmLogic.sepConj_left_comm]
  refine wpOps_load_uninit_erased hAddr fun bs hbs => ?_
  have hc := hCont bs hbs
  unfold EnvsEntails at hc
  rw [Env.interp_mkNode, Env.interp] at hc
  rw [IpmLogic.sepConj_left_comm, A.logic.sepConj_comm (A.logic.ptsTo a .full bs) Δs'.interp]
  exact hc

/-- Native-IPM `Op.load` from the prefix `[0, wLen)` of a larger `ptsToUninit a uLen`
    (`wLen ≤ uLen`), leaving the initialized `ptsTo a .full bs` and trailing `ptsToUninit` at
    canonical address `aRem = a + BitVec.ofNat 64 wLen`. -/
theorem envs_wpOps_load_uninit_prefix_spatial (nm nmRem : String)
    {Δp Δs Δs' : Env Prop_} {w : MemW} {addrVar : VarId} {rest : List Op}
    {env : List Val} {k : List Val → Prop_}
    {a aRem : BitVec 64} {uLen wLen remLen : Nat}
    (hpull : @Env.interp Prop_ A.logic Δs =
      A.logic.sepConj (A.logic.ptsToUninit a uLen) (@Env.interp Prop_ A.logic Δs'))
    (hAddr : (envGet env addrVar).as64 = a)
    (hWLen : w.bytes = wLen)
    (hBound : wLen ≤ uLen)
    (hRem : uLen - wLen = remLen)
    (hARem : a + BitVec.ofNat 64 wLen = aRem)
    (hCont : ∀ bs : List (BitVec 8), bs.length = wLen →
      @EnvsEntails Prop_ A.logic Δp
        (Env.mkNode Δs'
          (.node (.leaf nm (A.logic.ptsTo a .full bs))
            (.leaf nmRem (A.logic.ptsToUninit aRem remLen))))
        (wpOps A .erased envCtx cfg ab onExit rest (Val.decodeLE w bs :: env) k)) :
    @EnvsEntails Prop_ A.logic Δp Δs
      (wpOps A .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k) := by
  letI : IpmLogic Prop_ := A.logic
  subst hWLen; subst hRem; subst hARem
  unfold EnvsEntails
  rw [hpull, IpmLogic.sepConj_left_comm]
  refine wpOps_load_uninit_prefix_erased hAddr hBound fun bs hbs => ?_
  have hc := hCont bs hbs
  unfold EnvsEntails at hc
  rw [Env.interp_mkNode, Env.interp, Env.interp, Env.interp] at hc
  rw [← A.logic.sepConj_assoc, IpmLogic.sepConj_left_comm,
      A.logic.sepConj_comm (A.logic.sepConj (A.logic.ptsTo a .full bs) _) Δs'.interp]
  exact hc

/-- Rewrite the head value `v` of a `wpOps` environment to a normalized `v'`. -/
theorem envs_wpOps_env_head_eq
    {Δp Δs : Env Prop_} {ops : List Op} {v v' : Val} {env : List Val} {k : List Val → Prop_}
    (hv : v = v')
    (h : @EnvsEntails Prop_ A.logic Δp Δs (wpOps A .erased envCtx cfg ab onExit ops (v' :: env) k)) :
    @EnvsEntails Prop_ A.logic Δp Δs (wpOps A .erased envCtx cfg ab onExit ops (v :: env) k) :=
  hv ▸ h

/-- Direct native-IPM `wpBlockTerm` entry in `.erased` mode given a block-lookup equality
    (e.g. from cached `L2.raiseFn_blocks_getElem?_eq_of_raiseBlock`). -/
theorem envs_wpBlockTerm_enter_erased
    {Δp Δs : Env Prop_} {fn : V4Fn} {post tailPost : List Val → Prop_}
    {blkId : BlockId} {args revArgs : List Val} {blk : V4Block}
    (hBlk : fn.blocks[blkId]? = some blk)
    (hRev : args.reverse = revArgs)
    (hNext : @EnvsEntails Prop_ A.logic Δp Δs
      (wpOps A .erased envCtx cfg ab onExit blk.ops revArgs fun env' =>
        wpTerm A .erased envCtx blkId
          (wpBlockTerm A .erased envCtx cfg fn ab post tailPost onExit)
          post tailPost blk.term env')) :
    @EnvsEntails Prop_ A.logic Δp Δs
      (wpBlockTerm A .erased envCtx cfg fn ab post tailPost onExit blkId args) := by
  unfold EnvsEntails at hNext ⊢
  refine A.logic.entails_trans ?_ (wpBlockTerm_unfold A .erased envCtx cfg fn ab post tailPost onExit blkId args)
  unfold wpBlockStep
  rw [hBlk]
  dsimp only []
  rw [A.emitLeak_erased, A.logic.emp_sepConj, hRev]
  exact hNext

/-- Direct native-IPM `wpFnTerm` entry in `.erased` mode given an entry-block lookup equality. -/
theorem envs_wpFnTerm_enter_erased
    {Δp Δs : Env Prop_} {fn : V4Fn} {post tailPost : List Val → Prop_}
    {args revArgs : List Val} {blk : V4Block}
    (hBlk : fn.blocks[fn.entry]? = some blk)
    (hRev : args.reverse = revArgs)
    (hNext : @EnvsEntails Prop_ A.logic Δp Δs
      (wpOps A .erased envCtx cfg ab onExit blk.ops revArgs fun env' =>
        wpTerm A .erased envCtx fn.entry
          (wpBlockTerm A .erased envCtx cfg fn ab post tailPost onExit)
          post tailPost blk.term env')) :
    @EnvsEntails Prop_ A.logic Δp Δs
      (wpFnTerm A .erased envCtx cfg fn ab post tailPost onExit args) :=
  envs_wpBlockTerm_enter_erased hBlk hRev hNext

/-! ## 3. Native-IPM `Op.store` Rules -/

theorem envs_wpOps_store_full_spatial (nm : String)
    {Δp Δs Δs' : Env Prop_} {w : MemW} {addrVar valVar : VarId} {rest : List Op}
    {env : List Val} {k : List Val → Prop_}
    {a : BitVec 64} {oldBs newBs : List (BitVec 8)}
    (hpull : @Env.interp Prop_ A.logic Δs = A.logic.sepConj (A.logic.ptsTo a .full oldBs) (@Env.interp Prop_ A.logic Δs'))
    (hAddr : (envGet env addrVar).as64 = a)
    (hOldLen : oldBs.length = w.bytes)
    (hEnc : Val.encodeLE w (envGet env valVar) = newBs)
    (hCont : @EnvsEntails Prop_ A.logic Δp (Env.mkNode Δs' (.leaf nm (A.logic.ptsTo a .full newBs)))
      (wpOps A .erased envCtx cfg ab onExit rest env k)) :
    @EnvsEntails Prop_ A.logic Δp Δs
      (wpOps A .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k) := by
  letI : IpmLogic Prop_ := A.logic
  unfold EnvsEntails at hCont ⊢
  rw [Env.interp_mkNode, Env.interp] at hCont
  rw [hpull, IpmLogic.sepConj_left_comm]
  refine ProofLib.V4.Tactics.wpOps_store_full_erased hAddr hOldLen ?_
  rw [hEnc, IpmLogic.sepConj_left_comm, A.logic.sepConj_comm (A.logic.ptsTo a .full newBs) Δs'.interp]
  exact hCont

theorem envs_wpOps_store_slice_u8_spatial (nm : String)
    {Δp Δs Δs' : Env Prop_} {addrVar valVar : VarId} {rest : List Op}
    {env : List Val} {k : List Val → Prop_}
    {base : BitVec 64} {bs : List (BitVec 8)} {off : Nat} {b : BitVec 8}
    (hpull : @Env.interp Prop_ A.logic Δs = A.logic.sepConj (A.logic.ptsTo base .full bs) (@Env.interp Prop_ A.logic Δs'))
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hLt : off < bs.length)
    (hEnc : Val.encodeLE .w8 (envGet env valVar) = [b])
    (hCont : @EnvsEntails Prop_ A.logic Δp (Env.mkNode Δs' (.leaf nm (A.logic.ptsTo base .full (bs.set off b))))
      (wpOps A .erased envCtx cfg ab onExit rest env k)) :
    @EnvsEntails Prop_ A.logic Δp Δs
      (wpOps A .erased envCtx cfg ab onExit (.store .w8 addrVar valVar :: rest) env k) := by
  letI : IpmLogic Prop_ := A.logic
  unfold EnvsEntails at hCont ⊢
  rw [Env.interp_mkNode, Env.interp] at hCont
  rw [hpull, IpmLogic.sepConj_left_comm]
  refine wpOps_store_slice_u8_erased hAddr hEnc hLt ?_
  rw [IpmLogic.sepConj_left_comm, A.logic.sepConj_comm (A.logic.ptsTo base .full _) Δs'.interp]
  exact hCont

theorem envs_wpOps_store_slice_spatial (nm : String)
    {Δp Δs Δs' : Env Prop_} {w : MemW} {addrVar valVar : VarId} {rest : List Op}
    {env : List Val} {k : List Val → Prop_}
    {base : BitVec 64} {bs newBs : List (BitVec 8)} {off endOff : Nat}
    (hpull : @Env.interp Prop_ A.logic Δs = A.logic.sepConj (A.logic.ptsTo base .full bs) (@Env.interp Prop_ A.logic Δs'))
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hEnc : Val.encodeLE w (envGet env valVar) = newBs)
    (hBnd : off + w.bytes ≤ bs.length)
    (hEnd : off + w.bytes = endOff)
    (hCont : @EnvsEntails Prop_ A.logic Δp
      (Env.mkNode Δs' (.leaf nm (A.logic.ptsTo base .full (bs.take off ++ newBs ++ bs.drop endOff))))
      (wpOps A .erased envCtx cfg ab onExit rest env k)) :
    @EnvsEntails Prop_ A.logic Δp Δs
      (wpOps A .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k) := by
  letI : IpmLogic Prop_ := A.logic
  unfold EnvsEntails at hCont ⊢
  rw [Env.interp_mkNode, Env.interp] at hCont
  rw [hpull, IpmLogic.sepConj_left_comm]
  have hNewLen : newBs.length = w.bytes := by rw [← hEnc]; exact Val.encodeLE_length w _
  refine wpOps_store_slice_erased hAddr hEnc hNewLen hBnd hEnd ?_
  rw [IpmLogic.sepConj_left_comm, A.logic.sepConj_comm (A.logic.ptsTo base .full _) Δs'.interp]
  exact hCont

/-- In-place whole-buffer slice store using `AtomSep.Pure.writeSlice` so repeated stores into the
    same buffer stay linear (`O(k)`) instead of duplicating `bs` exponentially (`O(2^k)`). -/
theorem envs_wpOps_store_writeSlice_spatial (nm : String)
    {Δp Δs Δs' : Env Prop_} {w : MemW} {addrVar valVar : VarId} {rest : List Op}
    {env : List Val} {k : List Val → Prop_}
    {base : BitVec 64} {bs newBs : List (BitVec 8)} {off : Nat}
    (hpull : @Env.interp Prop_ A.logic Δs = A.logic.sepConj (A.logic.ptsTo base .full bs) (@Env.interp Prop_ A.logic Δs'))
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hEnc : Val.encodeLE w (envGet env valVar) = newBs)
    (hBnd : off + w.bytes ≤ bs.length)
    (hCont : @EnvsEntails Prop_ A.logic Δp
      (Env.mkNode Δs' (.leaf nm (A.logic.ptsTo base .full (AtomSep.Pure.writeSlice bs off newBs))))
      (wpOps A .erased envCtx cfg ab onExit rest env k)) :
    @EnvsEntails Prop_ A.logic Δp Δs
      (wpOps A .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k) := by
  have hNewLen : newBs.length = w.bytes := by rw [← hEnc]; exact Val.encodeLE_length w _
  have hEq : AtomSep.Pure.writeSlice bs off newBs = bs.take off ++ newBs ++ bs.drop (off + w.bytes) := by
    simp [AtomSep.Pure.writeSlice, hNewLen, List.append_assoc]
  rw [hEq] at hCont
  exact envs_wpOps_store_slice_spatial nm hpull hAddr hEnc hBnd rfl hCont

/-- General `|==>`-absorbing `Op.store` via `ptsToUninit` bi-abduction: handles exact/prefix/
    suffix/mid `ptsToUninit` carving, `ptsTo .full` reclamation, multi-chunk coalescing, and
    on-demand struct opening, emitting canonicalized `ptsTo canonA .full newBs`. -/
theorem envs_wpOps_store_uninit_wand
    {Δp Δs : Env Prop_} {w : MemW} {addrVar valVar : VarId} {rest : List Op}
    {env : List Val} {k : List Val → Prop_}
    {canonA : BitVec 64} {newBs : List (BitVec 8)} {wLen : Nat}
    (hAddr : (envGet env addrVar).as64 = canonA)
    (hWLen : w.bytes = wLen)
    (hEnc : Val.encodeLE w (envGet env valVar) = newBs)
    (h : @EnvsEntails Prop_ A.logic Δp Δs
      (A.logic.bupd (A.logic.sepConj (A.logic.ptsToUninit canonA wLen)
        (SlCont (A.logic.sepImp (A.logic.ptsTo canonA .full newBs)
          (wpOps A .erased envCtx cfg ab onExit rest env k)))))) :
    @EnvsEntails Prop_ A.logic Δp Δs
      (wpOps A .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k) := by
  letI : IpmLogic Prop_ := A.logic
  unfold EnvsEntails at h ⊢
  dsimp only [wpOps, wpOp]
  rw [A.emitLeak_erased, A.logic.emp_sepConj, hAddr, hEnc, hWLen]
  refine A.logic.entails_trans h (A.logic.bupd_mono ?_)
  dsimp only [SlCont, wpWritable]
  exact IpmLogic.sepConj_mono_left _ (A.logic.sepOr_intro_left _ _)

end LoadStore

/-! ## 4. Native-IPM Call & Tail-Call Wand Rules -/

private theorem apply_cont_wand {Prop_ : Type} (L : IpmLogic Prop_)
    {post K : List Val → Prop_} (rets : List Val) :
    L.Entails
      (L.sepConj (post rets) (SlCont (L.sepForallT fun rs : List Val => L.sepImp (post rs) (K rs))))
      (K rets) := by
  letI : IpmLogic Prop_ := L
  dsimp only [SlCont]
  refine L.entails_trans (IpmLogic.sepConj_mono_right _ (L.sepForallT_elim _ rets)) ?_
  exact IpmLogic.sepImp_mp_symm _ _

/-- Native-IPM step for demonic `Op.undef ty` in `.erased` mode. -/
theorem envs_wpOps_undef {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {Δp Δs : Env Prop_} {ty : Ty} {rest : List Op} {env : List Val} {k : List Val → Prop_}
    (h : ∀ v : Val, v.ty = ty →
      @EnvsEntails Prop_ A.logic Δp Δs (wpOps A .erased envCtx cfg ab onExit rest (v :: env) k)) :
    @EnvsEntails Prop_ A.logic Δp Δs
      (wpOps A .erased envCtx cfg ab onExit (.undef ty :: rest) env k) :=
  ProofLib.V4.Tactics.wpOps_undef_erased h

/-- Native-IPM step for `Op.assert cond` in `.erased` mode. -/
theorem envs_wpOps_assert {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {Δp Δs : Env Prop_} {cond : VarId} {b : Bool} {rest : List Op} {env : List Val}
    {k : List Val → Prop_}
    (hEval : (envGet env cond).asBool = b)
    (hTrue : b = true)
    (hCont : @EnvsEntails Prop_ A.logic Δp Δs (wpOps A .erased envCtx cfg ab onExit rest env k)) :
    @EnvsEntails Prop_ A.logic Δp Δs
      (wpOps A .erased envCtx cfg ab onExit (.assert cond :: rest) env k) :=
  ProofLib.V4.Tactics.wpOps_assert_erased (hEval.trans hTrue) hCont

/-- Direct `Op.call` on any raw `V4Arch` (no outer `|==>`, since raw `wpOp .call` has no `bupd`). -/
theorem envs_wpOps_call_raw_wand {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {Δp Δs : Env Prop_} {sym : SymId} {cc : CallConvId} {argVars : List VarId}
    {rest : List Op} {env argVals : List Val} {k : List Val → Prop_} {spec : V4CallSpec Prop_}
    (hCall : A.hasCall envCtx sym cc spec)
    (hArgs : envGetList env argVars = argVals)
    (h : @EnvsEntails Prop_ A.logic Δp Δs
      (A.logic.sepConj (spec.pre argVals)
        (SlCont (A.logic.sepForallT fun rets : List Val =>
          A.logic.sepImp (spec.post argVals rets)
            (wpOps A .erased envCtx cfg ab onExit rest (rets.reverse ++ env) k))))) :
    @EnvsEntails Prop_ A.logic Δp Δs
      (wpOps A .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k) := by
  let L := A.logic
  have h' : L.Entails (L.sepConj (L.pers (@Env.interp _ L Δp)) (@Env.interp _ L Δs))
      (L.sepConj (spec.pre (envGetList env argVars))
        (L.sepForallT fun rets : List Val =>
          L.sepImp (spec.post (envGetList env argVars) rets)
            (wpOps A .erased envCtx cfg ab onExit rest (rets.reverse ++ env) k))) := by
    rw [hArgs]; exact h
  exact L.entails_trans (L.pure_sepConj_intro_left hCall h')
    (L.sepExistsT_intro (fun s : V4CallSpec Prop_ =>
      L.sepConj (L.pure (A.hasCall envCtx sym cc s))
        (L.sepConj (s.pre (envGetList env argVars))
          (L.sepForallT fun rets : List Val =>
            L.sepImp (s.post (envGetList env argVars) rets)
              (wpOps A .erased envCtx cfg ab onExit rest (rets.reverse ++ env) k)))) spec)

/-- Direct `Term.tailCall` on any raw `V4Arch`. -/
theorem envs_wpTerm_tailCall_raw_wand {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {blkId : BlockId} {jump : BlockId → List Val → Prop_}
    {post tailPost : List Val → Prop_}
    {Δp Δs : Env Prop_} {sym : SymId} {cc : CallConvId} {argVars : List VarId}
    {env argVals : List Val} {spec : V4CallSpec Prop_}
    (hCall : A.hasCall envCtx sym cc spec)
    (hArgs : envGetList env argVars = argVals)
    (h : @EnvsEntails Prop_ A.logic Δp Δs
      (A.logic.sepConj (spec.pre argVals)
        (SlCont (A.logic.sepForallT fun rets : List Val =>
          A.logic.sepImp (spec.post argVals rets) (tailPost rets))))) :
    @EnvsEntails Prop_ A.logic Δp Δs
      (wpTerm A .erased envCtx blkId jump post tailPost (.tailCall sym cc argVars) env) := by
  refine ProofLib.V4.Tactics.wpTerm_tailCall_erased hCall
    (by rw [hArgs]; exact h) (fun rets => by rw [hArgs]; exact apply_cont_wand A.logic rets)

/-- External `Op.call` on `progArch` (with `|==>` absorption for automatic `ptsTo → ptsToUninit`). -/
theorem envs_wpProgOps_call_ext_wand {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {Δp Δs : Env Prop_} {sym : SymId} {cc : CallConvId} {argVars : List VarId}
    {rest : List Op} {env argVals : List Val} {k : List Val → Prop_} {spec : V4CallSpec Prop_}
    (hNone : P.fns sym = none)
    (hExt : A.hasCall ext sym cc spec)
    (hArgs : envGetList env argVars = argVals)
    (h : @EnvsEntails Prop_ A.logic Δp Δs
      (A.logic.bupd (A.logic.sepConj (spec.pre argVals)
        (SlCont (A.logic.sepForallT fun rets : List Val =>
          A.logic.sepImp (spec.post argVals rets)
            (wpOps (progArch A lm P ext cfg onExit) lm ext cfg ab onExit rest (rets.reverse ++ env) k)))))) :
    @EnvsEntails Prop_ A.logic Δp Δs
      (wpOps (progArch A lm P ext cfg onExit) lm ext cfg ab onExit (.call sym cc argVars :: rest) env k) := by
  refine wpProgOps_call_ext_bupd hNone hExt
    (by rw [hArgs]; exact h) (fun rets => by rw [hArgs]; exact apply_cont_wand A.logic rets)

/-- External `Term.tailCall` on `progArch` (with `|==>` absorption). -/
theorem envs_wpProgTerm_tailCall_ext_wand {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg} {blkId : BlockId}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {jump : BlockId → List Val → Prop_} {post tailPost : List Val → Prop_}
    {Δp Δs : Env Prop_} {sym : SymId} {cc : CallConvId} {argVars : List VarId}
    {env argVals : List Val} {spec : V4CallSpec Prop_}
    (hNone : P.fns sym = none)
    (hExt : A.hasCall ext sym cc spec)
    (hArgs : envGetList env argVars = argVals)
    (h : @EnvsEntails Prop_ A.logic Δp Δs
      (A.logic.bupd (A.logic.sepConj (spec.pre argVals)
        (SlCont (A.logic.sepForallT fun rets : List Val =>
          A.logic.sepImp (spec.post argVals rets) (tailPost rets)))))) :
    @EnvsEntails Prop_ A.logic Δp Δs
      (wpTerm (progArch A lm P ext cfg onExit) lm ext blkId jump post tailPost (.tailCall sym cc argVars) env) := by
  refine wpProgTerm_tailCall_ext_bupd hNone hExt
    (by rw [hArgs]; exact h) (fun rets => by rw [hArgs]; exact apply_cont_wand A.logic rets)

/-- External `Op.call` on depth-indexed `progArchN` (with `|==>` absorption). -/
theorem envs_wpProgOps_call_depth_ext_wand {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {d : Nat} {Δp Δs : Env Prop_} {sym : SymId} {cc : CallConvId} {argVars : List VarId}
    {rest : List Op} {env argVals : List Val} {k : List Val → Prop_} {spec : V4CallSpec Prop_}
    (hNone : P.fns sym = none)
    (hExt : A.hasCall ext sym cc spec)
    (hArgs : envGetList env argVars = argVals)
    (h : @EnvsEntails Prop_ A.logic Δp Δs
      (A.logic.bupd (A.logic.sepConj (spec.pre argVals)
        (SlCont (A.logic.sepForallT fun rets : List Val =>
          A.logic.sepImp (spec.post argVals rets)
            (wpOps (progArchN A lm P ext cfg onExit d) lm ext cfg ab onExit rest (rets.reverse ++ env) k)))))) :
    @EnvsEntails Prop_ A.logic Δp Δs
      (wpOps (progArchN A lm P ext cfg onExit d) lm ext cfg ab onExit (.call sym cc argVars :: rest) env k) := by
  refine wpProgOps_call_depth_ext_bupd hNone hExt
    (by rw [hArgs]; exact h) (fun rets => by rw [hArgs]; exact apply_cont_wand A.logic rets)

/-- External `Term.tailCall` on depth-indexed `progArchN` (with `|==>` absorption). -/
theorem envs_wpProgTerm_tailCall_depth_ext_wand {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg} {blkId : BlockId}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {jump : BlockId → List Val → Prop_} {post tailPost : List Val → Prop_}
    {d : Nat} {Δp Δs : Env Prop_} {sym : SymId} {cc : CallConvId} {argVars : List VarId}
    {env argVals : List Val} {spec : V4CallSpec Prop_}
    (hNone : P.fns sym = none)
    (hExt : A.hasCall ext sym cc spec)
    (hArgs : envGetList env argVars = argVals)
    (h : @EnvsEntails Prop_ A.logic Δp Δs
      (A.logic.bupd (A.logic.sepConj (spec.pre argVals)
        (SlCont (A.logic.sepForallT fun rets : List Val =>
          A.logic.sepImp (spec.post argVals rets) (tailPost rets)))))) :
    @EnvsEntails Prop_ A.logic Δp Δs
      (wpTerm (progArchN A lm P ext cfg onExit d) lm ext blkId jump post tailPost (.tailCall sym cc argVars) env) := by
  refine wpProgTerm_tailCall_depth_ext_bupd hNone hExt
    (by rw [hArgs]; exact h) (fun rets => by rw [hArgs]; exact apply_cont_wand A.logic rets)

/-- Internal `wpProgCall` lemma `Op.call` on `progArch` (with `|==>` absorption). -/
theorem envs_wpProgOps_call_lemma_wand {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {Δp Δs : Env Prop_} {sym : SymId} {cc : CallConvId} {argVars : List VarId}
    {rest : List Op} {env argVals : List Val} {k : List Val → Prop_}
    {pCallee : Prop_} {qCallee : List Val → Prop_} [HasSyscallFrame A lm]
    (hArgs : envGetList env argVars = argVals)
    (hSpec : A.logic.Entails pCallee (wpProgCall A lm P ext cfg onExit sym cc argVals qCallee))
    (h : @EnvsEntails Prop_ A.logic Δp Δs
      (A.logic.bupd (A.logic.sepConj pCallee
        (SlCont (A.logic.sepForallT fun rets : List Val =>
          A.logic.sepImp (qCallee rets)
            (wpOps (progArch A lm P ext cfg onExit) lm ext cfg ab onExit rest (rets.reverse ++ env) k)))))) :
    @EnvsEntails Prop_ A.logic Δp Δs
      (wpOps (progArch A lm P ext cfg onExit) lm ext cfg ab onExit (.call sym cc argVars :: rest) env k) := by
  refine wpProgOps_call_lemma_bupd (by rw [hArgs]; exact hSpec) h (fun rets => apply_cont_wand A.logic rets)

/-- Internal `wpProgCall` lemma `Term.tailCall` on `progArch` (with `|==>` absorption). -/
theorem envs_wpProgTerm_tailCall_lemma_wand {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg} {blkId : BlockId}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {jump : BlockId → List Val → Prop_} {post tailPost : List Val → Prop_}
    {Δp Δs : Env Prop_} {sym : SymId} {cc : CallConvId} {argVars : List VarId}
    {env argVals : List Val} {pCallee : Prop_} {qCallee : List Val → Prop_} [HasSyscallFrame A lm]
    (hArgs : envGetList env argVars = argVals)
    (hSpec : A.logic.Entails pCallee (wpProgCall A lm P ext cfg onExit sym cc argVals qCallee))
    (h : @EnvsEntails Prop_ A.logic Δp Δs
      (A.logic.bupd (A.logic.sepConj pCallee
        (SlCont (A.logic.sepForallT fun rets : List Val =>
          A.logic.sepImp (qCallee rets) (tailPost rets)))))) :
    @EnvsEntails Prop_ A.logic Δp Δs
      (wpTerm (progArch A lm P ext cfg onExit) lm ext blkId jump post tailPost (.tailCall sym cc argVars) env) := by
  refine wpProgTerm_tailCall_lemma_bupd (by rw [hArgs]; exact hSpec) h (fun rets => apply_cont_wand A.logic rets)

/-- Internal `wpProgCallN` lemma `Op.call` on depth-indexed `progArchN` (with `|==>` absorption). -/
theorem envs_wpProgOps_call_depth_lemma_wand {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {d : Nat} {Δp Δs : Env Prop_} {sym : SymId} {cc : CallConvId} {argVars : List VarId}
    {rest : List Op} {env argVals : List Val} {k : List Val → Prop_}
    {pCallee : Prop_} {qCallee : List Val → Prop_} [HasSyscallFrame A lm]
    (hArgs : envGetList env argVars = argVals)
    (hSpec : A.logic.Entails pCallee (wpProgCallN A lm P ext cfg onExit d sym cc argVals qCallee))
    (h : @EnvsEntails Prop_ A.logic Δp Δs
      (A.logic.bupd (A.logic.sepConj pCallee
        (SlCont (A.logic.sepForallT fun rets : List Val =>
          A.logic.sepImp (qCallee rets)
            (wpOps (progArchN A lm P ext cfg onExit d) lm ext cfg ab onExit rest (rets.reverse ++ env) k)))))) :
    @EnvsEntails Prop_ A.logic Δp Δs
      (wpOps (progArchN A lm P ext cfg onExit d) lm ext cfg ab onExit (.call sym cc argVars :: rest) env k) := by
  refine wpProgOps_call_depth_lemma_bupd (by rw [hArgs]; exact hSpec) h (fun rets => apply_cont_wand A.logic rets)

/-- Internal `wpProgCallN` lemma `Term.tailCall` on depth-indexed `progArchN` (with `|==>` absorption). -/
theorem envs_wpProgTerm_tailCall_depth_lemma_wand {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg} {blkId : BlockId}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {jump : BlockId → List Val → Prop_} {post tailPost : List Val → Prop_}
    {d : Nat} {Δp Δs : Env Prop_} {sym : SymId} {cc : CallConvId} {argVars : List VarId}
    {env argVals : List Val} {pCallee : Prop_} {qCallee : List Val → Prop_} [HasSyscallFrame A lm]
    (hArgs : envGetList env argVars = argVals)
    (hSpec : A.logic.Entails pCallee (wpProgCallN A lm P ext cfg onExit d sym cc argVals qCallee))
    (h : @EnvsEntails Prop_ A.logic Δp Δs
      (A.logic.bupd (A.logic.sepConj pCallee
        (SlCont (A.logic.sepForallT fun rets : List Val =>
          A.logic.sepImp (qCallee rets) (tailPost rets)))))) :
    @EnvsEntails Prop_ A.logic Δp Δs
      (wpTerm (progArchN A lm P ext cfg onExit d) lm ext blkId jump post tailPost (.tailCall sym cc argVars) env) := by
  refine wpProgTerm_tailCall_depth_lemma_bupd (by rw [hArgs]; exact hSpec) h (fun rets => apply_cont_wand A.logic rets)

/-- Indirect `Op.callInd` on any `V4Arch` (with `|==>` absorption). -/
theorem envs_wpOps_callInd_wand {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {Δp Δs : Env Prop_} {target : VarId} {tgt : BitVec 64} {cc : CallConvId} {argVars : List VarId}
    {rest : List Op} {env argVals : List Val} {k : List Val → Prop_} {spec : V4CallSpec Prop_}
    (hTgt : (envGet env target).as64 = tgt)
    (hInd : A.hasCallInd envCtx tgt cc spec)
    (hArgs : envGetList env argVars = argVals)
    (h : @EnvsEntails Prop_ A.logic Δp Δs
      (A.logic.bupd (A.logic.sepConj (spec.pre argVals)
        (SlCont (A.logic.sepForallT fun rets : List Val =>
          A.logic.sepImp (spec.post argVals rets)
            (wpOps A .erased envCtx cfg ab onExit rest (rets.reverse ++ env) k)))))) :
    @EnvsEntails Prop_ A.logic Δp Δs
      (wpOps A .erased envCtx cfg ab onExit (.callInd target cc argVars :: rest) env k) := by
  refine wpOps_callInd_mid_bupd (by rw [hTgt]; exact hInd)
    (by rw [hArgs]; exact h) (fun rets => by rw [hArgs]; exact apply_cont_wand A.logic rets)

/-- Indirect `Term.tailCallInd` on any `V4Arch` (with `|==>` absorption). -/
theorem envs_wpTerm_tailCallInd_wand {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {blkId : BlockId} {jump : BlockId → List Val → Prop_}
    {post tailPost : List Val → Prop_}
    {Δp Δs : Env Prop_} {target : VarId} {tgt : BitVec 64} {cc : CallConvId} {argVars : List VarId}
    {env argVals : List Val} {spec : V4CallSpec Prop_}
    (hTgt : (envGet env target).as64 = tgt)
    (hInd : A.hasCallInd envCtx tgt cc spec)
    (hArgs : envGetList env argVars = argVals)
    (h : @EnvsEntails Prop_ A.logic Δp Δs
      (A.logic.bupd (A.logic.sepConj (spec.pre argVals)
        (SlCont (A.logic.sepForallT fun rets : List Val =>
          A.logic.sepImp (spec.post argVals rets) (tailPost rets)))))) :
    @EnvsEntails Prop_ A.logic Δp Δs
      (wpTerm A .erased envCtx blkId jump post tailPost (.tailCallInd target cc argVars) env) := by
  refine wpTerm_tailCallInd_mid_bupd (by rw [hTgt]; exact hInd)
    (by rw [hArgs]; exact h) (fun rets => by rw [hArgs]; exact apply_cont_wand A.logic rets)

/-- Simplify `spec.pre` / `spec.post` in a call-wand goal using explicit equalities. -/
theorem envs_call_pre_eq {Prop_ : Type} [L : IpmLogic Prop_]
    {Δp Δs : Env Prop_} {P P' K : Prop_} (hEq : P = P')
    (h : EnvsEntails Δp Δs (L.sepConj P' K)) :
    EnvsEntails Δp Δs (L.sepConj P K) := by rwa [hEq]

theorem envs_call_pre_eq_bupd {Prop_ : Type} [L : IpmLogic Prop_]
    {Δp Δs : Env Prop_} {P P' K : Prop_} (hEq : P = P')
    (h : EnvsEntails Δp Δs (L.bupd (L.sepConj P' K))) :
    EnvsEntails Δp Δs (L.bupd (L.sepConj P K)) := by rwa [hEq]

/-- Introduce `∀ₛ rets, post rets -∗ K rets` (using `IpmLogic.sepForallT`) directly into `Δs`. -/
theorem envs_intro_call_cont {Prop_ : Type} [L : IpmLogic Prop_]
    (nm : String) {Δp Δs : Env Prop_} {post K : List Val → Prop_}
    (h : ∀ rets : List Val, EnvsEntails Δp (Env.mkNode Δs (.leaf nm (post rets))) (K rets)) :
    EnvsEntails Δp Δs (L.sepForallT fun rets : List Val => L.sepImp (post rets) (K rets)) := by
  unfold EnvsEntails at h ⊢
  refine L.sepForallT_intro fun rets => L.sepImp_intro ?_
  have hr := h rets
  rw [Env.interp_mkNode, Env.interp] at hr
  rw [L.sepConj_assoc]
  exact hr

/-! ## 5. Extended `blockAbsorbsBupdAuto` (`.load`, `.store`, `.storeAtm`, `.callInd`, `.undef`, & Raw `V4Arch`) -/

/-- Extended check that a block's remaining `ops` reach a `|==>`-absorbing operation
    (`.load`, `.store`, `.storeAtm`, `.callInd`, or `.call` when `allowDirectCall = true`)
    through pure / `Op.undef` steps, or fall through to `termAbsorbs`. -/
@[expose] def blockOpsAbsorbsBupdAuto (allowDirectCall : Bool) (termAbsorbs : Bool) : List Op → Bool
  | [] => termAbsorbs
  | .pure _ _ :: rest | .undef _ :: rest => blockOpsAbsorbsBupdAuto allowDirectCall termAbsorbs rest
  | .load _ _ :: _ | .store _ _ _ :: _ | .storeAtm _ _ _ _ :: _ | .callInd _ _ _ :: _ => true
  | .call _ _ _ :: _ => allowDirectCall
  | _ => false

/-- Extended decidable check that a `V4Block` absorbs `|==>` along pure/`undef` paths for both
    `progArch`/`progArchN` (`allowDirectCall = true`) and raw `V4Arch` (`allowDirectCall = false`). -/
@[expose] def blockAbsorbsBupdAuto (allowDirectCall : Bool) (fn : V4Fn) :
    Nat → BlockId → Bool → Bool
  | 0, _, _ => false
  | fuel + 1, blkId, postBupd =>
      match fn.blocks[blkId]? with
      | none => false
      | some blk =>
          let termAbsorbs :=
            match blk.term with
            | .tailCall _ _ _ => allowDirectCall
            | .tailCallInd _ _ _ => true
            | .ret _ => postBupd
            | .br tgt _ => blockAbsorbsBupdAuto allowDirectCall fn fuel tgt postBupd
            | .condBr _ tb _ eb _ =>
                blockAbsorbsBupdAuto allowDirectCall fn fuel tb postBupd &&
                blockAbsorbsBupdAuto allowDirectCall fn fuel eb postBupd
            | _ => false
          blockOpsAbsorbsBupdAuto allowDirectCall termAbsorbs blk.ops

private theorem wpBlockTerm_bupd_of_absorbsAuto_gen {Prop_ : Type} {A' : V4Arch Prop_}
    {envCtx : A'.EnvCtx} {cfg : A'.CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → Prop_}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A'.DivW) → Prop}
    {allowDirectCall : Bool} {fuel : Nat} {blkId : BlockId} {args : List Val} {postBupd : Bool}
    (hCall : allowDirectCall = true → ∀ sym cc argVars rest env k,
      A'.logic.Entails
        (A'.logic.bupd (wpOps A' .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k))
        (wpOps A' .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k))
    (hTail : allowDirectCall = true → ∀ bId sym cc argVars env,
      A'.logic.Entails
        (A'.logic.bupd
          (wpTerm A' .erased envCtx bId
            (wpBlockTerm A' .erased envCtx cfg fn ab post tailPost onExit)
            post tailPost (.tailCall sym cc argVars) env))
        (wpTerm A' .erased envCtx bId
          (wpBlockTerm A' .erased envCtx cfg fn ab post tailPost onExit)
          post tailPost (.tailCall sym cc argVars) env))
    (hPost : postBupd = true → ∀ vs, A'.logic.Entails (A'.logic.bupd (post vs)) (post vs))
    (hOk : blockAbsorbsBupdAuto allowDirectCall fn fuel blkId postBupd = true) :
    A'.logic.Entails
      (A'.logic.bupd (wpBlockTerm A' .erased envCtx cfg fn ab post tailPost onExit blkId args))
      (wpBlockTerm A' .erased envCtx cfg fn ab post tailPost onExit blkId args) := by
  induction fuel generalizing blkId args with
  | zero => simp [blockAbsorbsBupdAuto] at hOk
  | succ fuel ih =>
      unfold blockAbsorbsBupdAuto at hOk
      cases hBlk : fn.blocks[blkId]? with
      | none => simp [hBlk] at hOk
      | some blk =>
          simp only [hBlk] at hOk
          rw [wpBlockTerm_eq_step]
          unfold wpBlockStep; rw [hBlk]; dsimp only
          rw [A'.emitLeak_erased, A'.logic.emp_sepConj]
          let termAbsorbs :=
            match blk.term with
            | .tailCall _ _ _ => allowDirectCall
            | .tailCallInd _ _ _ => true
            | .ret _ => postBupd
            | .br tgt _ => blockAbsorbsBupdAuto allowDirectCall fn fuel tgt postBupd
            | .condBr _ tb _ eb _ =>
                blockAbsorbsBupdAuto allowDirectCall fn fuel tb postBupd &&
                blockAbsorbsBupdAuto allowDirectCall fn fuel eb postBupd
            | _ => false
          have hLoop : ∀ (ops : List Op) (env : List Val),
              blockOpsAbsorbsBupdAuto allowDirectCall termAbsorbs ops = true →
              A'.logic.Entails
                (A'.logic.bupd
                  (wpOps A' .erased envCtx cfg ab onExit ops env fun env' =>
                    wpTerm A' .erased envCtx blkId
                      (wpBlockTerm A' .erased envCtx cfg fn ab post tailPost onExit)
                      post tailPost blk.term env'))
                (wpOps A' .erased envCtx cfg ab onExit ops env fun env' =>
                  wpTerm A' .erased envCtx blkId
                    (wpBlockTerm A' .erased envCtx cfg fn ab post tailPost onExit)
                    post tailPost blk.term env') := by
            intro ops
            induction ops with
            | nil =>
                intro env hOps
                simp only [blockOpsAbsorbsBupdAuto] at hOps
                cases hT : blk.term with
                | tailCall sym cc argVars =>
                    simp only [termAbsorbs, hT] at hOps
                    exact hTail hOps blkId sym cc argVars env
                | tailCallInd target cc argVars =>
                    dsimp only [wpOps, wpTerm]
                    rw [A'.emitLeak_erased, A'.logic.emp_sepConj]
                    exact A'.logic.bupd_idemp _
                | ret retVars =>
                    simp only [termAbsorbs, hT] at hOps
                    exact hPost hOps (envGetList env retVars)
                | br tgt argVars =>
                    simp only [termAbsorbs, hT] at hOps
                    exact ih hOps
                | condBr cond tb tArgs eb eArgs =>
                    simp only [termAbsorbs, hT, Bool.and_eq_true] at hOps
                    dsimp only [wpOps, wpTerm]
                    rw [A'.emitLeak_erased, A'.logic.emp_sepConj]
                    split
                    · exact ih hOps.1
                    · exact ih hOps.2
                | _ => simp only [termAbsorbs, hT] at hOps; simp at hOps
            | cons op rest ihOps =>
                intro env hOps
                cases op with
                | pure pop argVars =>
                    simp only [blockOpsAbsorbsBupdAuto] at hOps
                    have hNext := ihOps (evalCorePureOp (A'.symAddr envCtx) ab (A'.tlsBase cfg) pop
                      (envGetList env argVars) :: env) hOps
                    exact (@instElimBupdWpOpsPure Prop_ A' envCtx cfg ab onExit pop argVars rest env _
                      (@ElimBupd.mk Prop_ A'.logic _ hNext)).elim_bupd
                | undef ty =>
                    simp only [blockOpsAbsorbsBupdAuto] at hOps
                    exact (@instElimBupdWpOpsUndef Prop_ A' envCtx cfg ab onExit ty rest env _
                      fun v => @ElimBupd.mk Prop_ A'.logic _ (ihOps (v :: env) hOps)).elim_bupd
                | load w a =>
                    exact (instElimBupdWpOpsLoad A' envCtx cfg ab onExit w a rest env _).elim_bupd
                | store w a v =>
                    exact (instElimBupdWpOpsStore A' envCtx cfg ab onExit w a v rest env _).elim_bupd
                | storeAtm w ord a v =>
                    dsimp only [wpOps, wpOp]
                    rw [A'.emitLeak_erased, A'.logic.emp_sepConj]
                    exact A'.logic.bupd_idemp _
                | callInd target cc argVars =>
                    dsimp only [wpOps, wpOp]
                    rw [A'.emitLeak_erased, A'.logic.emp_sepConj]
                    exact A'.logic.bupd_idemp _
                | call sym cc argVars =>
                    simp only [blockOpsAbsorbsBupdAuto] at hOps
                    exact hCall hOps sym cc argVars rest env _
                | _ => simp [blockOpsAbsorbsBupdAuto] at hOps
          exact hLoop blk.ops args.reverse hOk

/-- Eliminate `|==>` at a `progArch` `wpBlockTerm` via `blockAbsorbsBupdAuto true`. -/
theorem wpBlockTerm_bupd_of_absorbsAuto_prog {Prop_ : Type} {A : V4Arch Prop_}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → Prop_}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    [HasSyscallFrame A .erased]
    {fuel : Nat} {blkId : BlockId} {args : List Val} {postBupd : Bool}
    (hPost : postBupd = true → ∀ vs, A.logic.Entails (A.logic.bupd (post vs)) (post vs))
    (hOk : blockAbsorbsBupdAuto true fn fuel blkId postBupd = true) :
    A.logic.Entails
      (A.logic.bupd
        (wpBlockTerm (progArch A .erased P ext cfg onExit) .erased ext cfg fn ab post tailPost onExit blkId args))
      (wpBlockTerm (progArch A .erased P ext cfg onExit) .erased ext cfg fn ab post tailPost onExit blkId args) :=
  wpBlockTerm_bupd_of_absorbsAuto_gen
    (fun _ sym cc argVars rest env k =>
      (instElimBupdWpOpsProgCall A P ext cfg ab onExit sym cc argVars rest env k).elim_bupd)
    (fun _ bId sym cc argVars env =>
      (instElimBupdWpTermProgTailCall A P ext cfg bId onExit _ post tailPost sym cc argVars env).elim_bupd)
    hPost hOk

theorem wpBlockTerm_bupd_of_absorbsAuto_prog_false {Prop_ : Type} {A : V4Arch Prop_}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → Prop_}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    [HasSyscallFrame A .erased]
    {fuel : Nat} {blkId : BlockId} {args : List Val}
    (hOk : blockAbsorbsBupdAuto true fn fuel blkId false = true) :
    A.logic.Entails
      (A.logic.bupd
        (wpBlockTerm (progArch A .erased P ext cfg onExit) .erased ext cfg fn ab post tailPost onExit blkId args))
      (wpBlockTerm (progArch A .erased P ext cfg onExit) .erased ext cfg fn ab post tailPost onExit blkId args) :=
  wpBlockTerm_bupd_of_absorbsAuto_prog (fun h => Bool.noConfusion h) hOk

/-- Eliminate `|==>` at a `progArchN` `wpBlockTerm` via `blockAbsorbsBupdAuto true`. -/
theorem wpBlockTerm_bupd_of_absorbsAuto_progN {Prop_ : Type} {A : V4Arch Prop_}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → Prop_}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {d : Nat} [HasSyscallFrame A .erased]
    {fuel : Nat} {blkId : BlockId} {args : List Val} {postBupd : Bool}
    (hPost : postBupd = true → ∀ vs, A.logic.Entails (A.logic.bupd (post vs)) (post vs))
    (hOk : blockAbsorbsBupdAuto true fn fuel blkId postBupd = true) :
    A.logic.Entails
      (A.logic.bupd
        (wpBlockTerm (progArchN A .erased P ext cfg onExit d) .erased ext cfg fn ab post tailPost onExit blkId args))
      (wpBlockTerm (progArchN A .erased P ext cfg onExit d) .erased ext cfg fn ab post tailPost onExit blkId args) :=
  wpBlockTerm_bupd_of_absorbsAuto_gen
    (fun _ sym cc argVars rest env k =>
      (instElimBupdWpOpsProgCallN A P ext cfg ab onExit d sym cc argVars rest env k).elim_bupd)
    (fun _ bId sym cc argVars env =>
      (instElimBupdWpTermProgTailCallN A P ext cfg bId onExit _ post tailPost d sym cc argVars env).elim_bupd)
    hPost hOk

theorem wpBlockTerm_bupd_of_absorbsAuto_progN_false {Prop_ : Type} {A : V4Arch Prop_}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → Prop_}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {d : Nat} [HasSyscallFrame A .erased]
    {fuel : Nat} {blkId : BlockId} {args : List Val}
    (hOk : blockAbsorbsBupdAuto true fn fuel blkId false = true) :
    A.logic.Entails
      (A.logic.bupd
        (wpBlockTerm (progArchN A .erased P ext cfg onExit d) .erased ext cfg fn ab post tailPost onExit blkId args))
      (wpBlockTerm (progArchN A .erased P ext cfg onExit d) .erased ext cfg fn ab post tailPost onExit blkId args) :=
  wpBlockTerm_bupd_of_absorbsAuto_progN (fun h => Bool.noConfusion h) hOk

/-- Eliminate `|==>` at a raw `V4Arch` `wpBlockTerm` via `blockAbsorbsBupdAuto false`
    (absorbs through `.load`, `.store`, `.storeAtm`, `.callInd`, `.tailCallInd`, or `postBupd`). -/
theorem wpBlockTerm_bupd_of_absorbsAuto_raw {Prop_ : Type} {A : V4Arch Prop_}
    {ext : A.EnvCtx} {cfg : A.CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → Prop_}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {fuel : Nat} {blkId : BlockId} {args : List Val} {postBupd : Bool}
    (hPost : postBupd = true → ∀ vs, A.logic.Entails (A.logic.bupd (post vs)) (post vs))
    (hOk : blockAbsorbsBupdAuto false fn fuel blkId postBupd = true) :
    A.logic.Entails
      (A.logic.bupd
        (wpBlockTerm A .erased ext cfg fn ab post tailPost onExit blkId args))
      (wpBlockTerm A .erased ext cfg fn ab post tailPost onExit blkId args) :=
  wpBlockTerm_bupd_of_absorbsAuto_gen
    (fun h => Bool.noConfusion h)
    (fun h => Bool.noConfusion h)
    hPost hOk

theorem wpBlockTerm_bupd_of_absorbsAuto_raw_false {Prop_ : Type} {A : V4Arch Prop_}
    {ext : A.EnvCtx} {cfg : A.CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → Prop_}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {fuel : Nat} {blkId : BlockId} {args : List Val}
    (hOk : blockAbsorbsBupdAuto false fn fuel blkId false = true) :
    A.logic.Entails
      (A.logic.bupd
        (wpBlockTerm A .erased ext cfg fn ab post tailPost onExit blkId args))
      (wpBlockTerm A .erased ext cfg fn ab post tailPost onExit blkId args) :=
  wpBlockTerm_bupd_of_absorbsAuto_raw (fun h => Bool.noConfusion h) hOk

end ProofLib.Core.Auto.V5
