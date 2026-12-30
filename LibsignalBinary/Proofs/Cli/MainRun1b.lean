/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunEpilogue1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRun1a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.MainRunReloc3

/-!
# Shared V5 Block, IPM, & `CliAddressOwn` Helpers (`Cli.MainRun1b`)

Reusable `ElimBupd`/`ElimUninit`, `bupd` framing, `RawHeapBuf`, 248-byte split/join,
and fractional `dqHalf` `CliAddressOwn` borrow/rejoin lemmas shared across
`MainRunRecv1`, `MainRunRecv`, `MainRun1`, `MainRunInit*`, and `MainRunKeygen*`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Cli.MainRun1b

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_append ptsToUninit_add
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_assoc
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_mono bupd_intro
)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.V4 (AllocaId BlockId Op Val)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own RustBoxSliceOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressOwn)
open LibsignalBinary.Proofs.Cli.MainRunDefs (VecU8Tail rustVecU8Own_open_slice)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (RawHeapBuf bupd_vecTail_to_raw
  rawHeapBuf_ne_zero bupd_open_vec_raw)
open LibsignalBinary.Proofs.Cli.MainRun1a (cliRunFnSplit runArch runExtEnv runWpOps
  run_wpOps_elimBupd_call)
open LibsignalBinary.Proofs.Cli.MainRunReloc3 (leBytes64_readSlice0 ptsTo_join_slice128)

public section

/-! ## 1. IPM & `bupd` Combinators -/

theorem sepExists_l {α : Type} {Φ : α → SepProp} {R Q : SepProp}
    (h : ∀ x, (Φ x ∗ R) ⊢ Q) : ((∃ₛ x, Φ x) ∗ R) ⊢ Q := by
  rw [AtomSep.sepExists_sepConj_left]; exact sepExists_elim h

theorem pure_l {p : Prop} {A B Q : SepProp}
    (h : p → ((A ∗ B) ⊢ Q)) : ((⌜p⌝ ∗ A) ∗ B) ⊢ Q := by
  rw [sepConj_assoc]; exact pure_sepConj_elim_left h

theorem exists_intro_r {α : Sort _} {P : SepProp} {Φ : α → SepProp} (x : α)
    (h : P ⊢ Φ x) : P ⊢ ∃ₛ y, Φ y :=
  Entails.trans h (sepExists_intro Φ x)

theorem bupd_elim_l {A R Q : SepProp} [AtomSep.IPM.ElimBupd Q]
    (h : (A ∗ R) ⊢ Q) : (|==> A ∗ R) ⊢ Q :=
  Entails.trans (AtomSep.bupd_frame_r A R)
    (Entails.trans (bupd_mono h) (AtomSep.IPM.ElimBupd.elim_bupd (Q := Q)))

theorem bupd_merge (A B : SepProp) : (|==> A ∗ |==> B) ⊢ |==> (A ∗ B) :=
  bupd_elim_l (Entails.trans (by sep_perm : (A ∗ |==> B) ⊢ |==> B ∗ A)
    (bupd_elim_l (Entails.trans (by sep_perm : (B ∗ A) ⊢ A ∗ B) (bupd_intro _))))

theorem bupd_elim_2 {A B R Q : SepProp} [AtomSep.IPM.ElimBupd Q]
    (h : (A ∗ B ∗ R) ⊢ Q) : ((|==> A ∗ |==> B) ∗ R) ⊢ Q :=
  Entails.trans (sepConj_mono_left _ (bupd_merge A B))
    (bupd_elim_l (Entails.trans (Entails.of_eq (sepConj_assoc A B R)) h))

theorem bupd_elim_3 {A B C R Q : SepProp} [AtomSep.IPM.ElimBupd Q]
    (h : (A ∗ B ∗ C ∗ R) ⊢ Q) : ((|==> A ∗ |==> B ∗ |==> C) ∗ R) ⊢ Q :=
  Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono_right _ (bupd_merge B C))
    (bupd_merge A (B ∗ C))))
    (bupd_elim_l (Entails.trans (Entails.of_eq (sepConj_assoc A (B ∗ C) R))
      (Entails.trans (sepConj_mono_right _ (Entails.of_eq (sepConj_assoc B C R))) h)))

theorem bupd_elim_5 {A B C D E R Q : SepProp} [AtomSep.IPM.ElimBupd Q]
    (h : (A ∗ B ∗ C ∗ D ∗ E ∗ R) ⊢ Q) :
    ((|==> A ∗ |==> B ∗ |==> C ∗ |==> D ∗ |==> E) ∗ R) ⊢ Q := by
  have hm : (|==> A ∗ |==> B ∗ |==> C ∗ |==> D ∗ |==> E) ⊢ |==> (A ∗ B ∗ C ∗ D ∗ E) := by
    refine Entails.trans (sepConj_mono_right _
      (Entails.trans (sepConj_mono_right _
        (Entails.trans (sepConj_mono_right _ (bupd_merge D E)) (bupd_merge C (D ∗ E))))
        (bupd_merge B (C ∗ D ∗ E)))) (bupd_merge A (B ∗ C ∗ D ∗ E))
  exact Entails.trans (sepConj_mono_left _ hm)
    (bupd_elim_l (Entails.trans (by sep_perm) h))

/-! ## 2. `ElimBupd` / `ElimUninit` for `cliRunFnSplit` Blocks -/

instance instElimBupdRunWpOpsCall6 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {ccId : ProofLib.V4.CallConvId} {argVars : List ProofLib.V4.VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} :
    AtomSep.IPM.ElimBupd (runWpOps (onExit := onExit) pl ctx maxCallee ab
      (.call 6 ccId argVars :: rest) env k) :=
  run_wpOps_elimBupd_call (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 6) (cc := ccId) (argVars := argVars)
    (rest := rest) (env := env) (k := k) (by decide)

@[expose] def opsStartsWithPureThenBupd : List Op → Bool
  | .load _ _ :: _ | .store _ _ _ :: _ => true
  | .call sym _ _ :: _ => sym != 77
  | .pure _ _ :: rest => opsStartsWithPureThenBupd rest
  | _ => false

theorem elimBupd_runWpOps_of_pureThenBupd {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {k : List Val → SepProp} :
    ∀ (ops : List Op) (env : List Val),
      opsStartsWithPureThenBupd ops = true →
      AtomSep.IPM.ElimBupd (runWpOps (onExit := onExit) pl ctx maxCallee ab ops env k)
  | .load _ _ :: _, _, _ => MainRun1a.instRunElimBupdWpOpsLoad
  | .store _ _ _ :: _, _, _ => MainRun1a.instRunElimBupdWpOpsStore
  | .call sym cc argVars :: rest, env, h => by
      have hNe77 : sym ≠ 77 := by simpa [opsStartsWithPureThenBupd, bne_iff_ne] using h
      exact run_wpOps_elimBupd_call (onExit := onExit) (pl := pl) (ctx := ctx)
        (maxCallee := maxCallee) (ab := ab) (sym := sym) (cc := cc) (argVars := argVars)
        (rest := rest) (env := env) (k := k) hNe77
  | .pure pop argVars :: rest, env, h =>
      @MainRun1a.instRunElimBupdWpOpsPure onExit pl ctx maxCallee ab pop argVars rest env k
        (elimBupd_runWpOps_of_pureThenBupd (onExit := onExit) (pl := pl) (ctx := ctx)
          (maxCallee := maxCallee) (ab := ab) (k := k) rest
          (ProofLib.V4.evalCorePureOp (MainRun1a.runSymAddr pl) ab 0#64 pop
            (ProofLib.V4.envGetList env argVars) :: env) h)
  | [], _, h => by simp [opsStartsWithPureThenBupd] at h
  | .callInd _ _ _ :: _, _, h => by simp [opsStartsWithPureThenBupd] at h
  | .syscall _ _ :: _, _, h => by simp [opsStartsWithPureThenBupd] at h
  | .undef _ :: _, _, h => by simp [opsStartsWithPureThenBupd] at h
  | .assert _ :: _, _, h => by simp [opsStartsWithPureThenBupd] at h

@[expose] def opsAllPure : List Op → Bool
  | [] => true
  | .pure _ _ :: rest => opsAllPure rest
  | _ => false

theorem elimBupd_runWpOps_of_allPure {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {k : List Val → SepProp} :
    ∀ (ops : List Op) (env : List Val),
      opsAllPure ops = true →
      (∀ env', AtomSep.IPM.ElimBupd (k env')) →
      AtomSep.IPM.ElimBupd (runWpOps (onExit := onExit) pl ctx maxCallee ab ops env k)
  | [], env, _, hk =>
      @MainRun1a.instRunElimBupdWpOpsNil onExit pl ctx maxCallee ab env k (hk env)
  | .pure pop argVars :: rest, env, h, hk =>
      @MainRun1a.instRunElimBupdWpOpsPure onExit pl ctx maxCallee ab pop argVars rest env k
        (elimBupd_runWpOps_of_allPure (onExit := onExit) (pl := pl) (ctx := ctx)
          (maxCallee := maxCallee) (ab := ab) (k := k) rest
          (ProofLib.V4.evalCorePureOp (MainRun1a.runSymAddr pl) ab 0#64 pop
            (ProofLib.V4.envGetList env argVars) :: env) h hk)
  | .load _ _ :: _, _, h, _ => by simp [opsAllPure] at h
  | .store _ _ _ :: _, _, h, _ => by simp [opsAllPure] at h
  | .call _ _ _ :: _, _, h, _ => by simp [opsAllPure] at h
  | .callInd _ _ _ :: _, _, h, _ => by simp [opsAllPure] at h
  | .syscall _ _ :: _, _, h, _ => by simp [opsAllPure] at h
  | .undef _ :: _, _, h, _ => by simp [opsAllPure] at h
  | .assert _ :: _, _, h, _ => by simp [opsAllPure] at h

@[expose] def blkElimBupdFuel : Nat → BlockId → Bool
  | fuel, bid =>
    match cliRunFnSplit.blocks[bid]? with
    | none => false
    | some blk =>
      if opsStartsWithPureThenBupd blk.ops then true
      else match fuel with
        | 0 => false
        | fuel' + 1 =>
          if opsAllPure blk.ops then
            match blk.term with
            | .br tgt _ => blkElimBupdFuel fuel' tgt
            | .condBr _ tb _ eb _ => blkElimBupdFuel fuel' tb && blkElimBupdFuel fuel' eb
            | _ => false
          else false

theorem elimBupd_runWpBlock_fuel {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} :
    ∀ (fuel : Nat) (bid : BlockId) (args : List Val),
      blkElimBupdFuel fuel bid = true →
      AtomSep.IPM.ElimBupd (ProofLib.V4.wpBlockTerm (runArch (onExit := onExit) pl ctx maxCallee ab)
        .erased (runExtEnv (onExit := onExit) pl ctx maxCallee ab) {} cliRunFnSplit ab
        retPost tailPost (fun o _ => onExit o) bid args)
  | fuel, bid, args, hFuel => by
    have hStep := ProofLib.V4.wpBlockTerm_eq_step (runArch (onExit := onExit) pl ctx maxCallee ab)
      .erased (runExtEnv (onExit := onExit) pl ctx maxCallee ab) {} cliRunFnSplit ab
      retPost tailPost (fun o _ => onExit o) bid args
    rw [hStep]
    dsimp only [ProofLib.V4.wpBlockStep]
    cases hB : cliRunFnSplit.blocks[bid]? with
    | none => simp [blkElimBupdFuel, hB] at hFuel
    | some blk =>
      change AtomSep.IPM.ElimBupd
        (emp ∗ runWpOps (onExit := onExit) pl ctx maxCallee ab blk.ops args.reverse _)
      rw [AtomSep.emp_sepConj]
      by_cases hHead : opsStartsWithPureThenBupd blk.ops = true
      · exact elimBupd_runWpOps_of_pureThenBupd blk.ops args.reverse hHead
      · cases fuel with
        | zero => unfold blkElimBupdFuel at hFuel; simp [hB, hHead] at hFuel
        | succ fuel' =>
          unfold blkElimBupdFuel at hFuel
          simp only [hB, hHead, Bool.false_eq_true, ↓reduceIte] at hFuel
          by_cases hPure : opsAllPure blk.ops = true
          · simp only [hPure, ↓reduceIte] at hFuel
            refine elimBupd_runWpOps_of_allPure (onExit := onExit) (pl := pl) (ctx := ctx)
              (maxCallee := maxCallee) (ab := ab) blk.ops args.reverse hPure fun env' => ?_
            cases hT : blk.term with
            | br tgt argVars =>
              simp only [hT] at hFuel
              exact @ProofLib.Core.V5.instElimBupdWpTermBr SepProp _ _ _ _ _ _ tgt argVars env'
                (elimBupd_runWpBlock_fuel (onExit := onExit) (pl := pl) (ctx := ctx)
                  (maxCallee := maxCallee) (ab := ab) (retPost := retPost) (tailPost := tailPost)
                  fuel' tgt (ProofLib.V4.envGetList env' argVars) hFuel)
            | condBr condVar tb tArgs eb eArgs =>
              simp only [hT, Bool.and_eq_true] at hFuel
              exact @ProofLib.Core.V5.instElimBupdWpTermCondBr SepProp _ _ _ _ _ _ condVar tb tArgs eb eArgs env'
                (elimBupd_runWpBlock_fuel (onExit := onExit) (pl := pl) (ctx := ctx)
                  (maxCallee := maxCallee) (ab := ab) (retPost := retPost) (tailPost := tailPost)
                  fuel' tb (ProofLib.V4.envGetList env' tArgs) hFuel.1)
                (elimBupd_runWpBlock_fuel (onExit := onExit) (pl := pl) (ctx := ctx)
                  (maxCallee := maxCallee) (ab := ab) (retPost := retPost) (tailPost := tailPost)
                  fuel' eb (ProofLib.V4.envGetList env' eArgs) hFuel.2)
            | _ => simp [hT] at hFuel
          · simp [hPure] at hFuel

theorem elimBupd_runWpBlock_of_head_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} (bid : BlockId)
    (hHeadOk : blkElimBupdFuel 2 bid = true) :
    ∀ (args : List Val),
      AtomSep.IPM.ElimBupd (ProofLib.V4.wpBlockTerm (runArch (onExit := onExit) pl ctx maxCallee ab)
        .erased (runExtEnv (onExit := onExit) pl ctx maxCallee ab) {} cliRunFnSplit ab
        retPost tailPost (fun o _ => onExit o) bid args) :=
  fun args => elimBupd_runWpBlock_fuel 2 bid args hHeadOk

@[expose] def opsStartsWithPureThenLoad : List Op → Bool
  | .load _ _ :: _ => true
  | .pure _ _ :: rest => opsStartsWithPureThenLoad rest
  | _ => false

theorem elimUninit_runWpOps_of_pureThenLoad {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {k : List Val → SepProp} :
    ∀ (ops : List Op) (env : List Val),
      opsStartsWithPureThenLoad ops = true →
      AtomSep.IPM.ElimUninit (runWpOps (onExit := onExit) pl ctx maxCallee ab ops env k)
  | .load _ _ :: _, _, _ => MainRun1a.instRunElimUninitWpOpsLoad
  | .pure pop argVars :: rest, env, h =>
      @ProofLib.Arm64.V5.instElimUninitArm64MidWpOpsPure
        (MainRun1a.runChProg (onExit := onExit) pl ctx maxCallee ab)
        (runExtEnv (onExit := onExit) pl ctx maxCallee ab)
        { tlsBase := 0#64 } ab (fun o _ => onExit o) pop argVars rest env k
        (elimUninit_runWpOps_of_pureThenLoad (onExit := onExit) (pl := pl) (ctx := ctx)
          (maxCallee := maxCallee) (ab := ab) (k := k) rest _ h)
  | [], _, h => by simp [opsStartsWithPureThenLoad] at h
  | .store _ _ _ :: _, _, h => by simp [opsStartsWithPureThenLoad] at h
  | .call _ _ _ :: _, _, h => by simp [opsStartsWithPureThenLoad] at h
  | .callInd _ _ _ :: _, _, h => by simp [opsStartsWithPureThenLoad] at h
  | .syscall _ _ :: _, _, h => by simp [opsStartsWithPureThenLoad] at h
  | .undef _ :: _, _, h => by simp [opsStartsWithPureThenLoad] at h
  | .assert _ :: _, _, h => by simp [opsStartsWithPureThenLoad] at h

theorem elimUninit_runWpBlock_of_head_load {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} (bid : BlockId)
    (hHeadLoad : (cliRunFnSplit.blocks[bid]?.map fun b => opsStartsWithPureThenLoad b.ops) = some true) :
    ∀ (args : List Val),
      AtomSep.IPM.ElimUninit (ProofLib.V4.wpBlockTerm (runArch (onExit := onExit) pl ctx maxCallee ab)
        .erased (runExtEnv (onExit := onExit) pl ctx maxCallee ab) {} cliRunFnSplit ab
        retPost tailPost (fun o _ => onExit o) bid args) := fun args => by
  have hStep := ProofLib.V4.wpBlockTerm_eq_step (runArch (onExit := onExit) pl ctx maxCallee ab)
    .erased (runExtEnv (onExit := onExit) pl ctx maxCallee ab) {} cliRunFnSplit ab
    retPost tailPost (fun o _ => onExit o) bid args
  rw [hStep]
  dsimp only [ProofLib.V4.wpBlockStep]
  cases hB : cliRunFnSplit.blocks[bid]? with
  | none => rw [hB] at hHeadLoad; cases hHeadLoad
  | some blk =>
    rw [hB] at hHeadLoad
    change AtomSep.IPM.ElimUninit
      (emp ∗ runWpOps (onExit := onExit) pl ctx maxCallee ab blk.ops args.reverse _)
    rw [AtomSep.emp_sepConj]
    exact elimUninit_runWpOps_of_pureThenLoad blk.ops args.reverse (by simpa using hHeadLoad)

/-! ## 3. Memory Forget, `RawHeapBuf`, & 248-Byte Split/Join Helpers -/

theorem uninit_split {p : BitVec 64} {m n : Nat} (h : m + n ≤ 2 ^ 64) :
    ptsToUninit p (m + n) ⊢ ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n :=
  Entails.of_eq (ptsToUninit_add h)

theorem bupd_forget_bytes (p : BitVec 64) (bs : List (BitVec 8)) {n : Nat}
    (hlen : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  subst hlen; exact AtomSep.IPM.ptsTo_reclaim (addr := p) (bs := bs)

theorem bupd_forget_u64 (p v : BitVec 64) :
    ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 := by
  unfold ptsToU64; exact bupd_forget_bytes p (leBytes64 v) (by simp [leBytes64])

theorem bupd_forget_u32 (p : BitVec 64) (v : BitVec 32) :
    ptsToU32 p .full v ⊢ |==> ptsToUninit p 4 := by
  unfold ptsToU32; exact bupd_forget_bytes p (leBytes32 v) (by simp [leBytes32])

theorem bupd_forget_u8 (p : BitVec 64) (v : BitVec 8) :
    ptsToU8 p .full v ⊢ |==> ptsToUninit p 1 := by
  unfold ptsToU8; exact bupd_forget_bytes p [v] rfl

theorem leBytes128_append64 (hi lo : BitVec 64) :
    leBytes128 (hi ++ lo) = leBytes64 lo ++ leBytes64 hi := by
  have hlo : (hi ++ lo).extractLsb' 0 64 = lo := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi64
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi64]
  have hhi : (hi ++ lo).extractLsb' 64 64 = hi := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi64
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    have hge : ¬ (64 + i < 64) := by omega
    have hsub : 64 + i - 64 = i := by omega
    simp [hi64, hge, hsub]
  simp [leBytes128, hlo, hhi]

theorem bupd_rawHeapBuf_to_uninit (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (ptr : BitVec 64) (hNe : BitVec.ofNat 64 cap ≠ 0#64) (_h63 : cap < 2 ^ 63) :
    RawHeapBuf block cap ptr ⊢ ⌜0 < cap ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr cap ∗ block ptr cap := by
  have hCapNe : cap ≠ 0 := by intro h; subst h; exact hNe rfl
  rw [rawHeapBuf_ne_zero block ptr hCapNe]
  refine pure_sepConj_elim_left fun hPtr => ?_
  exact pure_sepConj_intro_left ⟨Nat.pos_of_ne_zero hCapNe, hPtr⟩ Entails.rfl

theorem rawHeapBuf_eq_emp_of_zero (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (ptr : BitVec 64) (hZ : BitVec.ofNat 64 cap = 0#64) (h63 : cap < 2 ^ 63) :
    RawHeapBuf block cap ptr = emp := by
  have hCap : cap = 0 := by
    have h := congrArg BitVec.toNat hZ
    simp only [BitVec.toNat_ofNat] at h
    omega
  subst hCap; rfl

theorem rustBoxSliceOwn_close_live (block : BitVec 64 → Nat → SepProp)
    {hdrPtr sPtr : BitVec 64} {bs : List (BitVec 8)}
    (h16 : hdrPtr.toNat + 16 ≤ 2 ^ 64) (h63 : bs.length < 2 ^ 63)
    (hNe : sPtr ≠ 0#64) (hBnd : sPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full sPtr ∗
      ptsToU64 (hdrPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo sPtr .full bs ∗
      (if bs.length ≠ 0 then block sPtr bs.length else emp)) ⊢
      RustBoxSliceOwn block hdrPtr .full bs := by
  unfold RustBoxSliceOwn
  refine exists_intro_r sPtr (pure_sepConj_intro_left ⟨h16, h63, hNe, hBnd⟩ ?_)
  by_cases h0 : bs.length = 0
  · have hnil : bs = [] := List.eq_nil_of_length_eq_zero h0
    subst hnil
    simp only [List.length_nil, ne_eq, not_true_eq_false, ↓reduceIte, AtomSep.ptsTo_nil]
    sep_perm
  · simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte]; sep_perm

theorem ptsTo_split_248 {src : BitVec 64} {bs : List (BitVec 8)}
    (hbnd : src.toNat + 248 ≤ 2 ^ 64) (hlen : bs.length = 248) :
    ptsTo src .full bs ⊢
      ptsToU64 src .full (word64OfBytesLE (AtomSep.Pure.readSlice bs 0 8) 0) ∗
      ptsToU128 (src + 8#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 8 16) 0) ∗
      ptsToU128 (src + 24#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 24 16) 0) ∗
      ptsToU128 (src + 40#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 40 16) 0) ∗
      ptsToU128 (src + 56#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 56 16) 0) ∗
      ptsToU128 (src + 72#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 72 16) 0) ∗
      ptsToU128 (src + 88#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 88 16) 0) ∗
      ptsToU128 (src + 104#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 104 16) 0) ∗
      ptsToU128 (src + 120#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 120 16) 0) ∗
      ptsToU128 (src + 136#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 136 16) 0) ∗
      ptsToU128 (src + 152#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 152 16) 0) ∗
      ptsToU128 (src + 168#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 168 16) 0) ∗
      ptsToU128 (src + 184#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 184 16) 0) ∗
      ptsToU128 (src + 200#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 200 16) 0) ∗
      ptsToU128 (src + 216#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 216 16) 0) ∗
      ptsToU128 (src + 232#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 232 16) 0) := by
  have h248 : bs = bs.take 248 := by rw [List.take_of_length_le (by omega)]
  conv_lhs => rw [h248]
  rw [← ptsTo_join_slice128 (dst := src) (bs := bs) (off := 232) (by omega) (by omega),
    ← ptsTo_join_slice128 (dst := src) (bs := bs) (off := 216) (by omega) (by omega),
    ← ptsTo_join_slice128 (dst := src) (bs := bs) (off := 200) (by omega) (by omega),
    ← ptsTo_join_slice128 (dst := src) (bs := bs) (off := 184) (by omega) (by omega),
    ← ptsTo_join_slice128 (dst := src) (bs := bs) (off := 168) (by omega) (by omega),
    ← ptsTo_join_slice128 (dst := src) (bs := bs) (off := 152) (by omega) (by omega),
    ← ptsTo_join_slice128 (dst := src) (bs := bs) (off := 136) (by omega) (by omega),
    ← ptsTo_join_slice128 (dst := src) (bs := bs) (off := 120) (by omega) (by omega),
    ← ptsTo_join_slice128 (dst := src) (bs := bs) (off := 104) (by omega) (by omega),
    ← ptsTo_join_slice128 (dst := src) (bs := bs) (off := 88) (by omega) (by omega),
    ← ptsTo_join_slice128 (dst := src) (bs := bs) (off := 72) (by omega) (by omega),
    ← ptsTo_join_slice128 (dst := src) (bs := bs) (off := 56) (by omega) (by omega),
    ← ptsTo_join_slice128 (dst := src) (bs := bs) (off := 40) (by omega) (by omega),
    ← ptsTo_join_slice128 (dst := src) (bs := bs) (off := 24) (by omega) (by omega),
    ← ptsTo_join_slice128 (dst := src) (bs := bs) (off := 8) (by omega) (by omega)]
  have h8 : ptsTo src .full (bs.take 8) =
      ptsToU64 src .full (word64OfBytesLE (AtomSep.Pure.readSlice bs 0 8) 0) := by
    unfold ptsToU64
    have h := leBytes64_readSlice0 (bs := bs) (off := 0) (by omega)
    simpa only [List.drop_zero] using congrArg (ptsTo src .full) h.symm
  rw [h8]; sep_perm

theorem ptsTo_join_248 {dst : BitVec 64} {bs : List (BitVec 8)}
    (hbnd : dst.toNat + 248 ≤ 2 ^ 64) (hlen : bs.length = 248) :
    (ptsToU64 dst .full (word64OfBytesLE (AtomSep.Pure.readSlice bs 0 8) 0) ∗
      ptsToU128 (dst + 8#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 8 16) 0) ∗
      ptsToU128 (dst + 24#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 24 16) 0) ∗
      ptsToU128 (dst + 40#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 40 16) 0) ∗
      ptsToU128 (dst + 56#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 56 16) 0) ∗
      ptsToU128 (dst + 72#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 72 16) 0) ∗
      ptsToU128 (dst + 88#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 88 16) 0) ∗
      ptsToU128 (dst + 104#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 104 16) 0) ∗
      ptsToU128 (dst + 120#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 120 16) 0) ∗
      ptsToU128 (dst + 136#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 136 16) 0) ∗
      ptsToU128 (dst + 152#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 152 16) 0) ∗
      ptsToU128 (dst + 168#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 168 16) 0) ∗
      ptsToU128 (dst + 184#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 184 16) 0) ∗
      ptsToU128 (dst + 200#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 200 16) 0) ∗
      ptsToU128 (dst + 216#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 216 16) 0) ∗
      ptsToU128 (dst + 232#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 232 16) 0)) ⊢
      ptsTo dst .full bs := by
  have h248 : bs = bs.take 248 := by rw [List.take_of_length_le (by omega)]
  conv_rhs => rw [h248]
  rw [← ptsTo_join_slice128 (dst := dst) (bs := bs) (off := 232) (by omega) (by omega),
    ← ptsTo_join_slice128 (dst := dst) (bs := bs) (off := 216) (by omega) (by omega),
    ← ptsTo_join_slice128 (dst := dst) (bs := bs) (off := 200) (by omega) (by omega),
    ← ptsTo_join_slice128 (dst := dst) (bs := bs) (off := 184) (by omega) (by omega),
    ← ptsTo_join_slice128 (dst := dst) (bs := bs) (off := 168) (by omega) (by omega),
    ← ptsTo_join_slice128 (dst := dst) (bs := bs) (off := 152) (by omega) (by omega),
    ← ptsTo_join_slice128 (dst := dst) (bs := bs) (off := 136) (by omega) (by omega),
    ← ptsTo_join_slice128 (dst := dst) (bs := bs) (off := 120) (by omega) (by omega),
    ← ptsTo_join_slice128 (dst := dst) (bs := bs) (off := 104) (by omega) (by omega),
    ← ptsTo_join_slice128 (dst := dst) (bs := bs) (off := 88) (by omega) (by omega),
    ← ptsTo_join_slice128 (dst := dst) (bs := bs) (off := 72) (by omega) (by omega),
    ← ptsTo_join_slice128 (dst := dst) (bs := bs) (off := 56) (by omega) (by omega),
    ← ptsTo_join_slice128 (dst := dst) (bs := bs) (off := 40) (by omega) (by omega),
    ← ptsTo_join_slice128 (dst := dst) (bs := bs) (off := 24) (by omega) (by omega),
    ← ptsTo_join_slice128 (dst := dst) (bs := bs) (off := 8) (by omega) (by omega)]
  have h8 : ptsTo dst .full (bs.take 8) =
      ptsToU64 dst .full (word64OfBytesLE (AtomSep.Pure.readSlice bs 0 8) 0) := by
    unfold ptsToU64
    have h := leBytes64_readSlice0 (bs := bs) (off := 0) (by omega)
    simpa only [List.drop_zero] using congrArg (ptsTo dst .full) h.symm
  rw [h8]; sep_perm

theorem ptsToUninit_split_248 (dst : BitVec 64) :
    ptsToUninit dst 248 ⊢
      ptsToUninit dst 8 ∗
      ptsToUninit (dst + 8#64) 16 ∗ ptsToUninit (dst + 24#64) 16 ∗
      ptsToUninit (dst + 40#64) 16 ∗ ptsToUninit (dst + 56#64) 16 ∗
      ptsToUninit (dst + 72#64) 16 ∗ ptsToUninit (dst + 88#64) 16 ∗
      ptsToUninit (dst + 104#64) 16 ∗ ptsToUninit (dst + 120#64) 16 ∗
      ptsToUninit (dst + 136#64) 16 ∗ ptsToUninit (dst + 152#64) 16 ∗
      ptsToUninit (dst + 168#64) 16 ∗ ptsToUninit (dst + 184#64) 16 ∗
      ptsToUninit (dst + 200#64) 16 ∗ ptsToUninit (dst + 216#64) 16 ∗
      ptsToUninit (dst + 232#64) 16 := by
  have step : ∀ (k m n : Nat), m + n ≤ 2 ^ 64 →
      ptsToUninit (dst + BitVec.ofNat 64 k) (m + n) =
        (ptsToUninit (dst + BitVec.ofNat 64 k) m ∗
         ptsToUninit (dst + BitVec.ofNat 64 (k + m)) n) := fun k m n h => by
    rw [ptsToUninit_add (addr := dst + BitVec.ofNat 64 k) (m := m) (n := n) h,
      BitVec.add_assoc, ← BitVec.ofNat_add]
  have h0 : ptsToUninit dst 248 = (ptsToUninit dst 8 ∗ ptsToUninit (dst + 8#64) 240) :=
    ptsToUninit_add (addr := dst) (m := 8) (n := 240) (by omega)
  rw [h0]
  rw [step 8 16 224 (by omega), step 24 16 208 (by omega), step 40 16 192 (by omega),
    step 56 16 176 (by omega), step 72 16 160 (by omega), step 88 16 144 (by omega),
    step 104 16 128 (by omega), step 120 16 112 (by omega), step 136 16 96 (by omega),
    step 152 16 80 (by omega), step 168 16 64 (by omega), step 184 16 48 (by omega),
    step 200 16 32 (by omega), step 216 16 16 (by omega)]
  exact Entails.rfl

theorem word64_readSlice0_eq (bs : List (BitVec 8)) :
    word64OfBytesLE (AtomSep.Pure.readSlice bs 0 8) 0 = word64OfBytesLE bs 0 := by
  have hget : ∀ i < 8, (AtomSep.Pure.readSlice bs 0 8).getD i 0#8 = bs.getD i 0#8 := fun i hi => by
    unfold AtomSep.Pure.readSlice
    simp only [List.drop_zero, List.getD_eq_getElem?_getD, List.getElem?_take, hi, ↓reduceIte]
  unfold word64OfBytesLE word32OfBytesLE
  simp only [Nat.zero_add, hget 0 (by omega), hget 1 (by omega), hget 2 (by omega),
    hget 3 (by omega), hget 4 (by omega), hget 5 (by omega), hget 6 (by omega), hget 7 (by omega)]

/-! ## 4. `CliAddressOwn` Relocation & Fractional `dqHalf` Borrow/Rejoin -/

theorem cliAddressOwn_split_w128 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (name : List (BitVec 8)) (dev : BitVec 8) :
    CliAddressOwn block ptr .full name dev ⊢
      ∃ₛ (cap : Nat) (bufPtr : BitVec 64) (pad7 : List (BitVec 8)),
        ⌜ptr.toNat + 32 ≤ 2 ^ 64 ∧ name.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64 ∧ pad7.length = 7⌝ ∗
        ptsToU128 ptr .full (bufPtr ++ BitVec.ofNat 64 cap) ∗
        ptsTo (ptr + 16#64) .full (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7) ∗
        ptsTo bufPtr .full name ∗
        VecU8Tail block cap bufPtr .full name := by
  unfold CliAddressOwn
  refine sepExists_elim fun pad7 => pure_sepConj_elim_left fun ⟨hp32, hpad7⟩ => ?_
  refine Entails.trans (sepConj_mono_left _ (rustVecU8Own_open_slice block ptr .full name)) ?_
  refine sepExists_l fun cap => sepExists_l fun bufPtr =>
    pure_l fun ⟨_, hle, hc63, hne, hbnd⟩ => ?_
  have hlo : (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr) ⊢
      ptsToU128 ptr .full (bufPtr ++ BitVec.ofNat 64 cap) := by
    unfold ptsToU64 ptsToU128
    rw [leBytes128_append64, ptsTo_append (by simp [leBytes64])]
    simp only [leBytes64, List.length_cons, List.length_nil]
    exact Entails.rfl
  have hhi : (ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 name.length) ∗
      ptsToU8 (ptr + 24#64) .full dev ∗ ptsTo (ptr + 25#64) .full pad7) ⊢
      ptsTo (ptr + 16#64) .full (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7) := by
    unfold ptsToU64 ptsToU8
    rw [ptsTo_append (by simp [leBytes64, hpad7]), ptsTo_append (by simp [leBytes64])]
    have h16 : (leBytes64 (BitVec.ofNat 64 name.length)).length = 8 := by simp [leBytes64]
    simp only [List.length_append, h16, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]
    sep_perm
  refine exists_intro_r cap (exists_intro_r bufPtr (exists_intro_r pad7 ?_))
  refine pure_sepConj_intro_left ⟨hp32, hle, hc63, hne, hbnd.1, hpad7⟩ ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr) ∗
      (ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 name.length) ∗
        ptsToU8 (ptr + 24#64) .full dev ∗ ptsTo (ptr + 25#64) .full pad7) ∗
      (ptsTo bufPtr .full name ∗ VecU8Tail block cap bufPtr .full name)) ?_
  exact sepConj_mono hlo (sepConj_mono hhi Entails.rfl)

theorem cliAddressOwn_of_parts (block : BitVec 64 → Nat → SepProp)
    {dst bufPtr : BitVec 64} {cap : Nat} {name pad7 : List (BitVec 8)} {dev : BitVec 8}
    (hdst : dst.toNat + 32 ≤ 2 ^ 64) (hle : name.length ≤ cap) (hc63 : cap < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + cap ≤ 2 ^ 64) (hpad7 : pad7.length = 7) :
    (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (dst + 8#64) .full bufPtr ∗
      ptsTo (dst + 16#64) .full (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7) ∗
      ptsTo bufPtr .full name ∗
      VecU8Tail block cap bufPtr .full name) ⊢
      CliAddressOwn block dst .full name dev := by
  unfold CliAddressOwn RustVecU8Own VecU8Tail
  refine exists_intro_r pad7 (pure_sepConj_intro_left ⟨hdst, hpad7⟩ ?_)
  have hhi : ptsTo (dst + 16#64) .full (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7) ⊢
      ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 name.length) ∗
      ptsToU8 (dst + 24#64) .full dev ∗ ptsTo (dst + 25#64) .full pad7 := by
    unfold ptsToU64 ptsToU8
    rw [ptsTo_append (by simp [leBytes64, hpad7]), ptsTo_append (by simp [leBytes64])]
    have h16 : (leBytes64 (BitVec.ofNat 64 name.length)).length = 8 := by simp [leBytes64]
    simp only [List.length_append, h16, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]
    sep_perm
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsTo (dst + 16#64) .full (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hhi) ?_
  have hVec : (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (dst + 8#64) .full bufPtr ∗
      ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 name.length) ∗
      ptsTo bufPtr .full name ∗
      (if cap = 0 then emp else ptsToUninit (bufPtr + BitVec.ofNat 64 name.length) (cap - name.length) ∗
        block bufPtr cap)) ⊢
      ∃ₛ (c : Nat) (p : BitVec 64),
        ⌜dst.toNat + 24 ≤ 2 ^ 64 ∧ name.length ≤ c ∧ c < 2 ^ 63 ∧ p ≠ 0#64 ∧ p.toNat + c ≤ 2 ^ 64⌝ ∗
        ptsToU64 dst .full (BitVec.ofNat 64 c) ∗ ptsToU64 (dst + 8#64) .full p ∗
        ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 name.length) ∗
        (if c = 0 then emp else ptsTo p .full name ∗
            ptsToUninit (p + BitVec.ofNat 64 name.length) (c - name.length) ∗ block p c) := by
    refine exists_intro_r cap (exists_intro_r bufPtr
      (pure_sepConj_intro_left ⟨by omega, hle, hc63, hne, hbnd⟩ ?_))
    by_cases h0 : cap = 0
    · subst h0
      have hNil : name = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hNil
      simp only [↓reduceIte, AtomSep.ptsTo_nil]; sep_perm
    · simp only [h0, ↓reduceIte]; sep_perm
  simp only [↓reduceIte]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (dst + 8#64) .full bufPtr ∗
        ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 name.length) ∗
        ptsTo bufPtr .full name ∗
        (if cap = 0 then emp else ptsToUninit (bufPtr + BitVec.ofNat 64 name.length) (cap - name.length) ∗
          block bufPtr cap)) ∗
      (ptsToU8 (dst + 24#64) .full dev ∗ ptsTo (dst + 25#64) .full pad7)) ?_
  exact sepConj_mono hVec Entails.rfl

theorem cliAddressOwn_of_w128 (block : BitVec 64 → Nat → SepProp)
    {dst bufPtr : BitVec 64} {cap : Nat} {name pad7 : List (BitVec 8)} {dev : BitVec 8}
    (hdst : dst.toNat + 32 ≤ 2 ^ 64) (hle : name.length ≤ cap) (hc63 : cap < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + cap ≤ 2 ^ 64) (hpad7 : pad7.length = 7) :
    (ptsToU128 dst .full (bufPtr ++ BitVec.ofNat 64 cap) ∗
      ptsTo (dst + 16#64) .full (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7) ∗
      ptsTo bufPtr .full name ∗
      VecU8Tail block cap bufPtr .full name) ⊢
      CliAddressOwn block dst .full name dev := by
  have hlo : ptsToU128 dst .full (bufPtr ++ BitVec.ofNat 64 cap) ⊢
      ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (dst + 8#64) .full bufPtr := by
    unfold ptsToU128 ptsToU64
    rw [leBytes128_append64, ptsTo_append (by simp [leBytes64])]
    simp only [leBytes64, List.length_cons, List.length_nil]
    exact Entails.rfl
  exact Entails.trans (sepConj_mono_left _ hlo)
    (Entails.trans (by sep_perm) (cliAddressOwn_of_parts block hdst hle hc63 hne hbnd hpad7))

theorem bupd_cliAddressOwn_to_drop_hdr (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (name : List (BitVec 8)) (dev : BitVec 8) :
    CliAddressOwn block ptr .full name dev ⊢
      |==> ∃ₛ (cap : Nat) (bufPtr : BitVec 64),
        ⌜cap < 2 ^ 63⌝ ∗
        ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ptr + 8#64) .full bufPtr ∗
        RawHeapBuf block cap bufPtr ∗
        ptsToUninit (ptr + 16#64) 16 := by
  unfold CliAddressOwn
  refine sepExists_elim fun pad7 => pure_sepConj_elim_left fun ⟨_, hpad7⟩ => ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ RustVecU8Own block ptr .full name ∗ (ptsToU8 (ptr + 24#64) .full dev ∗ ptsTo (ptr + 25#64) .full pad7)) ?_
  refine Entails.trans (sepConj_mono (bupd_open_vec_raw block ptr name)
    (sepConj_mono (bupd_forget_u8 _ _) (bupd_forget_bytes _ _ hpad7))) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) ?_
  refine Entails.trans (bupd_merge _ _) ?_
  refine Entails.trans (bupd_mono ?_) (Entails.of_eq (AtomSep.bupd_trans _))
  refine sepExists_l fun cap => sepExists_l fun bufPtr =>
    pure_l fun ⟨_, _, hc63, _, _⟩ => ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 name.length) ∗
      (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
        RawHeapBuf block cap bufPtr ∗ ptsToUninit (ptr + 24#64) 1 ∗ ptsToUninit (ptr + 25#64) 7)) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_forget_u64 _ _)) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_)
  have h16 : (ptsToUninit (ptr + 16#64) 8 ∗ ptsToUninit (ptr + 24#64) 1 ∗ ptsToUninit (ptr + 25#64) 7) ⊢
      ptsToUninit (ptr + 16#64) 16 := by
    have h1 := ptsToUninit_add (addr := ptr + 24#64) (m := 1) (n := 7) (by decide)
    have h2 := ptsToUninit_add (addr := ptr + 16#64) (m := 8) (n := 8) (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
    rw [h2, h1]; exact Entails.rfl
  refine exists_intro_r cap (exists_intro_r bufPtr (pure_sepConj_intro_left hc63 ?_))
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ptr + 16#64) 8 ∗ ptsToUninit (ptr + 24#64) 1 ∗ ptsToUninit (ptr + 25#64) 7) ∗ _) ?_
  exact Entails.trans (sepConj_mono_left _ h16) (by sep_perm)

@[expose] def dqHalf : Dfrac := .own AtomSep.Qp.full.div2

theorem dqHalf_ne_full : dqHalf ≠ Dfrac.full := by
  intro h
  have hq : AtomSep.Qp.full.div2 = AtomSep.Qp.full := Dfrac.own.inj h
  have hv := congrArg AtomSep.Qp.val hq
  dsimp only [AtomSep.Qp.div2, AtomSep.Qp.full] at hv
  grind

theorem ptsTo_halve_full (addr : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo addr .full bs = (ptsTo addr dqHalf bs ∗ ptsTo addr dqHalf bs) :=
  AtomSep.ptsTo_halve addr AtomSep.Qp.full bs

theorem ptsToU64_halve_full (addr w : BitVec 64) :
    ptsToU64 addr .full w = (ptsToU64 addr dqHalf w ∗ ptsToU64 addr dqHalf w) :=
  ptsTo_halve_full addr (leBytes64 w)

theorem ptsToU64_rejoin_half (addr w1 w2 : BitVec 64) :
    (ptsToU64 addr dqHalf w1 ∗ ptsToU64 addr dqHalf w2) ⊢ (⌜w1 = w2⌝ ∗ ptsToU64 addr .full w2) := by
  have hag : (ptsToU64 addr dqHalf w1 ∗ ptsToU64 addr dqHalf w2) ⊢ ⌜w1 = w2⌝ := by
    refine Entails.trans (AtomSep.ptsTo_agree (by simp [leBytes64])) (AtomSep.pure_elim fun h => AtomSep.pure_intro ?_)
    have h1 := congrArg (fun bs => word64OfBytesLE bs 0) h
    simpa [AtomSep.word64OfBytesLE_leBytes64] using h1
  refine Entails.trans (AtomSep.assert_pure_left hag) (pure_sepConj_elim_left fun hEq => ?_)
  subst hEq
  rw [← ptsToU64_halve_full]
  exact pure_sepConj_intro_left rfl Entails.rfl

theorem ptsTo_rejoin_half (addr : BitVec 64) (bs1 bs2 : List (BitVec 8))
    (hlen : bs1.length = bs2.length) :
    (ptsTo addr dqHalf bs1 ∗ ptsTo addr dqHalf bs2) ⊢ (⌜bs1 = bs2⌝ ∗ ptsTo addr .full bs2) := by
  have hag : (ptsTo addr dqHalf bs1 ∗ ptsTo addr dqHalf bs2) ⊢ ⌜bs1 = bs2⌝ :=
    AtomSep.ptsTo_agree hlen
  refine Entails.trans (AtomSep.assert_pure_left hag) (pure_sepConj_elim_left fun hEq => ?_)
  subst hEq
  rw [← ptsTo_halve_full]
  exact pure_sepConj_intro_left rfl Entails.rfl

theorem cliAddressOwn_borrow_half (block : BitVec 64 → Nat → SepProp)
    {dst bufPtr : BitVec 64} {cap : Nat} {name pad7 : List (BitVec 8)} {dev : BitVec 8}
    (hdst : dst.toNat + 32 ≤ 2 ^ 64) (hle : name.length ≤ cap) (hc63 : cap < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + cap ≤ 2 ^ 64) (hpad7 : pad7.length = 7) :
    (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (dst + 8#64) .full bufPtr ∗
      ptsTo (dst + 16#64) .full (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7) ∗
      ptsTo bufPtr .full name ∗
      VecU8Tail block cap bufPtr .full name) ⊢
      CliAddressOwn block dst dqHalf name dev ∗
      (ptsToU64 dst dqHalf (BitVec.ofNat 64 cap) ∗
        ptsToU64 (dst + 8#64) dqHalf bufPtr ∗
        ptsTo (dst + 16#64) dqHalf (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7) ∗
        (if cap = 0 then emp else ptsTo bufPtr dqHalf name) ∗
        VecU8Tail block cap bufPtr .full name) := by
  rw [ptsToU64_halve_full dst, ptsToU64_halve_full (dst + 8#64),
    ptsTo_halve_full (dst + 16#64)]
  have hBuf : ptsTo bufPtr .full name ⊢
      (if cap = 0 then emp else ptsTo bufPtr dqHalf name) ∗
      (if cap = 0 then emp else ptsTo bufPtr dqHalf name) := by
    by_cases h0 : cap = 0
    · subst h0
      have hNil : name = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hNil; simp only [↓reduceIte, AtomSep.ptsTo_nil]; sep_perm
    · simp only [h0, ↓reduceIte]
      rw [← ptsTo_halve_full]; exact Entails.rfl
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo bufPtr .full name ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hBuf) ?_
  have hBuild : (ptsToU64 dst dqHalf (BitVec.ofNat 64 cap) ∗
      ptsToU64 (dst + 8#64) dqHalf bufPtr ∗
      ptsTo (dst + 16#64) dqHalf (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7) ∗
      (if cap = 0 then emp else ptsTo bufPtr dqHalf name)) ⊢
      CliAddressOwn block dst dqHalf name dev := by
    unfold CliAddressOwn RustVecU8Own
    refine exists_intro_r pad7 (pure_sepConj_intro_left ⟨hdst, hpad7⟩ ?_)
    have hhi : ptsTo (dst + 16#64) dqHalf (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7) ⊢
        ptsToU64 (dst + 16#64) dqHalf (BitVec.ofNat 64 name.length) ∗
        ptsToU8 (dst + 24#64) dqHalf dev ∗ ptsTo (dst + 25#64) dqHalf pad7 := by
      unfold ptsToU64 ptsToU8
      rw [ptsTo_append (by simp [leBytes64, hpad7]), ptsTo_append (by simp [leBytes64])]
      have h16 : (leBytes64 (BitVec.ofNat 64 name.length)).length = 8 := by simp [leBytes64]
      simp only [List.length_append, h16, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]
      sep_perm
    refine Entails.trans (by sep_perm :
      _ ⊢ ptsTo (dst + 16#64) dqHalf (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hhi) ?_
    simp only [dqHalf_ne_full, ↓reduceIte, AtomSep.sepConj_emp]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 dst dqHalf (BitVec.ofNat 64 cap) ∗
          ptsToU64 (dst + 8#64) dqHalf bufPtr ∗
          ptsToU64 (dst + 16#64) dqHalf (BitVec.ofNat 64 name.length) ∗
          (if cap = 0 then emp else ptsTo bufPtr dqHalf name)) ∗
        ptsToU8 (dst + 24#64) dqHalf dev ∗ ptsTo (dst + 25#64) dqHalf pad7) ?_
    exact sepConj_mono_left _ (exists_intro_r cap (exists_intro_r bufPtr
      (pure_sepConj_intro_left ⟨by omega, hle, hc63, hne, hbnd⟩ Entails.rfl)))
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 dst dqHalf (BitVec.ofNat 64 cap) ∗
        ptsToU64 (dst + 8#64) dqHalf bufPtr ∗
        ptsTo (dst + 16#64) dqHalf (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7) ∗
        (if cap = 0 then emp else ptsTo bufPtr dqHalf name)) ∗ _) ?_
  exact sepConj_mono hBuild (by sep_perm)

theorem bupd_cliAddressOwn_rejoin_half (block : BitVec 64 → Nat → SepProp)
    {dst bufPtr : BitVec 64} {cap : Nat} {name pad7 : List (BitVec 8)} {dev : BitVec 8}
    (hle : name.length ≤ cap) (hc63 : cap < 2 ^ 63) (hne : bufPtr ≠ 0#64) (hpad7 : pad7.length = 7) :
    (CliAddressOwn block dst dqHalf name dev ∗
      ptsToU64 dst dqHalf (BitVec.ofNat 64 cap) ∗
      ptsToU64 (dst + 8#64) dqHalf bufPtr ∗
      ptsTo (dst + 16#64) dqHalf (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7) ∗
      (if cap = 0 then emp else ptsTo bufPtr dqHalf name) ∗
      VecU8Tail block cap bufPtr .full name) ⊢
      |==> (ptsToUninit dst 32 ∗ RawHeapBuf block cap bufPtr) := by
  unfold CliAddressOwn RustVecU8Own
  refine sepExists_l fun pad7' => pure_l fun ⟨_, hpad7'⟩ => ?_
  rw [sepConj_assoc, sepConj_assoc]
  refine sepExists_l fun cap' => sepExists_l fun bufPtr' =>
    pure_l fun ⟨_, _, hc63', _, _⟩ => ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 dst dqHalf (BitVec.ofNat 64 cap') ∗ ptsToU64 dst dqHalf (BitVec.ofNat 64 cap)) ∗
      (ptsToU64 (dst + 8#64) dqHalf bufPtr' ∗ ptsToU64 (dst + 8#64) dqHalf bufPtr) ∗ _) ?_
  refine Entails.trans (sepConj_mono (ptsToU64_rejoin_half dst _ _)
    (sepConj_mono (ptsToU64_rejoin_half (dst + 8#64) _ _) Entails.rfl)) ?_
  refine pure_l fun hCapBv => ?_
  have hCapEq : cap' = cap := by
    have h := congrArg BitVec.toNat hCapBv
    simp only [BitVec.toNat_ofNat] at h
    omega
  rcases hCapEq.symm with rfl
  refine Entails.trans (by sep_perm :
    _ ⊢ (⌜bufPtr' = bufPtr⌝ ∗ ptsToU64 (dst + 8#64) .full bufPtr) ∗ _) ?_
  refine pure_l fun hPtrEq => ?_
  rcases hPtrEq.symm with rfl
  have hhi' : (ptsToU64 (dst + 16#64) dqHalf (BitVec.ofNat 64 name.length) ∗
      ptsToU8 (dst + 24#64) dqHalf dev ∗ ptsTo (dst + 25#64) dqHalf pad7') ⊢
      ptsTo (dst + 16#64) dqHalf (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7') := by
    unfold ptsToU64 ptsToU8
    rw [ptsTo_append (by simp [leBytes64, hpad7']), ptsTo_append (by simp [leBytes64])]
    have h16 : (leBytes64 (BitVec.ofNat 64 name.length)).length = 8 := by simp [leBytes64]
    simp only [List.length_append, h16, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]
    sep_perm
  have hLen16 : (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7').length =
      (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7).length := by
    simp [leBytes64, hpad7, hpad7']
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (dst + 16#64) dqHalf (BitVec.ofNat 64 name.length) ∗
        ptsToU8 (dst + 24#64) dqHalf dev ∗ ptsTo (dst + 25#64) dqHalf pad7') ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hhi') ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsTo (dst + 16#64) dqHalf (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7') ∗
        ptsTo (dst + 16#64) dqHalf (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7)) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (ptsTo_rejoin_half (dst + 16#64) _ _ hLen16)) ?_
  refine pure_l fun _ => ?_
  have hRaw :
      ((if cap = 0 then emp else ptsTo bufPtr dqHalf name ∗ (if dqHalf = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 name.length) (cap - name.length) ∗ block bufPtr cap
          else emp)) ∗
        (if cap = 0 then emp else ptsTo bufPtr dqHalf name) ∗
        VecU8Tail block cap bufPtr .full name) ⊢ |==> RawHeapBuf block cap bufPtr := by
    by_cases h0 : cap = 0
    · subst h0
      have hNil : name = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hNil
      simp only [↓reduceIte, AtomSep.emp_sepConj]
      have hPts : emp ⊢ ptsTo bufPtr .full ([] : List (BitVec 8)) := by
        rw [AtomSep.ptsTo_nil]; exact Entails.rfl
      refine Entails.trans (Entails.of_eq (AtomSep.emp_sepConj _).symm) ?_
      exact Entails.trans (sepConj_mono_left _ hPts) (bupd_vecTail_to_raw block 0 bufPtr [] (by omega) hne)
    · simp only [h0, dqHalf_ne_full, ↓reduceIte, AtomSep.sepConj_emp]
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsTo bufPtr dqHalf name ∗ ptsTo bufPtr dqHalf name) ∗ VecU8Tail block cap bufPtr .full name) ?_
      rw [← ptsTo_halve_full]
      exact bupd_vecTail_to_raw block cap bufPtr name hle hne
  have hTailLen16 : (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7).length = 16 := by
    simp [leBytes64, hpad7]
  have hUninit32 :
      (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (dst + 8#64) .full bufPtr ∗
        ptsTo (dst + 16#64) .full (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7)) ⊢
      |==> ptsToUninit dst 32 := by
    refine Entails.trans (sepConj_mono (bupd_forget_u64 _ _)
      (sepConj_mono (bupd_forget_u64 _ _) (bupd_forget_bytes _ _ hTailLen16))) ?_
    refine Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
    have h16 := ptsToUninit_add (addr := dst) (m := 8) (n := 8) (by decide)
    have h32 := ptsToUninit_add (addr := dst) (m := 16) (n := 16) (by decide)
    rw [h32, h16]; sep_perm
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (dst + 8#64) .full bufPtr ∗
          ptsTo (dst + 16#64) .full (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7)) ∗
        ((if cap = 0 then emp else ptsTo bufPtr dqHalf name ∗ (if dqHalf = .full then
            ptsToUninit (bufPtr + BitVec.ofNat 64 name.length) (cap - name.length) ∗ block bufPtr cap
            else emp)) ∗
          (if cap = 0 then emp else ptsTo bufPtr dqHalf name) ∗
          VecU8Tail block cap bufPtr .full name)) ?_
  exact Entails.trans (sepConj_mono hUninit32 hRaw) (bupd_merge _ _)

end

end LibsignalBinary.Proofs.Cli.MainRun1b
