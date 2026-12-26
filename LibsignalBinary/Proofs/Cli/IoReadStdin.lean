/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.IoReadHelpers
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5IoReadStdinDecomp

/-! # `libsignal_cli_io::read_stdin` Proofs (`LibsignalBinary.Proofs.Cli.IoReadStdin`) — [LibsignalBinary](../../../README.md) -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.IoReadStdin

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Entails AbiSpec AbiCallOk CodeAtomLoaded MachineRegs
  ptsTo ptsToU64 ptsToUninit stdinStream emp
  pure_sepConj_elim_left pure_sepConj_intro_left sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_elim sepExists_intro)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (readAtom syscall_cpAtom syscall_cp_cAtom syscall_retAtom
  muslStdinReadSpec read_sym_ok syscallErrThreshold)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.RustStd (rustDeallocSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Cli.IoBase (ioReadStdinAtom ioFinishGrowAtom readStdinSym
  IoPlacement IoLoadedCtx)
open LibsignalBinary.Proofs.Cli.IoDefs (STDIN_CAP FILE_CAP IO_CALL_PHYS IO_CALL_SLOTS
  IO_STEP_SLOTS remGrowPhys remGrowSteps remGrowPhys_init remGrowSteps_init_slots
  RustVecU8Buf readStdinSpec rustVecU8Buf_zero_prepend chunk_read_to_uninit4096
  out24_to_uninit bv_sub_of_le64 bv_add_nat64 bv_shl1_nat64)
open LibsignalBinary.Proofs.Cli.IoReadHelpers (finishGrowVecSpec io_finish_grow_vec_atom_ok
  memcpyAppendVecSpec memcpy_append_vec_sym_ok deallocVecBufSpec io_dealloc_vec_buf_ok
  ptsToUninit_4096_split cap_eq_zero_of_bv bv_init_cur bv_min_cap bv_min_next
  rem_nil_of_chunk_zero newCap_dbl_or_max)
open ProofLib.V4 (SymId CallConvId Val V4CallSpec V4Fn wpOps wpTerm wpBlockTerm)
open ProofLib.Arm64.V4 (Arm64Loc Arm64EnvCtx Arm64AtomHints FrameChunksAbLayout
  arm64V4Arch aapcs64CallConv checkArm64Atom fnUsesTlsBase isLiveAtomOffset allocaRes
  AtomLiveVeneersLoaded atomLiveVeneersLoaded_of_relocs
  Arm64AbiLowerSoundTermNoTpidrWithTailAlloca
  arm64AtomBridge_abiLowerSoundTermNoTpidrWith_tailAlloc_liveVeneers
  abiCallOk_of_abiLowerSoundTermNoTpidrWithTailAlloca)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec matchGprList)
open ProofLib.Core.V5 (MidProg CallHandler midArch wpProgCall wpProgCall_ext
  wpOps_midCall wpTerm_midTailCall wpFnTerm_of_call_imp wpFnTerm_midArch_to_env)
open ProofLib.Arm64.V5 (Arm64ExtSound arm64ProgLinked_empty prog_link_sound
  machCallWp machEnvCtx_fnSpecAt fnSpecAt_of_abiCallOk_gpr midAllocaRes_arm64_eq)
open GeneratedLean.VDec.CliV5IoReadStdinDecomp (cliIoReadStdin_cc cliIoReadStdin_ccTable
  cliIoReadStdin_hints cliIoReadStdin_l1)

/-! ## 1. Dead-Error-Block & Tail-Alloca Certificate for `read_stdin` -/

private def rsKillHints (h : Arm64AtomHints) (deadIds : List Nat) : Arm64AtomHints :=
  { h with
    callees := h.callees.filter fun c => c.sym != 4 && c.sym != 5
    tailAllocCallees := h.callees.filter fun c => c.sym == 4
    blocks := h.blocks.mapIdx fun i b =>
      if i ∈ deadIds then { b with insnsLen := 0, dead := true } else b }

private def rsKillFn (fn : V4Fn) (deadIds : List Nat) : V4Fn :=
  { fn with blocks := fn.blocks.mapIdx fun i b =>
      if i ∈ deadIds then { b with ops := [], term := .unreachable } else b }

private def readStdinHints : Arm64AtomHints := rsKillHints cliIoReadStdin_hints [23, 24]
private def readStdinL1 : V4Fn := rsKillFn cliIoReadStdin_l1 [23, 24]
private def readStdinL2 : V4Fn :=
  ProofLib.V4.L2.raiseFn .erased readStdinL1 ProofLib.V4.L2.L2Hints.default

private theorem readStdin_atom_ok :
    checkArm64Atom ioReadStdinAtom cliIoReadStdin_ccTable readStdinHints readStdinL1 = true := by
  decide +kernel

private theorem readStdin_noTls : fnUsesTlsBase readStdinL1 = false := by
  decide +kernel

private theorem readStdin_veneers_loaded {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : IoPlacement pl) :
    ctx ⊢ AtomLiveVeneersLoaded ioReadStdinAtom readStdinHints pl := by
  refine Entails.trans (AtomSep.affine_elim _) (atomLiveVeneersLoaded_of_relocs fun r hr _ hLive => ?_)
  have hrel : r.offset = 84 ∨ r.offset = 96 ∨ r.offset = 216 ∨ r.offset = 280 ∨
      r.offset = 416 ∨ r.offset = 424 ∨ r.offset = 432 :=
    (by decide : ∀ r ∈ ioReadStdinAtom.relocs,
      r.offset = 84 ∨ r.offset = 96 ∨ r.offset = 216 ∨ r.offset = 280 ∨
      r.offset = 416 ∨ r.offset = 424 ∨ r.offset = 432) r hr
  rcases hrel with h | h | h | h | h | h | h
  · rw [h]; exact hpl.ven_read_stdin_read
  · rw [h]; exact hpl.ven_read_stdin_errno
  · rw [h]; exact hpl.ven_read_stdin_memcpy
  · rw [h]; exact hpl.ven_read_stdin_fg
  · rw [h]; exact hpl.ven_read_stdin_dealloc
  · rw [h] at hLive; simp [isLiveAtomOffset, readStdinHints, rsKillHints, cliIoReadStdin_hints] at hLive
  · rw [h] at hLive; simp [isLiveAtomOffset, readStdinHints, rsKillHints, cliIoReadStdin_hints] at hLive

/-! ## 2. Local V5 MidArch & Layout Helpers -/

private abbrev regsOfGpr : List (BitVec 64) → MachineRegs
  | [] => default
  | [x0] => { (default : MachineRegs) with x0 }
  | [x0, x1] => { (default : MachineRegs) with x0, x1 }
  | [x0, x1, x2] => { (default : MachineRegs) with x0, x1, x2 }
  | [x0, x1, x2, x3] => { (default : MachineRegs) with x0, x1, x2, x3 }
  | _ => default

private abbrev gprPre (spec : AbiSpec) (xs : List (BitVec 64)) : SepProp :=
  spec.pre (regsOfGpr xs)

private abbrev gprPost (spec : AbiSpec) (xs rs : List (BitVec 64)) : SepProp :=
  spec.post (regsOfGpr xs) (regsOfGpr rs)

private def rsSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr "read"
  | 1 => pl.symAddr "__errno_location"
  | 2 => pl.symAddr "memcpy"
  | 3 => pl.atomAddr ioFinishGrowAtom.id
  | 4 => pl.symAddr rustDeallocSym
  | _ => pl.atomAddr ioReadStdinAtom.id

private def rsStackOf (allocSN reallocSN freeSN : Nat) : SymId → Nat
  | 0 => 32
  | 1 => 0
  | 2 => 0
  | 3 => 32 + max allocSN (max 64 reallocSN)
  | 4 => freeSN
  | _ => 4320 + max allocSN (max reallocSN freeSN)

private theorem rs_resolveTarget_sym_zero (pl : LinkPlacement) (name : String) :
    pl.resolveTarget (.sym name false) 0 = pl.symAddr name := by
  simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
    AtomSep.ObjLink.LinkPlacement.targetBase]
  exact BitVec.add_zero _

private theorem rs_resolveTarget_atom_zero (pl : LinkPlacement) (id : AtomSep.ObjLink.AtomId) :
    pl.resolveTarget (.atom id 0) 0 = pl.atomAddr id := by
  simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
    AtomSep.ObjLink.LinkPlacement.targetBase]
  bv_omega

private theorem local_matchGprList_map (xs : List (BitVec 64)) (f : List (BitVec 64) → SepProp) :
    matchGprList xs.length (xs.map (Val.int .w64)) f = f xs := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (fun ys => f (x :: ys))

private theorem local_false_elim {Q : SepProp} : (⌜False⌝ : SepProp) ⊢ Q :=
  Entails.trans (by sep_cancel : (⌜False⌝ : SepProp) ⊢ ⌜False⌝ ∗ emp)
    (pure_sepConj_elim_left False.elim)

private theorem local_matchGprList_0 {vs : List Val} {f : List (BitVec 64) → SepProp} :
    matchGprList 0 vs f ⊢ ⌜vs = []⌝ ∗ f [] := by
  cases vs with
  | nil => exact pure_sepConj_intro_left rfl Entails.rfl
  | cons _ _ => exact local_false_elim

private theorem local_matchGprList_1 {vs : List Val} {f : List (BitVec 64) → SepProp} :
    matchGprList 1 vs f ⊢ ∃ₛ r0 : BitVec 64, ⌜vs = [.int .w64 r0]⌝ ∗ f [r0] := by
  cases vs with
  | nil => exact local_false_elim
  | cons v rest =>
    cases v with
    | int w x =>
      cases w with
      | w64 =>
        cases rest with
        | nil =>
          dsimp only [matchGprList]
          exact Entails.trans (pure_sepConj_intro_left rfl Entails.rfl)
            (sepExists_intro (fun r0 => ⌜[Val.int .w64 x] = [Val.int .w64 r0]⌝ ∗ f [r0]) x)
        | cons _ _ => exact local_false_elim
      | _ => exact local_false_elim
    | _ => exact local_false_elim

private theorem wpMidOps_call_ext_gpr1_bupd {onExit : ProcessOutcome → Prop}
    {ch : CallHandler SepProp} {ext : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {ab : ProofLib.V4.AllocaId → BitVec 64} {sym : SymId} {cc : CallConvId}
    {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp} {Pre F : SepProp}
    {nArgs : Nat} {preFn : List (BitVec 64) → SepProp}
    {postFn : List (BitVec 64) → List (BitVec 64) → SepProp} {xs : List (BitVec 64)}
    (hCh : ∀ args cont, ch sym cc args cont =
      wpProgCall arm64V4Arch .erased MidProg.empty ext cfg (fun o _ => onExit o) sym cc args cont)
    (hExt : ext.calls sym cc (mkV4GprSpec cc nArgs 1 preFn postFn))
    (hArgs : ProofLib.V4.envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nArgs)
    (hPre : Pre ⊢ |==> (preFn xs ∗ F))
    (hCont : ∀ r0 : BitVec 64, (postFn xs [r0] ∗ F) ⊢
      wpOps (midArch arm64V4Arch ch) .erased ext cfg ab (fun o _ => onExit o) rest (.int .w64 r0 :: env) k) :
    Pre ⊢ wpOps (midArch arm64V4Arch ch) .erased ext cfg ab (fun o _ => onExit o)
      (.call sym cc argVars :: rest) env k := by
  refine wpOps_midCall (A := arm64V4Arch) (lm := .erased) ?_
  rw [hCh]
  refine ProofLib.Core.V5.wpProgCall_bupd hPre ?_
  refine wpProgCall_ext (A := arm64V4Arch) (lm := .erased) (P := MidProg.empty)
    (F := F) (spec := mkV4GprSpec cc nArgs 1 preFn postFn) rfl hExt ?_ ?_
  · dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, local_matchGprList_map]; exact Entails.rfl
  · intro rets; dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, local_matchGprList_map]
    refine Entails.trans (sepConj_mono_left F local_matchGprList_1) ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun r0 => ?_
    rw [AtomSep.sepConj_assoc]; exact pure_sepConj_elim_left fun hEq => by subst hEq; exact hCont r0

private theorem wpMidTerm_tailCall_alloc_ext_gpr0_bupd {onExit : ProcessOutcome → Prop}
    {ch : CallHandler SepProp} {ext : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {allocas : List ProofLib.V4.AllocaSlot} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {blkId : ProofLib.V4.BlockId} {jump : ProofLib.V4.BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {sym : SymId} {cc : CallConvId}
    {argVars : List ProofLib.V4.VarId} {env : List Val} {Pre F : SepProp}
    {nArgs : Nat} {preFn : List (BitVec 64) → SepProp}
    {postFn : List (BitVec 64) → List (BitVec 64) → SepProp} {xs : List (BitVec 64)}
    (hCh : ∀ args cont, ch sym cc args cont =
      |==> (allocaRes allocas ab ∗
        wpProgCall arm64V4Arch .erased MidProg.empty ext cfg (fun o _ => onExit o) sym cc args cont))
    (hExt : ext.calls sym cc (mkV4GprSpec cc nArgs 0 preFn postFn))
    (hArgs : ProofLib.V4.envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nArgs)
    (hPre : Pre ⊢ |==> (allocaRes allocas ab ∗ (preFn xs ∗ F)))
    (hCont : (postFn xs [] ∗ F) ⊢ tailPost []) :
    Pre ⊢ wpTerm (midArch arm64V4Arch ch) .erased ext blkId jump post tailPost
      (.tailCall sym cc argVars) env := by
  refine wpTerm_midTailCall (A := arm64V4Arch) (lm := .erased) ?_
  rw [hCh]
  refine Entails.trans hPre (AtomSep.bupd_mono (sepConj_mono_right _ ?_))
  refine wpProgCall_ext (A := arm64V4Arch) (lm := .erased) (P := MidProg.empty)
    (F := F) (spec := mkV4GprSpec cc nArgs 0 preFn postFn) rfl hExt ?_ ?_
  · dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, local_matchGprList_map]; exact Entails.rfl
  · intro rets; dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, local_matchGprList_map]
    refine Entails.trans (sepConj_mono_left F local_matchGprList_0) ?_
    rw [AtomSep.sepConj_assoc]; exact pure_sepConj_elim_left fun hEq => by subst hEq; exact hCont

private theorem rs_ab0_props {ab : ProofLib.V4.AllocaId → BitVec 64}
    (hLay : FrameChunksAbLayout readStdinHints.frameSize readStdinHints.chunks ab)
    (hBnd : (ab 0).toNat + 4128 ≤ 2 ^ 64) :
    (ab 0).toNat % 16 = 0 ∧
    (ab 0 + 4096#64) ≠ 0#64 ∧
    (ab 0 + 4096#64).toNat % 8 = 0 ∧
    (ab 0 + 4096#64).toNat + 24 ≤ 2 ^ 64 ∧
    (ab 0).toNat + 4096 ≤ 2 ^ 64 := by
  rcases hLay with ⟨sp0, hsp16, rfl⟩
  have hab0 : ProofLib.Arm64.V4.frameChunksAb sp0 readStdinHints.frameSize readStdinHints.chunks 0 =
      sp0 - 4224#64 := by
    have h1 : ProofLib.Arm64.V4.frameChunksAb sp0 readStdinHints.frameSize readStdinHints.chunks 0 =
        sp0 + BitVec.ofInt 64 (-4224) := rfl
    rw [h1]; bv_omega
  rw [hab0] at hBnd ⊢
  have hmod16 : (sp0 - 4224#64).toNat % 16 = 0 := by bv_omega
  have hadd4096 : (sp0 - 4224#64 + 4096#64).toNat = (sp0 - 4224#64).toNat + 4096 := by
    rw [BitVec.toNat_add, show (4096#64 : BitVec 64).toNat = 4096 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨hmod16, ?_, by omega, by omega, by omega⟩
  intro hz
  have : (sp0 - 4224#64 + 4096#64).toNat = 0 := by rw [hz]; rfl
  omega

private theorem rs_alloca_split (a : BitVec 64) :
    ptsToUninit a 4128 =
      (ptsToUninit a 4096 ∗ ptsToUninit (a + 4096#64) 24 ∗ ptsToUninit (a + 4120#64) 8) := by
  have h1 : ptsToUninit a 4128 = (ptsToUninit a 4096 ∗ ptsToUninit (a + 4096#64) 32) := by
    conv => lhs; rw [show (4128 : Nat) = 4096 + 32 from rfl]
    exact AtomSep.ptsToUninit_add (by decide)
  have h2 : ptsToUninit (a + 4096#64) 32 =
      (ptsToUninit (a + 4096#64) 24 ∗ ptsToUninit (a + 4120#64) 8) := by
    conv => lhs; rw [show (32 : Nat) = 24 + 8 from rfl]
    have ha : (a + 4096#64) + BitVec.ofNat 64 24 = a + 4120#64 := by bv_omega
    simpa [ha] using AtomSep.ptsToUninit_add (addr := a + 4096#64) (m := 24) (n := 8) (by decide)
  rw [h1, h2]

private theorem rs_buf4096_split32 (a : BitVec 64) :
    ptsToUninit a 4096 =
      (ptsToUninit a 32 ∗ ptsToUninit (a + 32#64) 8 ∗ ptsToUninit (a + 40#64) 4056) := by
  have h1 : ptsToUninit a 4096 = (ptsToUninit a 32 ∗ ptsToUninit (a + 32#64) 4064) := by
    conv => lhs; rw [show (4096 : Nat) = 32 + 4064 from rfl]
    exact AtomSep.ptsToUninit_add (by decide)
  have h2 : ptsToUninit (a + 32#64) 4064 =
      (ptsToUninit (a + 32#64) 8 ∗ ptsToUninit (a + 40#64) 4056) := by
    conv => lhs; rw [show (4064 : Nat) = 8 + 4056 from rfl]
    have ha : (a + 32#64) + BitVec.ofNat 64 8 = a + 40#64 := by bv_omega
    simpa [ha] using AtomSep.ptsToUninit_add (addr := a + 32#64) (m := 8) (n := 4056) (by decide)
  rw [h1, h2]

private theorem rs_bit63_zero_of_lt {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    x &&& 9223372036854775808#64 = 0#64 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_and, BitVec.getElem_zero]
  by_cases hi63 : i = 63
  · subst hi63
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_lt_two_pow hx, Bool.false_and]
  · have hm : (9223372036854775808#64 : BitVec 64)[i] = false := by
      rw [BitVec.getElem_eq_testBit_toNat]
      change Nat.testBit (2 ^ 63) i = false
      rw [Nat.testBit_two_pow]; simp [Ne.symm hi63]
    rw [hm, Bool.and_false]

/-! ## 3. Geometric Capacity-Doubling Loop (`B9`) -/

private theorem rs_dbl_loop {onExit : ProcessOutcome → Prop}
    {ch : CallHandler SepProp} {ext : Arm64EnvCtx} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp} {P : SepProp}
    {sretPtr ptr x29 : BitVec 64} {cap accLen chunkLen needed : Nat}
    (hcap_lt : cap < needed) (hneed_le : needed ≤ STDIN_CAP)
    (hcont : ∀ finalCur : Nat,
      needed ≤ finalCur → 4096 ≤ finalCur → finalCur < 2 * STDIN_CAP → 2 * cap ≤ finalCur →
      P ⊢ wpBlockTerm (midArch arm64V4Arch ch) .erased ext { tlsBase := 0#64 }
        readStdinL2 ab post tailPost (fun o _ => onExit o) 10
        ([sretPtr, ptr, BitVec.ofNat 64 cap, 4096#64, BitVec.ofNat 64 accLen,
          BitVec.ofNat 64 STDIN_CAP, BitVec.ofNat 64 (STDIN_CAP + 1), x29,
          BitVec.ofNat 64 chunkLen, BitVec.ofNat 64 needed,
          BitVec.ofNat 64 finalCur].map (Val.int .w64))) :
    ∀ cur : Nat, 4096 ≤ cur → cur < 2 * STDIN_CAP → (cap = 0 ∨ cur = cap ∨ 2 * cap ≤ cur) →
      P ⊢ wpBlockTerm (midArch arm64V4Arch ch) .erased ext { tlsBase := 0#64 }
        readStdinL2 ab post tailPost (fun o _ => onExit o) 9
        ([BitVec.ofNat 64 cur, sretPtr, ptr, BitVec.ofNat 64 cap, 4096#64,
          BitVec.ofNat 64 accLen, BitVec.ofNat 64 STDIN_CAP, BitVec.ofNat 64 (STDIN_CAP + 1),
          x29, BitVec.ofNat 64 chunkLen, BitVec.ofNat 64 needed].map (Val.int .w64)) := by
  have hsc : STDIN_CAP = 1048576 := rfl
  intro cur0 h4096 hhi hge
  refine (Nat.strongRecOn (motive := fun fuel =>
    ∀ cur, needed - cur = fuel → 4096 ≤ cur → cur < 2 * STDIN_CAP → (cap = 0 ∨ cur = cap ∨ 2 * cap ≤ cur) →
      P ⊢ wpBlockTerm (midArch arm64V4Arch ch) .erased ext { tlsBase := 0#64 }
        readStdinL2 ab post tailPost (fun o _ => onExit o) 9
        ([BitVec.ofNat 64 cur, sretPtr, ptr, BitVec.ofNat 64 cap, 4096#64,
          BitVec.ofNat 64 accLen, BitVec.ofNat 64 STDIN_CAP, BitVec.ofNat 64 (STDIN_CAP + 1),
          x29, BitVec.ofNat 64 chunkLen, BitVec.ofNat 64 needed].map (Val.int .w64)))
    (needed - cur0) ?_) cur0 rfl h4096 hhi hge
  intro fuel ih cur hfuel hcur4096 hcur_hi hcur_ge
  have hcur64 : cur < 2 ^ 64 := by omega
  have hneed64 : needed < 2 ^ 64 := by omega
  have hcur2_64 : 2 * cur < 2 ^ 64 := by omega
  prog_enter; prog_steps_block
  by_cases hlt : cur < needed
  · have hlt_bv : (BitVec.ofNat 64 cur).ult (BitVec.ofNat 64 needed) = true := by
      rw [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hcur64, Nat.mod_eq_of_lt hneed64]; exact hlt
    prog_branch_true by simp [hlt_bv]
    rw [bv_shl1_nat64 hcur2_64]
    exact ih (needed - 2 * cur) (by omega) (2 * cur) rfl (by omega) (by omega)
      (by rcases hcur_ge with rfl | rfl | h <;> first | exact .inl rfl | exact .inr (.inr (by omega)))
  · have hge_bv : (BitVec.ofNat 64 cur).ult (BitVec.ofNat 64 needed) = false := by
      rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hcur64, Nat.mod_eq_of_lt hneed64]; omega
    prog_branch_false by simp [hge_bv]
    have h2cap : 2 * cap ≤ cur := by rcases hcur_ge with rfl | rfl | h <;> omega
    exact hcont cur (by omega) hcur4096 hcur_hi h2cap

/-! ## 4. Main `read_stdin` Theorems -/

theorem read_stdin_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [hPers : SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr : BitVec 64)
    (origStdin : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr ioReadStdinAtom.id) ctx
      (readStdinSpec m sretPtr origStdin physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded ioReadStdinAtom pl :=
    Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel)
  have hread_ctx : ctx ⊢ (CodeAtomLoaded readAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
      CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) :=
    Entails.trans hctx (by unfold IoLoadedCtx RuntimeLoadedCtx; sep_cancel)
  have hVen : ctx ⊢ AtomLiveVeneersLoaded ioReadStdinAtom readStdinHints pl :=
    readStdin_veneers_loaded hpl
  let maxCallee : Nat := 96 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)
  let stackOf : SymId → Nat := rsStackOf m.mallocStackNeed m.reallocStackNeed m.freeStackNeed
  let ext : Arm64EnvCtx :=
    { symAddr := rsSymAddr pl
      callConvs := cliIoReadStdin_ccTable
      calls := fun sym cc spec =>
        (sym = 0 ∧ cc = 1 ∧ ∃ rem : List (BitVec 8),
          spec = mkV4GprSpec 1 3 1 (gprPre (muslStdinReadSpec rem))
            (gprPost (muslStdinReadSpec rem))) ∨
        (sym = 2 ∧ cc = 1 ∧ ∃ (newCap : Nat) (newPtr chunkPtr : BitVec 64)
            (acc chunk : List (BitVec 8)),
          spec = mkV4GprSpec 1 3 1
            (gprPre (memcpyAppendVecSpec m.Block newCap newPtr chunkPtr acc chunk))
            (gprPost (memcpyAppendVecSpec m.Block newCap newPtr chunkPtr acc chunk))) ∨
        (sym = 3 ∧ cc = 3 ∧ ∃ (outPtr oldPtr : BitVec 64) (acc : List (BitVec 8))
            (cap newCap physCur slotsCur : Nat),
          spec = mkV4GprSpec 3 4 1
            (gprPre (finishGrowVecSpec m outPtr oldPtr acc STDIN_CAP cap newCap
              physAvail slotsAvail physCur slotsCur))
            (gprPost (finishGrowVecSpec m outPtr oldPtr acc STDIN_CAP cap newCap
              physAvail slotsAvail physCur slotsCur))) ∨
        (sym = 4 ∧ cc = 4 ∧ ∃ (ptr : BitVec 64) (acc : List (BitVec 8))
            (cap physCur slotsCur : Nat),
          spec = mkV4GprSpec 4 3 0
            (gprPre (deallocVecBufSpec m ptr acc cap physCur slotsCur))
            (gprPost (deallocVecBufSpec m ptr acc cap physCur slotsCur)))
      callsInd := fun _ _ _ => False }
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    intro sym ccId cc sig spec hCall hLook hSig
    rcases hCall with ⟨rfl, rfl, rem, rfl⟩ |
      ⟨rfl, rfl, newCap, newPtr, chunkPtr, acc, chunk, rfl⟩ |
      ⟨rfl, rfl, outPtr, oldPtr, acc, cap, newCap, physCur, slotsCur, rfl⟩ |
      ⟨rfl, rfl, ptr, acc, cap, physCur, slotsCur, rfl⟩
    · have hlu : cliIoReadStdin_ccTable.lookup 1 = some (aapcs64CallConv 3 1 0 0 false) := by decide
      change cliIoReadStdin_ccTable.lookup 1 = some cc at hLook; rw [hlu] at hLook
      injection hLook with hcc; subst hcc
      have hsig : sig = AtomSep.ABI.V2.CallSig.c 3 1 32 .sysv := (Option.some.inj (by rw [← hSig]; rfl)).symm
      subst hsig
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (AbiCallOk.mono_ctx hread_ctx
          (read_sym_ok rem hpl.sym_read hpl.runtime.sym_syscall_cp hpl.runtime.sym_syscall_cp_c
            hpl.runtime.ndef_syscall_cp_c hpl.runtime.sym_syscall_ret
            hpl.runtime.ven_syscall_cp hpl.ven_read_cp hpl.ven_read_ret))
    · have hlu : cliIoReadStdin_ccTable.lookup 1 = some (aapcs64CallConv 3 1 0 0 false) := by decide
      change cliIoReadStdin_ccTable.lookup 1 = some cc at hLook; rw [hlu] at hLook
      injection hLook with hcc; subst hcc
      have hsig : sig = AtomSep.ABI.V2.CallSig.c 3 1 0 .sysv := (Option.some.inj (by rw [← hSig]; rfl)).symm
      subst hsig
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (memcpy_append_vec_sym_ok m.Block newCap newPtr chunkPtr acc chunk hpl hctx)
    · have hlu : cliIoReadStdin_ccTable.lookup 3 = some (aapcs64CallConv 4 1 0 0 false) := by decide
      change cliIoReadStdin_ccTable.lookup 3 = some cc at hLook; rw [hlu] at hLook
      injection hLook with hcc; subst hcc
      have hsig : sig = AtomSep.ABI.V2.CallSig.c 4 1 (32 + max m.mallocStackNeed (max 64 m.reallocStackNeed)) .sysv :=
        (Option.some.inj (by rw [← hSig]; rfl)).symm
      subst hsig
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (io_finish_grow_vec_atom_ok m outPtr oldPtr acc STDIN_CAP cap newCap
          physAvail slotsAvail physCur slotsCur hpl hctx hm)
    · have hlu : cliIoReadStdin_ccTable.lookup 4 = some (aapcs64CallConv 3 0 0 0 false) := by decide
      change cliIoReadStdin_ccTable.lookup 4 = some cc at hLook; rw [hlu] at hLook
      injection hLook with hcc; subst hcc
      have hsig : sig = AtomSep.ABI.V2.CallSig.c 3 0 m.freeStackNeed .sysv :=
        (Option.some.inj (by rw [← hSig]; rfl)).symm
      subst hsig
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (io_dealloc_vec_buf_ok m ptr acc cap physCur slotsCur hpl hctx hm)
  have hEmptySound := prog_link_sound (tp := 0#64) (arm64ProgLinked_empty hExtSound)
  let ch (ab : ProofLib.V4.AllocaId → BitVec 64) : CallHandler SepProp :=
    fun sym ccId args k =>
      if sym = 4 then
        |==> (allocaRes readStdinL2.allocas ab ∗
          machCallWp onExit ctx ext stackOf .sysv sym ccId args k)
      else
        machCallWp onExit ctx ext stackOf .sysv sym ccId args k
  let chProg (ab : ProofLib.V4.AllocaId → BitVec 64) : CallHandler SepProp :=
    fun sym ccId args k =>
      if sym = 4 then
        |==> (allocaRes readStdinL2.allocas ab ∗
          wpProgCall arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o) sym ccId args k)
      else
        wpProgCall arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o) sym ccId args k
  let envCtxOf (ab : ProofLib.V4.AllocaId → BitVec 64) : Arm64EnvCtx :=
    { symAddr := rsSymAddr pl
      callConvs := cliIoReadStdin_ccTable
      calls := fun sym ccId spec => ∀ args, spec.pre args ⊢ ch ab sym ccId args (spec.post args)
      callsInd := fun _ _ _ => False }
  have hCalEq : readStdinHints.callees =
      [{ sym := 0, target := .sym "read" false, addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv },
       { sym := 1, target := .sym "__errno_location" false, addend := 0, ccId := 2, stackNeed := 0, flavor := .sysv },
       { sym := 2, target := .sym "memcpy" false, addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv },
       { sym := 3, target := .atom ioFinishGrowAtom.id 0, addend := 0, ccId := 3, stackNeed := 0, flavor := .sysv }] := rfl
  have hTailCalEq : readStdinHints.tailAllocCallees =
      [{ sym := 4, target := .sym rustDeallocSym false, addend := 0, ccId := 4, stackNeed := 0, flavor := .sysv }] := rfl
  have hLowerL1 :=
    arm64AtomBridge_abiLowerSoundTermNoTpidrWith_tailAlloc_liveVeneers
      onExit ioReadStdinAtom pl ctx cliIoReadStdin_ccTable cliIoReadStdin_cc
      readStdinHints readStdinL1 envCtxOf maxCallee
      (calleeStack := fun d => stackOf d.sym) (tailAllocStack := fun d => stackOf d.sym)
      (hcc := by decide) (hPres := fun _ h => h) (hNoTls := readStdin_noTls)
      (hCode := hcode) (hVen := hVen) (hChk := readStdin_atom_ok)
      (hStackLe := by
        intro d hd
        rw [hCalEq] at hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl <;>
          (simp only [stackOf, rsStackOf, maxCallee]; omega))
      (hTailAllocStackLe := by
        intro d hd
        rw [hTailCalEq] at hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl
        simp only [stackOf, rsStackOf, maxCallee, readStdinHints, rsKillHints, cliIoReadStdin_hints]
        omega)
      (hCalls := by
        intro ab desc calleeCc sig spec _ hmem hLook hSig hCall
        rw [hCalEq] at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl <;>
          (dsimp only [envCtxOf, ch] at hLook hSig hCall ⊢
           first | rw [rs_resolveTarget_sym_zero] | rw [rs_resolveTarget_atom_zero]
           exact ⟨rfl, machEnvCtx_fnSpecAt hLook hSig (fun args => by
             have := hCall args; rwa [ite_eq_right (by decide)] at this)⟩))
      (hTailAllocCalls := by
        intro ab desc calleeCc sig spec _ hmem hLook hSig hCall
        rw [hTailCalEq] at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl
        dsimp only [envCtxOf, ch] at hLook hSig hCall ⊢
        have hCall' : ∀ args, spec.pre args ⊢ |==> (allocaRes readStdinL1.allocas ab ∗
            machCallWp onExit ctx ext stackOf .sysv 4 4 args (spec.post args)) := by
          intro args; have := hCall args; rwa [ite_eq_left rfl] at this
        rw [rs_resolveTarget_sym_zero]
        exact ⟨rfl,
          { cc := 4
            pre := fun vs => machCallWp onExit ctx ext stackOf .sysv 4 4 vs (spec.post vs)
            post := spec.post },
          hCall', fun _ _ => Entails.rfl,
          machEnvCtx_fnSpecAt (onExit := onExit) (ctx := ctx) (ext := ext) (stackOf := stackOf)
            (sym := 4) (ccId := 4) hLook hSig (fun _ => Entails.rfl)⟩)
  have hLower : Arm64AbiLowerSoundTermNoTpidrWithTailAlloca onExit (pl.atomAddr ioReadStdinAtom.id)
      ctx envCtxOf cliIoReadStdin_cc (readStdinHints.frameSize + maxCallee) .sysv
      (FrameChunksAbLayout readStdinHints.frameSize readStdinHints.chunks) readStdinL2 :=
    Arm64AbiLowerSoundTermNoTpidrWithTailAlloca.of_refines (fnHi := readStdinL2) (fnLo := readStdinL1)
      (hPers := hPers) rfl (Entails.refl ctx)
      (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers readStdinL1
        ProofLib.V4.L2.L2Hints.default
        (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
        (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
      hLowerL1
  let targetSpec := readStdinSpec m sretPtr origStdin physAvail slotsAvail
  let targetPre (xs : List (BitVec 64)) : SepProp :=
    match xs with
    | [x8] => targetSpec.pre { (default : MachineRegs) with x8 }
    | _ => ⌜False⌝
  let targetPost (_ _ : List (BitVec 64)) : SepProp :=
    targetSpec.post default default
  let v4Target : V4CallSpec SepProp := mkV4GprSpec 0 1 0 targetPre targetPost
  refine AbiCallOk.conseq
    (by
      change 4224 + (96 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)) ≤
        4320 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)
      omega)
    (fun rb => by
      change targetSpec.pre rb ⊢ matchGprList 1 [Val.int .w64 rb.x8] targetPre
      dsimp only [matchGprList, targetPre, targetSpec, readStdinSpec]
      exact Entails.rfl)
    (fun rb rb' => by
      change matchGprList 1 [Val.int .w64 rb.x8] (fun xs => matchGprList 0 [] (targetPost xs)) ⊢
        targetSpec.post rb rb'
      dsimp only [matchGprList, targetPost, targetSpec, readStdinSpec]
      exact Entails.rfl)
    (abiCallOk_of_abiLowerSoundTermNoTpidrWithTailAlloca (spec := v4Target) hLower ?_)
  intro args ab hLay
  dsimp only [v4Target, mkV4GprSpec]
  have hChLe : ProofLib.Core.V5.CallHandlerLe arm64V4Arch.logic (chProg ab) (ch ab) := by
    intro sym ccId vs k
    dsimp only [chProg, ch]
    by_cases h4 : sym = 4
    · simp only [h4, ↓reduceIte]
      exact AtomSep.bupd_mono (sepConj_mono_right _ (hEmptySound 4 ccId vs k))
    · simp only [h4, ↓reduceIte]
      exact hEmptySound sym ccId vs k
  refine Entails.trans ?_
    (Entails.trans
      (wpFnTerm_of_call_imp arm64V4Arch .erased hChLe ext { tlsBase := 0#64 }
        readStdinL2 ab (fun o _ => onExit o) (fun _ => Entails.rfl) (fun _ => Entails.rfl) args)
      (wpFnTerm_midArch_to_env arm64V4Arch .erased (ch ab) ext (envCtxOf ab) { tlsBase := 0#64 }
        readStdinL2 ab _ _ (fun o _ => onExit o) rfl (fun _ _ _ h => h) (fun _ _ _ h => h.elim) args))
  rw [← midAllocaRes_arm64_eq]
  refine Entails.trans (sepConj_mono_left _ local_matchGprList_1) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun x8 => ?_
  rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun hArgsEq => ?_; subst hArgsEq
  have hAllocEq : readStdinL2.allocas = [{ size := 4128, align := 16 }] := rfl
  rw [hAllocEq]
  dsimp only [targetPre, targetPost, targetSpec, readStdinSpec,
    ProofLib.Core.V5.midAllocaRes, ProofLib.Core.V5.midAllocaResAux]
  change ((_ ∗ _) ∗ (⌜(ab 0).toNat + 4128 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 4128 ∗ emp))) ⊢ _
  rw [AtomSep.sepConj_emp]
  refine Entails.trans (by sep_perm : _ ⊢
      ⌜x8 = sretPtr ∧ sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
        IO_CALL_PHYS ≤ physAvail ∧ IO_CALL_SLOTS ≤ slotsAvail⌝ ∗
      ⌜(ab 0).toNat + 4128 ≤ 2 ^ 64⌝ ∗
      ptsToUninit sretPtr 24 ∗ stdinStream origStdin ∗ m.Heap physAvail slotsAvail ∗
      ptsToUninit (ab 0) 4128) ?_
  refine pure_sepConj_elim_left fun ⟨hx8, hsret_nz, hsret_al, hsret_bnd, hphys_init, hslots_init⟩ => ?_
  refine pure_sepConj_elim_left fun hab4128 => ?_
  subst x8
  have ⟨_, hout_nz, hout_al, hout_bnd, hbuf_bnd⟩ := rs_ab0_props hLay hab4128
  have hsc_val : STDIN_CAP = 1048576 := rfl
  have hsc_le_fc : STDIN_CAP ≤ FILE_CAP := by dsimp [STDIN_CAP, FILE_CAP]; omega
  -- Helper to fold `ptsToUninit (ab 0) 4128` back into `allocaRes readStdinL2.allocas ab`
  have halloc_pack :
      (ptsToUninit (ab 0) 4096 ∗ ptsToUninit (ab 0 + 4096#64) 24 ∗ ptsToUninit (ab 0 + 4120#64) 8) ⊢
        allocaRes readStdinL2.allocas ab := by
    rw [← midAllocaRes_arm64_eq, hAllocEq]
    dsimp only [ProofLib.Core.V5.midAllocaRes, ProofLib.Core.V5.midAllocaResAux]
    change _ ⊢ ⌜(ab 0).toNat + 4128 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 4128 ∗ emp)
    rw [AtomSep.sepConj_emp, ← rs_alloca_split (ab 0)]
    exact pure_sepConj_intro_left hab4128 Entails.rfl
  -- Block 0: split `ab 0` to execute `store .w64 (ab 0 + 32) 0`, then restore `ptsToUninit (ab 0) 4096`
  rw [rs_alloca_split (ab 0), rs_buf4096_split32 (ab 0)]
  prog_enter; prog_steps_block
  have hrestore32 :
      (ptsToUninit (ab 0) 32 ∗ ptsToU64 (ab 0 + 32#64) .full 0#64 ∗ ptsToUninit (ab 0 + 40#64) 4056) ⊢
        |==> ptsToUninit (ab 0) 4096 := by
    rw [rs_buf4096_split32 (ab 0)]
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (AtomSep.ptsTo_uninit_of_full (ab 0 + 32#64) (leBytes64 0#64)))) ?_
    refine Entails.trans (sepConj_mono_right _ (AtomSep.bupd_frame_r _ _)) ?_
    refine Entails.trans (AtomSep.bupd_frame_l _ _) (AtomSep.bupd_mono ?_)
    change _ ⊢ ptsToUninit (ab 0) 32 ∗ ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 4056
    sep_perm
  refine Entails.trans (by sep_perm : _ ⊢
      (ptsToUninit (ab 0) 32 ∗ ptsToU64 (ab 0 + 32#64) .full 0#64 ∗ ptsToUninit (ab 0 + 40#64) 4056) ∗
      (ptsToUninit (ab 0 + 4096#64) 24 ∗ ptsToUninit (ab 0 + 4120#64) 8 ∗
        ptsToUninit sretPtr 24 ∗ stdinStream origStdin ∗ m.Heap physAvail slotsAvail)) ?_
  refine Entails.trans (sepConj_mono_left _ hrestore32) ?_
  refine Entails.trans (rustVecU8Buf_zero_prepend m.Block _) ?_
  -- Main read loop on Block 1 by `Nat.strongRecOn` on `STDIN_CAP + 1 - acc.length`
  have hloop : ∀ (fuel : Nat) (acc rem : List (BitVec 8)) (cap physCur slotsCur : Nat) (ptr : BitVec 64),
      STDIN_CAP + 1 - acc.length = fuel →
      origStdin = acc ++ rem →
      acc.length ≤ cap → cap ≤ STDIN_CAP → (cap = 0 ∨ 4096 ≤ cap) →
      physAvail - IO_CALL_PHYS + remGrowPhys STDIN_CAP cap ≤ physCur →
      slotsAvail - IO_CALL_SLOTS + remGrowSteps STDIN_CAP cap * IO_STEP_SLOTS ≤ slotsCur →
      ((|==> ptsToUninit (ab 0) 4096) ∗ ptsToUninit (ab 0 + 4096#64) 24 ∗ ptsToUninit (ab 0 + 4120#64) 8 ∗
        ptsToUninit sretPtr 24 ∗ RustVecU8Buf m.Block cap ptr acc ∗
        stdinStream rem ∗ m.Heap physCur slotsCur) ⊢
        wpBlockTerm (midArch arm64V4Arch (chProg ab)) .erased ext { tlsBase := 0#64 }
          readStdinL2 ab
          (fun rets => |==> (allocaRes readStdinL2.allocas ab ∗
            matchGprList 0 rets fun _ => targetPost [sretPtr] []))
          (fun rets => |==> matchGprList 0 rets fun _ => targetPost [sretPtr] [])
          (fun o _ => onExit o) 1
          ([sretPtr, ptr, BitVec.ofNat 64 cap,
            BitVec.ofNat 64 (min (STDIN_CAP + 1 - acc.length) 4096), 4096#64,
            BitVec.ofNat 64 acc.length, BitVec.ofNat 64 STDIN_CAP,
            BitVec.ofNat 64 (STDIN_CAP + 1), ab 0 + 4128#64].map (Val.int .w64)) := by
    intro fuel0
    refine Nat.strongRecOn (motive := fun fuel =>
      ∀ (acc rem : List (BitVec 8)) (cap physCur slotsCur : Nat) (ptr : BitVec 64),
        STDIN_CAP + 1 - acc.length = fuel →
        origStdin = acc ++ rem →
        acc.length ≤ cap → cap ≤ STDIN_CAP → (cap = 0 ∨ 4096 ≤ cap) →
        physAvail - IO_CALL_PHYS + remGrowPhys STDIN_CAP cap ≤ physCur →
        slotsAvail - IO_CALL_SLOTS + remGrowSteps STDIN_CAP cap * IO_STEP_SLOTS ≤ slotsCur →
        ((|==> ptsToUninit (ab 0) 4096) ∗ ptsToUninit (ab 0 + 4096#64) 24 ∗ ptsToUninit (ab 0 + 4120#64) 8 ∗
          ptsToUninit sretPtr 24 ∗ RustVecU8Buf m.Block cap ptr acc ∗
          stdinStream rem ∗ m.Heap physCur slotsCur) ⊢
          wpBlockTerm (midArch arm64V4Arch (chProg ab)) .erased ext { tlsBase := 0#64 }
            readStdinL2 ab
            (fun rets => |==> (allocaRes readStdinL2.allocas ab ∗
              matchGprList 0 rets fun _ => targetPost [sretPtr] []))
            (fun rets => |==> matchGprList 0 rets fun _ => targetPost [sretPtr] [])
            (fun o _ => onExit o) 1
            ([sretPtr, ptr, BitVec.ofNat 64 cap,
              BitVec.ofNat 64 (min (STDIN_CAP + 1 - acc.length) 4096), 4096#64,
              BitVec.ofNat 64 acc.length, BitVec.ofNat 64 STDIN_CAP,
              BitVec.ofNat 64 (STDIN_CAP + 1), ab 0 + 4128#64].map (Val.int .w64))) fuel0 ?_
    intro fuel ih acc rem cap physCur slotsCur ptr hfuel horig hacc_cap hcap_max hcap_ge hphys hslots
    let want := min (STDIN_CAP + 1 - acc.length) 4096
    have hwant_pos : 1 ≤ want := by dsimp only [want]; omega
    have hwant_le4096 : want ≤ 4096 := Nat.min_le_right _ _
    have hwant64 : want < 2 ^ 64 := by omega
    have hwant_toNat : (BitVec.ofNat 64 want).toNat = want := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwant64]
    rw [ptsToUninit_4096_split (ab 0) hwant_le4096]
    prog_enter; prog_steps_block
    -- Call `read(0, ab 0, want)`
    refine wpMidOps_call_ext_gpr1_bupd
      (xs := [0#64, ab 0, BitVec.ofNat 64 want])
      (F := ptsToUninit (ab 0 + BitVec.ofNat 64 want) (4096 - want) ∗
        ptsToUninit (ab 0 + 4096#64) 24 ∗ ptsToUninit (ab 0 + 4120#64) 8 ∗
        ptsToUninit sretPtr 24 ∗ RustVecU8Buf m.Block cap ptr acc ∗ m.Heap physCur slotsCur)
      (fun _ _ => by dsimp only [chProg]; rw [ite_eq_right (by decide)])
      (Or.inl ⟨rfl, rfl, rem, rfl⟩) rfl rfl ?_ ?_
    · dsimp only [gprPre, muslStdinReadSpec, regsOfGpr]
      have hφ : (0#64 : BitVec 64).truncate 32 = 0#32 ∧
          BitVec.ofNat 64 want < syscallErrThreshold ∧
          (BitVec.ofNat 64 want = 0#64 → (ab 0).toNat ≤ USER_VA_LIMIT) := by
        refine ⟨rfl, ?_, fun hz => by have := cap_eq_zero_of_bv hwant64 hz; omega⟩
        rw [BitVec.lt_def, hwant_toNat]; exact Nat.lt_of_le_of_lt hwant_le4096 (by decide)
      refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
      exact Entails.trans (pure_sepConj_intro_left hφ Entails.rfl) (by sep_perm)
    · intro r0
      dsimp only [gprPost, muslStdinReadSpec, regsOfGpr]
      rw [hwant_toNat]
      simp only [show min want MAX_RW_COUNT = want from
        Nat.min_eq_left (Nat.le_trans hwant_le4096 (by decide))]
      let chunk := rem.take want
      have hchunk_le_want : chunk.length ≤ want := by
        dsimp only [chunk]; rw [List.length_take]; exact Nat.min_le_left _ _
      have hchunk64 : chunk.length < 2 ^ 64 := by omega
      have hfold_chunk := chunk_read_to_uninit4096 (ab 0) chunk hchunk_le_want hwant_le4096
      refine Entails.trans (by sep_cancel : _ ⊢
          ⌜r0 = BitVec.ofNat 64 chunk.length⌝ ∗
          (ptsTo (ab 0) .full chunk ∗
            ptsToUninit (ab 0 + BitVec.ofNat 64 chunk.length) (want - chunk.length) ∗
            ptsToUninit (ab 0 + BitVec.ofNat 64 want) (4096 - want) ∗
            ptsToUninit (ab 0 + 4096#64) 24 ∗ ptsToUninit (ab 0 + 4120#64) 8 ∗
            ptsToUninit sretPtr 24 ∗ RustVecU8Buf m.Block cap ptr acc ∗
            stdinStream (rem.drop want) ∗ m.Heap physCur slotsCur)) ?_
      refine pure_sepConj_elim_left fun hr0 => ?_; subst hr0
      prog_steps_block
      by_cases hch0 : chunk.length = 0
      · -- EOF: B18 → B19 → ret
        have hrem_nil : rem = [] := rem_nil_of_chunk_zero hwant_pos hch0
        have horig_eq : origStdin = acc := by rw [horig, hrem_nil, List.append_nil]
        have horig_le : origStdin.length ≤ STDIN_CAP := by rw [horig_eq]; omega
        prog_branch_true by simp [hch0]
        -- Split `sretPtr` into 3 × 8 bytes for B18 stores
        have hsret_sp : ptsToUninit sretPtr 24 =
            (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗
              ptsToUninit (sretPtr + 16#64) 8) := by
          have h1 : ptsToUninit sretPtr 24 = (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 16) := by
            conv => lhs; rw [show (24 : Nat) = 8 + 16 from rfl]
            exact AtomSep.ptsToUninit_add (by decide)
          have h2 : ptsToUninit (sretPtr + 8#64) 16 =
              (ptsToUninit (sretPtr + 8#64) 8 ∗ ptsToUninit (sretPtr + 16#64) 8) := by
            conv => lhs; rw [show (16 : Nat) = 8 + 8 from rfl]
            have ha : (sretPtr + 8#64) + BitVec.ofNat 64 8 = sretPtr + 16#64 := by bv_omega
            simpa [ha] using AtomSep.ptsToUninit_add (addr := sretPtr + 8#64) (m := 8) (n := 8) (by decide)
          rw [h1, h2]
        rw [hsret_sp]
        prog_enter; prog_steps_block
        prog_enter; prog_steps_block
        dsimp only [matchGprList, targetPost, targetSpec, readStdinSpec]
        simp only [horig_le, ↓reduceIte]
        refine Entails.trans (by sep_perm : _ ⊢
            (ptsTo (ab 0) .full chunk ∗
              ptsToUninit (ab 0 + BitVec.ofNat 64 chunk.length) (want - chunk.length) ∗
              ptsToUninit (ab 0 + BitVec.ofNat 64 want) (4096 - want)) ∗
            (ptsToUninit (ab 0 + 4096#64) 24 ∗ ptsToUninit (ab 0 + 4120#64) 8 ∗
              ptsToU64 sretPtr .full (BitVec.ofNat 64 cap) ∗
              ptsToU64 (sretPtr + 8#64) .full ptr ∗
              ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 acc.length) ∗
              RustVecU8Buf m.Block cap ptr acc ∗ stdinStream (rem.drop want) ∗ m.Heap physCur slotsCur)) ?_
        refine Entails.trans (sepConj_mono_left _ hfold_chunk) ?_
        refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
        rw [horig_eq, hrem_nil, List.drop_nil]
        refine Entails.trans (by sep_perm : _ ⊢
            (ptsToUninit (ab 0) 4096 ∗ ptsToUninit (ab 0 + 4096#64) 24 ∗ ptsToUninit (ab 0 + 4120#64) 8) ∗
            (ptsToU64 sretPtr .full (BitVec.ofNat 64 cap) ∗
              ptsToU64 (sretPtr + 8#64) .full ptr ∗
              ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 acc.length) ∗
              RustVecU8Buf m.Block cap ptr acc ∗ stdinStream [] ∗ m.Heap physCur slotsCur)) ?_
        refine sepConj_mono halloc_pack ?_
        refine Entails.trans ?_ (sepExists_intro _ cap)
        refine Entails.trans ?_ (sepExists_intro _ ptr)
        refine Entails.trans ?_ (sepExists_intro _ physCur)
        refine Entails.trans ?_ (sepExists_intro _ slotsCur)
        exact pure_sepConj_intro_left ⟨hcap_max, by omega, by omega⟩ (by sep_perm)
      · -- Non-EOF: B2 → B5 → B6
        have hch_pos : 1 ≤ chunk.length := Nat.pos_of_ne_zero hch0
        have hch_ne0 : (BitVec.ofNat 64 chunk.length == 0#64) = false := by
          rw [Bool.eq_false_iff]; intro hz
          exact hch0 (cap_eq_zero_of_bv hchunk64 (beq_iff_eq.mp hz))
        prog_branch_false by exact hch_ne0
        prog_enter; prog_steps_block
        have hb63 : BitVec.ofNat 64 chunk.length &&& 9223372036854775808#64 = 0#64 :=
          rs_bit63_zero_of_lt (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hchunk64]; omega)
        prog_branch_true by simp [hb63]
        prog_enter; prog_steps_block
        prog_branch_false by
          rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : min (STDIN_CAP + 1 - acc.length) 4096 < 2 ^ 64),
            Nat.mod_eq_of_lt hchunk64]
          dsimp only [want] at hchunk_le_want; omega
        prog_enter; prog_steps_block
        rw [bv_sub_of_le64 (by omega : STDIN_CAP < 2 ^ 64) (Nat.le_trans hacc_cap hcap_max)]
        by_cases hover : STDIN_CAP - acc.length < chunk.length
        · -- Overcap: B20 → B21 → (B19 ret | B22 tailCall dealloc)
          have hover_bv : (BitVec.ofNat 64 (STDIN_CAP - acc.length)).ult (BitVec.ofNat 64 chunk.length) = true := by
            rw [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : STDIN_CAP - acc.length < 2 ^ 64),
              Nat.mod_eq_of_lt hchunk64]; exact hover
          prog_branch_true by simp [hover_bv]
          have hchunk_le_rem : chunk.length ≤ rem.length := by
            dsimp only [chunk]; rw [List.length_take]; exact Nat.min_le_right _ _
          have horig_gt : ¬ (origStdin.length ≤ STDIN_CAP) := by
            rw [horig, List.length_append]; omega
          have hsret8 : ptsToUninit sretPtr 24 =
              (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 16) := by
            conv => lhs; rw [show (24 : Nat) = 8 + 16 from rfl]
            exact AtomSep.ptsToUninit_add (by decide)
          rw [hsret8]
          prog_enter; prog_steps_block
          prog_enter; prog_steps_block
          by_cases hc0 : cap = 0
          · subst hc0
            prog_branch_true by decide
            prog_enter; prog_steps_block
            dsimp only [matchGprList, targetPost, targetSpec, readStdinSpec]
            simp only [horig_gt, ↓reduceIte]
            refine Entails.trans (by sep_perm : _ ⊢
                (ptsTo (ab 0) .full chunk ∗
                  ptsToUninit (ab 0 + BitVec.ofNat 64 chunk.length) (want - chunk.length) ∗
                  ptsToUninit (ab 0 + BitVec.ofNat 64 want) (4096 - want)) ∗
                (ptsToUninit (ab 0 + 4096#64) 24 ∗ ptsToUninit (ab 0 + 4120#64) 8 ∗
                  ptsToU64 sretPtr .full 18446744073709551615#64 ∗
                  ptsToUninit (sretPtr + 8#64) 16 ∗ RustVecU8Buf m.Block 0 ptr acc ∗
                  stdinStream (rem.drop want) ∗ m.Heap physCur slotsCur)) ?_
            refine Entails.trans (sepConj_mono_left _ hfold_chunk) ?_
            refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
            refine Entails.trans (by sep_perm : _ ⊢
                (ptsToUninit (ab 0) 4096 ∗ ptsToUninit (ab 0 + 4096#64) 24 ∗ ptsToUninit (ab 0 + 4120#64) 8) ∗
                (ptsToU64 sretPtr .full (-1#64) ∗ ptsToUninit (sretPtr + 8#64) 16 ∗
                  stdinStream (rem.drop want) ∗ m.Heap physCur slotsCur ∗ RustVecU8Buf m.Block 0 ptr acc)) ?_
            refine sepConj_mono halloc_pack ?_
            refine Entails.trans ?_ (sepExists_intro _ (rem.drop want))
            refine Entails.trans ?_ (sepExists_intro _ physCur)
            refine Entails.trans ?_ (sepExists_intro _ slotsCur)
            exact pure_sepConj_intro_left ⟨by omega, by omega⟩ (by sep_cancel)
          · have hcap_ne0 : (BitVec.ofNat 64 cap == 0#64) = false := by
              rw [Bool.eq_false_iff]; intro hz
              exact hc0 (cap_eq_zero_of_bv (by omega) (beq_iff_eq.mp hz))
            prog_branch_false by exact hcap_ne0
            prog_enter; prog_steps_block
            refine wpMidTerm_tailCall_alloc_ext_gpr0_bupd
              (allocas := readStdinL2.allocas)
              (xs := [ptr, BitVec.ofNat 64 cap, 1#64])
              (F := ptsToU64 sretPtr .full (-1#64) ∗ ptsToUninit (sretPtr + 8#64) 16 ∗
                stdinStream (rem.drop want))
              (fun _ _ => by dsimp only [chProg]; rw [ite_eq_left rfl])
              (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ptr, acc, cap, physCur, slotsCur, rfl⟩)))
              rfl rfl ?_ ?_
            · dsimp only [gprPre, deallocVecBufSpec, regsOfGpr]
              refine Entails.trans (by sep_perm : _ ⊢
                  (ptsTo (ab 0) .full chunk ∗
                    ptsToUninit (ab 0 + BitVec.ofNat 64 chunk.length) (want - chunk.length) ∗
                    ptsToUninit (ab 0 + BitVec.ofNat 64 want) (4096 - want)) ∗
                  (ptsToUninit (ab 0 + 4096#64) 24 ∗ ptsToUninit (ab 0 + 4120#64) 8 ∗
                    RustVecU8Buf m.Block cap ptr acc ∗ m.Heap physCur slotsCur ∗
                    ptsToU64 sretPtr .full (-1#64) ∗ ptsToUninit (sretPtr + 8#64) 16 ∗
                    stdinStream (rem.drop want))) ?_
              refine Entails.trans (sepConj_mono_left _ hfold_chunk) ?_
              refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
              refine Entails.trans (by sep_perm : _ ⊢
                  (ptsToUninit (ab 0) 4096 ∗ ptsToUninit (ab 0 + 4096#64) 24 ∗ ptsToUninit (ab 0 + 4120#64) 8) ∗
                  (RustVecU8Buf m.Block cap ptr acc ∗ m.Heap physCur slotsCur ∗
                    ptsToU64 sretPtr .full (-1#64) ∗ ptsToUninit (sretPtr + 8#64) 16 ∗
                    stdinStream (rem.drop want))) ?_
              refine sepConj_mono halloc_pack ?_
              exact Entails.trans
                (pure_sepConj_intro_left (φ := ptr = ptr ∧ cap ≠ 0) ⟨rfl, hc0⟩ Entails.rfl) (by sep_perm)
            · dsimp only [gprPost, deallocVecBufSpec, regsOfGpr, matchGprList, targetPost, targetSpec,
                readStdinSpec]
              simp only [horig_gt, ↓reduceIte]
              refine Entails.trans ?_ (AtomSep.bupd_intro _)
              refine Entails.trans ?_ (sepExists_intro _ (rem.drop want))
              refine Entails.trans ?_ (sepExists_intro _ (physCur + VerifiedLibraries.Mallocng.Pure.freePhysRefund cap))
              refine Entails.trans ?_ (sepExists_intro _ slotsCur)
              exact pure_sepConj_intro_left ⟨by omega, by omega⟩ (by sep_perm)
        · -- Fits within `STDIN_CAP`: B7 → (B11 | B8..B16) → B12 → B1
          have hnot_over : (BitVec.ofNat 64 (STDIN_CAP - acc.length)).ult (BitVec.ofNat 64 chunk.length) = false := by
            rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : STDIN_CAP - acc.length < 2 ^ 64),
              Nat.mod_eq_of_lt hchunk64]; exact hover
          prog_branch_false by simp [hnot_over]
          let needed := acc.length + chunk.length
          have hneed_le : needed ≤ STDIN_CAP := by dsimp only [needed]; omega
          have hneed64 : needed < 2 ^ 64 := by omega
          -- Shared B12 join continuation (`memcpy` + loop back to B1)
          have hB12 : ∀ (newCap physNext slotsNext : Nat) (newPtr : BitVec 64),
              needed ≤ newCap → newCap ≤ STDIN_CAP → 4096 ≤ newCap →
              physAvail - IO_CALL_PHYS + remGrowPhys STDIN_CAP newCap ≤ physNext →
              slotsAvail - IO_CALL_SLOTS + remGrowSteps STDIN_CAP newCap * IO_STEP_SLOTS ≤ slotsNext →
              (ptsTo (ab 0) .full chunk ∗
                ptsToUninit (ab 0 + BitVec.ofNat 64 chunk.length) (want - chunk.length) ∗
                ptsToUninit (ab 0 + BitVec.ofNat 64 want) (4096 - want) ∗
                (|==> ptsToUninit (ab 0 + 4096#64) 24) ∗ ptsToUninit (ab 0 + 4120#64) 8 ∗
                ptsToUninit sretPtr 24 ∗ RustVecU8Buf m.Block newCap newPtr acc ∗
                stdinStream (rem.drop want) ∗ m.Heap physNext slotsNext) ⊢
                wpBlockTerm (midArch arm64V4Arch (chProg ab)) .erased ext { tlsBase := 0#64 }
                  readStdinL2 ab
                  (fun rets => |==> (allocaRes readStdinL2.allocas ab ∗
                    matchGprList 0 rets fun _ => targetPost [sretPtr] []))
                  (fun rets => |==> matchGprList 0 rets fun _ => targetPost [sretPtr] [])
                  (fun o _ => onExit o) 12
                  ([sretPtr, newPtr, BitVec.ofNat 64 chunk.length, 4096#64,
                    BitVec.ofNat 64 acc.length, BitVec.ofNat 64 STDIN_CAP,
                    BitVec.ofNat 64 (STDIN_CAP + 1), ab 0 + 4128#64,
                    BitVec.ofNat 64 newCap, BitVec.ofNat 64 needed].map (Val.int .w64)) := by
            intro newCap physNext slotsNext newPtr hneed_nc hnc_max hnc_4096 hphysN hslotsN
            prog_enter; prog_steps_block
            refine wpMidOps_call_ext_gpr1_bupd
              (xs := [newPtr + BitVec.ofNat 64 acc.length, ab 0, BitVec.ofNat 64 chunk.length])
              (F := ptsToUninit (ab 0 + BitVec.ofNat 64 chunk.length) (want - chunk.length) ∗
                ptsToUninit (ab 0 + BitVec.ofNat 64 want) (4096 - want) ∗
                ptsToUninit (ab 0 + 4096#64) 24 ∗ ptsToUninit (ab 0 + 4120#64) 8 ∗
                ptsToUninit sretPtr 24 ∗ stdinStream (rem.drop want) ∗ m.Heap physNext slotsNext)
              (fun _ _ => by dsimp only [chProg]; rw [ite_eq_right (by decide)])
              (Or.inr (Or.inl ⟨rfl, rfl, newCap, newPtr, ab 0, acc, chunk, rfl⟩))
              rfl rfl ?_ ?_
            · dsimp only [gprPre, memcpyAppendVecSpec, regsOfGpr]
              have hφ : newPtr + BitVec.ofNat 64 acc.length = newPtr + BitVec.ofNat 64 acc.length ∧
                  ab 0 = ab 0 ∧ BitVec.ofNat 64 chunk.length = BitVec.ofNat 64 chunk.length ∧
                  newCap ≠ 0 ∧ acc.length + chunk.length ≤ newCap ∧ newCap < 2 ^ 63 ∧
                  (ab 0).toNat + chunk.length ≤ 2 ^ 64 :=
                ⟨rfl, rfl, rfl, by omega, hneed_nc, by omega, by omega⟩
              refine Entails.trans (by sep_perm : _ ⊢ (|==> ptsToUninit (ab 0 + 4096#64) 24) ∗ _) ?_
              refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
              exact Entails.trans (pure_sepConj_intro_left hφ Entails.rfl) (by sep_perm)
            · intro _
              dsimp only [gprPost, memcpyAppendVecSpec, regsOfGpr]
              prog_steps_block
              rw [bv_sub_of_le64 (a := STDIN_CAP + 1) (b := needed) (by omega) (by omega)]
              prog_branch_true by
                rw [BitVec.ule_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt hneed64]; change needed ≤ 1048576; omega
              have hlen_app : (acc ++ chunk).length = needed := List.length_append
              have horig' : origStdin = (acc ++ chunk) ++ rem.drop want := by
                rw [List.append_assoc, show chunk = rem.take want from rfl,
                  List.take_append_drop, horig]
              have hwant_next :
                  (if (BitVec.ofNat 64 (STDIN_CAP + 1 - needed)).ult 4096#64 = true
                   then BitVec.ofNat 64 (STDIN_CAP + 1 - needed) else 4096#64) =
                    BitVec.ofNat 64 (min (STDIN_CAP + 1 - (acc ++ chunk).length) 4096) := by
                rw [hlen_app]
                simpa [BitVec.ult_eq_decide] using bv_min_next (capMax := STDIN_CAP) (needed := needed) (by omega)
              -- Fold `chunk` back into `|==> ptsToUninit (ab 0) 4096` before looping to B1
              refine Entails.trans (by sep_perm : _ ⊢
                  (ptsTo (ab 0) .full chunk ∗
                    ptsToUninit (ab 0 + BitVec.ofNat 64 chunk.length) (want - chunk.length) ∗
                    ptsToUninit (ab 0 + BitVec.ofNat 64 want) (4096 - want)) ∗
                  (ptsToUninit (ab 0 + 4096#64) 24 ∗ ptsToUninit (ab 0 + 4120#64) 8 ∗
                    ptsToUninit sretPtr 24 ∗ RustVecU8Buf m.Block newCap newPtr (acc ++ chunk) ∗
                    stdinStream (rem.drop want) ∗ m.Heap physNext slotsNext)) ?_
              refine Entails.trans (sepConj_mono_left _ hfold_chunk) ?_
              have hih := ih (STDIN_CAP + 1 - (acc ++ chunk).length)
                (by rw [hlen_app]; dsimp only [needed]; omega)
                (acc ++ chunk) (rem.drop want) newCap physNext slotsNext newPtr rfl horig'
                (by rw [hlen_app]; exact hneed_nc) hnc_max (.inr hnc_4096) hphysN hslotsN
              simpa [hlen_app, hwant_next] using hih
          -- Enter B7
          prog_enter; prog_steps_block
          rw [show BitVec.ofNat 64 chunk.length + BitVec.ofNat 64 acc.length =
              BitVec.ofNat 64 needed from by rw [bv_add_nat64 (by omega), Nat.add_comm]]
          by_cases hfits : needed ≤ cap
          · have hcap_4096 : 4096 ≤ cap := by rcases hcap_ge with rfl | h <;> omega
            prog_branch_true by
              rw [BitVec.ule_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt hneed64, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)]; exact hfits
            prog_enter; prog_steps_block
            refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 4096#64) 24 ∗ _) ?_
            refine Entails.trans (sepConj_mono_left _ (AtomSep.bupd_intro _)) ?_
            exact Entails.trans (by sep_perm)
              (hB12 cap physCur slotsCur ptr hfits hcap_max hcap_4096 hphys hslots)
          · have hcap_lt : cap < needed := by omega
            prog_branch_false by
              rw [BitVec.ule_eq_decide, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt hneed64, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)]; omega
            -- B8: compute `initCur` and enter B9
            prog_enter; prog_steps_block
            let initCur := if cap = 0 then 4096 else cap
            rw [bv_init_cur (by omega : cap < 2 ^ 64)]
            refine rs_dbl_loop hcap_lt hneed_le (fun finalCur hfc_ge hfc_4096 hfc_hi hfc_dbl => ?_)
              initCur (by dsimp only [initCur]; split <;> omega)
              (by dsimp only [initCur]; split <;> omega)
              (by dsimp only [initCur]; by_cases hc0 : cap = 0 <;> simp [hc0])
            -- B10: compute `newCap = min finalCur STDIN_CAP`
            let newCap := min finalCur STDIN_CAP
            have hnc_need : needed ≤ newCap := Nat.le_min.mpr ⟨hfc_ge, hneed_le⟩
            have hnc_lt : cap < newCap := Nat.lt_of_lt_of_le hcap_lt hnc_need
            have hnc_max : newCap ≤ STDIN_CAP := Nat.min_le_right _ _
            have hnc_4096 : 4096 ≤ newCap := Nat.le_min.mpr ⟨hfc_4096, by omega⟩
            have hnc_dbl : 2 * cap ≤ newCap ∨ newCap = STDIN_CAP := newCap_dbl_or_max hfc_dbl
            have hnc_min_bv :
                (if (BitVec.ofNat 64 finalCur).ult 1048576#64 = true
                 then BitVec.ofNat 64 finalCur else BitVec.ofNat 64 STDIN_CAP) =
                  BitVec.ofNat 64 newCap := by
              simpa [BitVec.ult_eq_decide, newCap, STDIN_CAP] using
                bv_min_cap (by omega : finalCur < 2 ^ 64) (by omega : STDIN_CAP < 2 ^ 64)
            prog_enter; prog_steps_block
            rw [hnc_min_bv,
              bv_sub_of_le64 (a := cap) (b := acc.length) (by omega) hacc_cap,
              bv_sub_of_le64 (a := newCap) (b := acc.length) (by omega) (by omega)]
            prog_branch_true by
              rw [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : cap - acc.length < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : newCap - acc.length < 2 ^ 64)]; omega
            -- B14: check `newCap < acc.length` (false)
            prog_enter; prog_steps_block
            have hnot_lo : (BitVec.ofNat 64 newCap).ult (BitVec.ofNat 64 acc.length) = false := by
              rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : newCap < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : acc.length < 2 ^ 64)]; omega
            prog_branch_false by simp [hnot_lo]
            -- B15: call `finish_grow`
            prog_enter; prog_steps_block
            refine wpMidOps_call_ext_gpr1_bupd
              (xs := [ab 0 + 4096#64, BitVec.ofNat 64 cap, ptr, BitVec.ofNat 64 newCap])
              (F := ptsTo (ab 0) .full chunk ∗
                ptsToUninit (ab 0 + BitVec.ofNat 64 chunk.length) (want - chunk.length) ∗
                ptsToUninit (ab 0 + BitVec.ofNat 64 want) (4096 - want) ∗
                ptsToUninit (ab 0 + 4120#64) 8 ∗ ptsToUninit sretPtr 24 ∗
                stdinStream (rem.drop want))
              (fun _ _ => by dsimp only [chProg]; rw [ite_eq_right (by decide)])
              (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ab 0 + 4096#64, ptr, acc, cap, newCap, physCur, slotsCur, rfl⟩)))
              (by simp [ProofLib.V4.envGetList]) rfl ?_ ?_
            · dsimp only [gprPre, finishGrowVecSpec, regsOfGpr]
              have hφ : ab 0 + 4096#64 = ab 0 + 4096#64 ∧
                  ab 0 + 4096#64 ≠ 0#64 ∧ (ab 0 + 4096#64).toNat % 8 = 0 ∧
                  (ab 0 + 4096#64).toNat + 24 ≤ 2 ^ 64 ∧
                  BitVec.ofNat 64 cap = BitVec.ofNat 64 cap ∧ ptr = ptr ∧
                  BitVec.ofNat 64 newCap = BitVec.ofNat 64 newCap ∧
                  acc.length ≤ cap ∧ cap < newCap ∧ newCap ≤ STDIN_CAP ∧ STDIN_CAP ≤ FILE_CAP ∧
                  4096 ≤ newCap ∧ (2 * cap ≤ newCap ∨ newCap = STDIN_CAP) ∧
                  physAvail - IO_CALL_PHYS + remGrowPhys STDIN_CAP cap ≤ physCur ∧
                  slotsAvail - IO_CALL_SLOTS + remGrowSteps STDIN_CAP cap * IO_STEP_SLOTS ≤ slotsCur :=
                ⟨rfl, hout_nz, hout_al, hout_bnd, rfl, rfl, rfl, hacc_cap, hnc_lt, hnc_max, hsc_le_fc,
                  hnc_4096, hnc_dbl, hphys, hslots⟩
              exact Entails.trans (pure_sepConj_intro_left hφ Entails.rfl)
                (Entails.trans (by sep_perm) (AtomSep.bupd_intro _))
            · intro _
              dsimp only [gprPost, finishGrowVecSpec, regsOfGpr]
              simp only [AtomSep.sepExists_sepConj_left]
              refine sepExists_elim fun newPtr => sepExists_elim fun physNext =>
                sepExists_elim fun slotsNext => ?_
              refine Entails.trans (by sep_cancel : _ ⊢
                  ⌜physAvail - IO_CALL_PHYS + remGrowPhys STDIN_CAP newCap ≤ physNext ∧
                    slotsAvail - IO_CALL_SLOTS + remGrowSteps STDIN_CAP newCap * IO_STEP_SLOTS ≤ slotsNext⌝ ∗
                  (ptsToU64 (ab 0 + 4096#64) .full 0#64 ∗
                    ptsToU64 ((ab 0 + 4096#64) + 8#64) .full newPtr ∗
                    ptsToU64 ((ab 0 + 4096#64) + 16#64) .full (BitVec.ofNat 64 newCap) ∗
                    RustVecU8Buf m.Block newCap newPtr acc ∗ m.Heap physNext slotsNext ∗
                    ptsTo (ab 0) .full chunk ∗
                    ptsToUninit (ab 0 + BitVec.ofNat 64 chunk.length) (want - chunk.length) ∗
                    ptsToUninit (ab 0 + BitVec.ofNat 64 want) (4096 - want) ∗
                    ptsToUninit (ab 0 + 4120#64) 8 ∗ ptsToUninit sretPtr 24 ∗
                    stdinStream (rem.drop want))) ?_
              refine pure_sepConj_elim_left fun ⟨hphysN, hslotsN⟩ => ?_
              prog_steps_block
              -- B16: load `newPtr` and restore `out24` before entering B12
              prog_enter; prog_steps_block
              refine Entails.trans (by sep_perm : _ ⊢
                  (ptsToU64 (ab 0 + 4096#64) .full 0#64 ∗
                    ptsToU64 ((ab 0 + 4096#64) + 8#64) .full newPtr ∗
                    ptsToU64 ((ab 0 + 4096#64) + 16#64) .full (BitVec.ofNat 64 newCap)) ∗
                  (ptsTo (ab 0) .full chunk ∗
                    ptsToUninit (ab 0 + BitVec.ofNat 64 chunk.length) (want - chunk.length) ∗
                    ptsToUninit (ab 0 + BitVec.ofNat 64 want) (4096 - want) ∗
                    ptsToUninit (ab 0 + 4120#64) 8 ∗ ptsToUninit sretPtr 24 ∗
                    RustVecU8Buf m.Block newCap newPtr acc ∗
                    stdinStream (rem.drop want) ∗ m.Heap physNext slotsNext)) ?_
              refine Entails.trans (sepConj_mono_left _ (out24_to_uninit (ab 0 + 4096#64) 0#64 newPtr (BitVec.ofNat 64 newCap))) ?_
              exact Entails.trans (by sep_perm)
                (hB12 newCap physNext slotsNext newPtr hnc_need hnc_max hnc_4096 hphysN hslotsN)
  -- Dispatch into `hloop` with initial `acc = []`, `cap = 0`, `ptr = 1#64`
  have hinit := hloop (STDIN_CAP + 1) [] origStdin 0 physAvail slotsAvail 1#64 rfl rfl
    (Nat.le_refl _) (Nat.zero_le _) (.inl rfl)
    (remGrowPhys_init STDIN_CAP hphys_init) (remGrowSteps_init_slots STDIN_CAP hslots_init)
  exact Entails.trans (by sep_perm) hinit

theorem read_stdin_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr : BitVec 64)
    (origStdin : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr readStdinSym) ctx
      (readStdinSpec m sretPtr origStdin physAvail slotsAvail) := by
  rw [hpl.sym_read_stdin]
  exact read_stdin_atom_ok m sretPtr origStdin physAvail slotsAvail hpl hctx hm

end LibsignalBinary.Proofs.Cli.IoReadStdin
