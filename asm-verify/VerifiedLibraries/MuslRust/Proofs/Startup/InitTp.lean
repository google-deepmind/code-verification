/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Pure.Tls
public import VerifiedLibraries.MuslRust.Proofs.Startup.SetThreadArea
import ProofLib.Arm64.V5
import VerifiedLibraries.MuslRust.Proofs.V4.V5Helpers
import VerifiedLibraries.MuslRust.Proofs.V4.StartupTlsBaseV4

/-!
# MuslRust `__init_tp` Proof (`VerifiedLibraries.MuslRust.Proofs.Startup.InitTp`)

Verifies GCC-compiled `init_tpAtom` (`__init_tp(td)`, `stackNeed := 32`) via ProofLib V5:
1. Stores `td->self = td` at `[td, td + 8)` and advances `x0 := td + 0xc8`.
2. Calls `__set_thread_area(td + 0xc8)` at offset `0x18`, setting `TPIDR_EL0 := td + 0xc8` and
   returning `0`.
3. Sets `libc.can_do_threads := 1` at `__libc + 0x0`, sets `td->detach_state := 2` at `td + 0x28`,
   invokes `SYS_set_tid_address(&__thread_list_lock)` (`w8 = 96`) at offset `0x48`, populates
   `td->prev = td->next = td` (`td + 0x08`, `td + 0x10`), `td->sysinfo` (`*__sysinfo` at `td + 0x18`),
   `td->tid` (`SIM_TID` at `td + 0x20`), `td->robust_list.head` (`td + 0x78` at `td + 0x78`), and
   `td->locale` (`__libc + 0x38` at `td + 0x98`), returning `0`.
4. Freezes `tpidrOwn .full (td + 0xc8)` to persistent `tpidrOwn .discarded (td + 0xc8)`, exposing
   both `tpidrOwn .discarded (td + 0xc8)` (for `RustStd` thread-local storage at `tp + 0x10`) and
   `ErrnoOwn` (`[td + 0x24, td + 0x28) = (td + 0xc8) - 0xa4`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open ProofLib.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V4
open ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust.V4

public section

/-- AAPCS64 contract for `__init_tp(td)` (`stackNeed := 32`): initializes `200`-byte thread
    descriptor `td`, sets `libc.can_do_threads := 1`, installs `TPIDR_EL0 := td + 0xc8` frozen
    into both `tpidrOwn .discarded (rb.x0 + 0xc8#64)` and `ErrnoOwn`, and returns `0`. -/
@[expose] def initTpSpec (pl : LinkPlacement) (oldTp : BitVec 64)
    (tdBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜rb.x0.toNat + Pure.pthreadPrefixBytes ≤ 2 ^ 64 ∧
      tdBs.length = Pure.pthreadPrefixBytes ∧
      libcBs.length = libcAtom.size ∧
      sysinfoBs.length = sysinfoAtom.size⌝ ∗
    ptsTo rb.x0 .full tdBs ∗
    ptsTo (pl.symAddr "__libc") .full libcBs ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
    tpidrOwn .full oldTp
  post := fun rb rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    tpidrOwn .discarded (rb.x0 + 0xc8#64) ∗
    ErrnoOwn ∗
    ptsTo (pl.symAddr "__libc") .full (AtomSep.Pure.writeSlice libcBs 0 [1#8]) ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs

#derive_abi_frames initTpSpec

end -- public section

private theorem split_td_for_init_tp (td : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = Pure.pthreadPrefixBytes) :
    ptsTo td .full bs ⊢ |==>
      (ptsToUninit td 36 ∗
        ptsToU32 ((td + 0xc8#64) - 0xa4#64) .full (word32OfBytesLE bs 0x24) ∗
        ptsToUninit (td + 40#64) 160) := by
  have hc8 : Pure.pthreadPrefixBytes = 200 := rfl
  rw [Pure.tp_sub_0xa4_eq_td_add_0x24]
  dsimp only [ptsToU32]
  rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega : 0x24 + 4 ≤ bs.length)]
  sep_frame

private theorem split_td_prefix_36 (td : BitVec 64) :
    ptsToUninit td 36 =
      (ptsToUninit td 8 ∗ ptsToUninit (td + 8#64) 8 ∗ ptsToUninit (td + 16#64) 8 ∗
       ptsToUninit (td + 24#64) 8 ∗ ptsToUninit (td + 32#64) 4) := by
  have h1 : ptsToUninit td 36 = (ptsToUninit td 8 ∗ ptsToUninit (td + 8#64) 28) :=
    ptsToUninit_split td 8 28 (by omega)
  have h2 : ptsToUninit (td + 8#64) 28 = (ptsToUninit (td + 8#64) 8 ∗ ptsToUninit (td + 16#64) 20) := by
    have heq : (td + 8#64) + 8#64 = td + 16#64 := by rw [BitVec.add_assoc]; rfl
    rw [← heq]; exact ptsToUninit_split _ 8 20 (by omega)
  have h3 : ptsToUninit (td + 16#64) 20 = (ptsToUninit (td + 16#64) 8 ∗ ptsToUninit (td + 24#64) 12) := by
    have heq : (td + 16#64) + 8#64 = td + 24#64 := by rw [BitVec.add_assoc]; rfl
    rw [← heq]; exact ptsToUninit_split _ 8 12 (by omega)
  have h4 : ptsToUninit (td + 24#64) 12 = (ptsToUninit (td + 24#64) 8 ∗ ptsToUninit (td + 32#64) 4) := by
    have heq : (td + 24#64) + 8#64 = td + 32#64 := by rw [BitVec.add_assoc]; rfl
    rw [← heq]; exact ptsToUninit_split _ 8 4 (by omega)
  rw [h1, h2, h3, h4]

private theorem split_td_suffix_160 (td : BitVec 64) :
    ptsToUninit (td + 40#64) 160 =
      (ptsToUninit (td + 0x28#64) 4 ∗ ptsToUninit (td + 0x2c#64) 76 ∗
       ptsToUninit (td + 0x78#64) 8 ∗ ptsToUninit (td + 0x80#64) 24 ∗
       ptsToUninit (td + 0x98#64) 8 ∗ ptsToUninit (td + 0xa0#64) 40) := by
  have h1 : ptsToUninit (td + 40#64) 160 =
      (ptsToUninit (td + 0x28#64) 4 ∗ ptsToUninit (td + 0x2c#64) 156) := by
    have heq : (td + 0x28#64) + 4#64 = td + 0x2c#64 := by rw [BitVec.add_assoc]; rfl
    rw [← heq]; exact ptsToUninit_split _ 4 156 (by omega)
  have h2 : ptsToUninit (td + 0x2c#64) 156 =
      (ptsToUninit (td + 0x2c#64) 76 ∗ ptsToUninit (td + 0x78#64) 80) := by
    have heq : (td + 0x2c#64) + 76#64 = td + 0x78#64 := by rw [BitVec.add_assoc]; rfl
    rw [← heq]; exact ptsToUninit_split _ 76 80 (by omega)
  have h3 : ptsToUninit (td + 0x78#64) 80 =
      (ptsToUninit (td + 0x78#64) 8 ∗ ptsToUninit (td + 0x80#64) 72) := by
    have heq : (td + 0x78#64) + 8#64 = td + 0x80#64 := by rw [BitVec.add_assoc]; rfl
    rw [← heq]; exact ptsToUninit_split _ 8 72 (by omega)
  have h4 : ptsToUninit (td + 0x80#64) 72 =
      (ptsToUninit (td + 0x80#64) 24 ∗ ptsToUninit (td + 0x98#64) 48) := by
    have heq : (td + 0x80#64) + 24#64 = td + 0x98#64 := by rw [BitVec.add_assoc]; rfl
    rw [← heq]; exact ptsToUninit_split _ 24 48 (by omega)
  have h5 : ptsToUninit (td + 0x98#64) 48 =
      (ptsToUninit (td + 0x98#64) 8 ∗ ptsToUninit (td + 0xa0#64) 40) := by
    have heq : (td + 0x98#64) + 8#64 = td + 0xa0#64 := by rw [BitVec.add_assoc]; rfl
    rw [← heq]; exact ptsToUninit_split _ 8 40 (by omega)
  rw [h1, h2, h3, h4, h5]

private theorem freeze_tpidr_and_errnoOwn (tp : BitVec 64) (errnoVal : BitVec 32) :
    (tpidrOwn .full tp ∗ ptsToU32 (tp - 0xa4#64) .full errnoVal) ⊢
      |==> (tpidrOwn .discarded tp ∗ ErrnoOwn) := by
  refine Entails.trans (sepConj_mono_left _ (tpidrOwn_persist .full tp)) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  apply bupd_mono
  have hdup : tpidrOwn .discarded tp ⊢ tpidrOwn .discarded tp ∗ tpidrOwn .discarded tp := by
    sep_cancel
  refine Entails.trans (sepConj_mono_left _ hdup) ?_
  rw [sepConj_assoc]
  apply sepConj_mono_right
  unfold ErrnoOwn
  refine Entails.trans ?_
    (sepExists_intro
      (fun t => ∃ₛ ev, tpidrOwn .discarded t ∗ ptsToU32 (t - 0xa4#64) .full ev)
      tp)
  exact sepExists_intro
    (fun ev => tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full ev)
    errnoVal

private theorem wpOps_call_erased_v5 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {spec : V4CallSpec SepProp} {Pre F : SepProp}
    (hCall : envCtx.calls sym cc spec)
    (hPre : Pre ⊢ spec.pre (envGetList env argVars) ∗ F)
    (hCont : ∀ rets : List Val,
      (spec.post (envGetList env argVars) rets ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (rets.reverse ++ env) k) :
    Pre ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k := by
  dsimp only [wpOps]
  refine Entails.trans hPre ?_
  exact ProofLib.V4.wpOp_call_intro arm64V4Arch .erased envCtx cfg ab onExit sym cc argVars env _
    spec hCall fun rets =>
      Entails.trans (by change (F ∗ spec.post (envGetList env argVars) rets) ⊢ _; sep_perm) (hCont rets)

public section

/-- General `init_tpAtom` contract parameterized over any persistent code/callee context `ctx`. -/
theorem init_tp_ok_of_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (oldTp : BitVec 64) (tdBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded init_tpAtom pl)
    (hset_tp : AbiCallOk onExit
      (pl.callTarget init_tpAtom.id 0x18 (.sym "__set_thread_area" false))
      ctx (setThreadAreaSpec oldTp)) :
    AbiCallOk onExit (pl.atomAddr init_tpAtom.id) ctx
      (initTpSpec pl oldTp tdBs libcBs sysinfoDq sysinfoBs) := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [initTpSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb.x0.toNat + Pure.pthreadPrefixBytes ≤ 2 ^ 64 ∧
        tdBs.length = Pure.pthreadPrefixBytes ∧
        libcBs.length = libcAtom.size ∧
        sysinfoBs.length = sysinfoAtom.size⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsTo rb.x0 .full tdBs ∗
        ptsTo (pl.symAddr "__libc") .full libcBs ∗
        ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
        tpidrOwn .full oldTp))
    (by sep_perm) ?_
  refine Reaches.pure_left fun ⟨htd_bound, htd_len, hlibc_len, hsys_len⟩ => ?_
  have _ := htd_bound
  have hlibc_sz : libcBs.length = 104 := hlibc_len
  have hsys_sz : sysinfoBs.length = 8 := hsys_len
  -- Extract `cap ≤ rb.sp.toNat` (hence `32 ≤ rb.sp.toNat`) without consuming `StackBelow rb.sp cap`
  have hStackCap : StackBelow rb.sp cap ⊢ ⌜cap ≤ rb.sp.toNat⌝ ∗ StackBelow rb.sp cap := by
    unfold StackBelow
    refine pure_sepConj_elim_left fun h =>
      pure_sepConj_intro_left h (pure_sepConj_intro_left h (Entails.refl _))
  refine Reaches.mono_pre
    (P' := ⌜cap ≤ rb.sp.toNat⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsTo rb.x0 .full tdBs ∗
        ptsTo (pl.symAddr "__libc") .full libcBs ∗
        ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
        tpidrOwn .full oldTp))
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hStackCap)))
      (by sep_perm)) ?_
  refine Reaches.pure_left fun hCapSp => ?_
  have hSp32 : 32 ≤ rb.sp.toNat := Nat.le_trans hcap hCapSp
  -- Split `td` into `[td, td + 36)`, `errno` (`td + 0x24`), and `[td + 40, td + 200)`
  let td := rb.x0
  let newTp := td + 0xc8#64
  refine Reaches.bupd_left
    (Q := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      (ptsToUninit td 36 ∗
        ptsToU32 (newTp - 0xa4#64) .full (word32OfBytesLE tdBs 0x24) ∗
        ptsToUninit (td + 40#64) 160) ∗
      ptsTo (pl.symAddr "__libc") .full libcBs ∗
      ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
      tpidrOwn .full oldTp)
    ?_ ?_
  · refine Entails.trans
      (Q := ptsTo td .full tdBs ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
         ptsTo (pl.symAddr "__libc") .full libcBs ∗
         ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
         tpidrOwn .full oldTp))
      (by sep_perm) ?_
    refine Entails.trans (bupd_sep_pair (split_td_for_init_tp td tdBs htd_len) (bupd_intro _))
      (bupd_mono (by sep_perm))
  rw [split_td_prefix_36 td, split_td_suffix_160 td]
  -- Stage 1 (`+0x00 .. +0x14`): V4 prefix lowering, framing `tpidrOwn .full oldTp` outside
  let TdRest := ptsToUninit (td + 8#64) 8 ∗ ptsToUninit (td + 16#64) 8 ∗
    ptsToUninit (td + 24#64) 8 ∗ ptsToUninit (td + 32#64) 4 ∗
    ptsToUninit (td + 0x28#64) 4 ∗ ptsToUninit (td + 0x2c#64) 76 ∗
    ptsToUninit (td + 0x78#64) 8 ∗ ptsToUninit (td + 0x80#64) 24 ∗
    ptsToUninit (td + 0x98#64) 8 ∗ ptsToUninit (td + 0xa0#64) 40
  let F1 := ctx ∗ TdRest ∗
    ptsToU32 (newTp - 0xa4#64) .full (word32OfBytesLE tdBs 0x24) ∗
    ptsTo (pl.symAddr "__libc") .full libcBs ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
    tpidrOwn .full oldTp
  have hDupCode : ctx ⊢ ctx ∗ CodeAtomLoaded init_tpAtom pl :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono (Entails.refl _) hcode)
  refine Reaches.mono_pre
    (P' := (CodeAtomLoaded init_tpAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit td 8) ∗ F1)
    (Entails.trans (sepConj_mono_left _ hDupCode) (by dsimp only [F1, TdRest, td]; sep_perm)) ?_
  refine Reaches.bind (Reaches.frame (R := F1) (init_tp_prefix_reaches_v4 pl rb cap hsp hcap)) fun pc1 => ?_
  refine Reaches.mono_pre
    (P' := ⌜pc1 = pl.atomAddr init_tpAtom.id + 0x18#64⌝ ∗
      ((∃ₛ rb1 : MachineRegs,
          ⌜CalleeSavedPreserved { rb with sp := rb.sp - 32#64, x19 := rb.x0, x29 := rb1.x29 } rb1 ∧
           rb1.x0 = newTp⌝ ∗
          regsOwn rb1 ∗
          StackBelow (rb.sp - 32#64) (cap - 32) ∗
          ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29) ∗
          ptsTo (rb.sp - 24#64) .full (leBytes64 rb.x30) ∗
          ptsTo (rb.sp - 16#64) .full (leBytes64 rb.x19) ∗
          ptsToUninit (rb.sp - 8#64) 8 ∗
          ptsTo td .full (leBytes64 td)) ∗ F1))
    (by dsimp only [newTp, td]; sep_perm) ?_
  refine Reaches.pure_left fun hPc1 => ?_
  subst hPc1
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun rb1 => ?_
  refine Reaches.mono_pre
    (P' := ⌜CalleeSavedPreserved { rb with sp := rb.sp - 32#64, x19 := rb.x0, x29 := rb1.x29 } rb1 ∧
        rb1.x0 = newTp⌝ ∗
      (ctx ∗ regsOwn rb1 ∗ StackBelow rb1.sp (cap - 32) ∗
        (setThreadAreaSpec oldTp).pre { rb1 with x30 := pl.atomAddr init_tpAtom.id + 0x1c#64 } ∗
        (ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29) ∗
         ptsTo (rb.sp - 24#64) .full (leBytes64 rb.x30) ∗
         ptsTo (rb.sp - 16#64) .full (leBytes64 rb.x19) ∗
         ptsToUninit (rb.sp - 8#64) 8 ∗
         ptsTo td .full (leBytes64 td) ∗ TdRest ∗
         ptsToU32 (newTp - 0xa4#64) .full (word32OfBytesLE tdBs 0x24) ∗
         ptsTo (pl.symAddr "__libc") .full libcBs ∗
         ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs)))
    ?_ ?_
  · refine Entails.trans
      (Q := ⌜CalleeSavedPreserved { rb with sp := rb.sp - 32#64, x19 := rb.x0, x29 := rb1.x29 } rb1 ∧
          rb1.x0 = newTp⌝ ∗
        (regsOwn rb1 ∗ StackBelow (rb.sp - 32#64) (cap - 32) ∗
         ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29) ∗
         ptsTo (rb.sp - 24#64) .full (leBytes64 rb.x30) ∗
         ptsTo (rb.sp - 16#64) .full (leBytes64 rb.x19) ∗
         ptsToUninit (rb.sp - 8#64) 8 ∗
         ptsTo td .full (leBytes64 td) ∗ F1))
      (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hCs1, hX01⟩ => ?_
    refine pure_sepConj_intro_left ⟨hCs1, hX01⟩ ?_
    rw [hCs1.sp_eq]
    dsimp only [F1, setThreadAreaSpec]
    sep_perm
  refine Reaches.pure_left fun ⟨hCs1, hX01⟩ => ?_
  -- Stage 2 (`+0x18`): `bl __set_thread_area` transitioning `tpidrOwn .full oldTp → tpidrOwn .full newTp`
  have hsp1 : rb1.sp.toNat % 16 = 0 := by
    rw [hCs1.sp_eq]
    have hle : 32#64 ≤ rb.sp := BitVec.le_def.mpr hSp32
    rw [BitVec.toNat_sub_of_le hle]
    change (rb.sp.toNat - 32) % 16 = 0
    omega
  refine init_tp_call_set_thread_area_v4 (spec := setThreadAreaSpec oldTp)
    hcode hsp1 (Nat.zero_le _) hset_tp fun rbMid hCs2 => ?_
  dsimp only [setThreadAreaSpec]
  rw [hX01, hCs1.sp_eq]
  refine Reaches.mono_pre
    (P' := ⌜rbMid.x0 = 0#64⌝ ∗
      (ctx ∗ regsOwn rbMid ∗
        (tpidrOwn .full newTp ∗ ptsToU32 (newTp - 0xa4#64) .full (word32OfBytesLE tdBs 0x24)) ∗
        StackBelow (rb.sp - 32#64) (cap - 32) ∗
        ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29) ∗
        ptsTo (rb.sp - 24#64) .full (leBytes64 rb.x30) ∗
        ptsTo (rb.sp - 16#64) .full (leBytes64 rb.x19) ∗
        ptsToUninit (rb.sp - 8#64) 8 ∗
        (ptsTo td .full (leBytes64 td) ∗ TdRest ∗
         ptsTo (pl.symAddr "__libc") .full libcBs ∗
         ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs)))
    (by sep_perm) ?_
  refine Reaches.pure_left fun hX0Zero => ?_
  -- Mint `isMainThread` from full `tpidrOwn .full newTp` before freezing `tpidrOwn`
  refine Reaches.mono_pre
    (P' := tpidrOwn .full newTp ∗
      (ctx ∗ regsOwn rbMid ∗
        ptsToU32 (newTp - 0xa4#64) .full (word32OfBytesLE tdBs 0x24) ∗
        StackBelow (rb.sp - 32#64) (cap - 32) ∗
        ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29) ∗
        ptsTo (rb.sp - 24#64) .full (leBytes64 rb.x30) ∗
        ptsTo (rb.sp - 16#64) .full (leBytes64 rb.x19) ∗
        ptsToUninit (rb.sp - 8#64) 8 ∗
        (ptsTo td .full (leBytes64 td) ∗ TdRest ∗
         ptsTo (pl.symAddr "__libc") .full libcBs ∗
         ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs)))
    (by sep_perm) ?_
  refine Reaches.intro_singleThread_of_tpidr_full ?_
  refine Reaches.mono_pre
    (P' := (ctx ∗ isMainThread) ∗ regsOwn rbMid ∗
      (tpidrOwn .full newTp ∗ ptsToU32 (newTp - 0xa4#64) .full (word32OfBytesLE tdBs 0x24)) ∗
      StackBelow (rb.sp - 32#64) (cap - 32) ∗
      ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29) ∗
      ptsTo (rb.sp - 24#64) .full (leBytes64 rb.x30) ∗
      ptsTo (rb.sp - 16#64) .full (leBytes64 rb.x19) ∗
      ptsToUninit (rb.sp - 8#64) 8 ∗
      (ptsTo td .full (leBytes64 td) ∗ TdRest ∗
       ptsTo (pl.symAddr "__libc") .full libcBs ∗
       ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs))
    (Entails.trans (sepConj_elim_right _ _) (by sep_perm)) ?_
  -- Freeze `tpidrOwn .full newTp` + `errno` into `tpidrOwn .discarded newTp ∗ ErrnoOwn`
  refine Reaches.bupd_left
    (Q := (ctx ∗ isMainThread) ∗ regsOwn rbMid ∗
      tpidrOwn .discarded newTp ∗
      StackBelow (rb.sp - 32#64) (cap - 32) ∗
      ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29) ∗
      ptsTo (rb.sp - 24#64) .full (leBytes64 rb.x30) ∗
      ptsTo (rb.sp - 16#64) .full (leBytes64 rb.x19) ∗
      ptsToUninit (rb.sp - 8#64) 8 ∗
      (ErrnoOwn ∗ ptsTo td .full (leBytes64 td) ∗ TdRest ∗
       ptsTo (pl.symAddr "__libc") .full libcBs ∗
       ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs))
    ?_ ?_
  · refine Entails.trans
      (Q := (tpidrOwn .full newTp ∗ ptsToU32 (newTp - 0xa4#64) .full (word32OfBytesLE tdBs 0x24)) ∗
        ((ctx ∗ isMainThread) ∗ regsOwn rbMid ∗
         StackBelow (rb.sp - 32#64) (cap - 32) ∗
         ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29) ∗
         ptsTo (rb.sp - 24#64) .full (leBytes64 rb.x30) ∗
         ptsTo (rb.sp - 16#64) .full (leBytes64 rb.x19) ∗
         ptsToUninit (rb.sp - 8#64) 8 ∗
         (ptsTo td .full (leBytes64 td) ∗ TdRest ∗
          ptsTo (pl.symAddr "__libc") .full libcBs ∗
          ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs)))
      (by sep_perm) ?_
    refine Entails.trans
      (bupd_sep_pair (freeze_tpidr_and_errnoOwn newTp (word32OfBytesLE tdBs 0x24)) (bupd_intro _))
      (bupd_mono (by sep_perm))
  -- Stage 3 (`+0x1c .. +0x84`): V4 suffix lowering with `SYS_set_tid_address`
  have hCsMid : CalleeSavedPreserved { rb with sp := rb.sp - 32#64, x19 := rb.x0, x29 := rbMid.x29 } rbMid :=
    ⟨hCs2.x19_eq.trans hCs1.x19_eq, hCs2.x20_eq.trans hCs1.x20_eq, hCs2.x21_eq.trans hCs1.x21_eq,
     hCs2.x22_eq.trans hCs1.x22_eq, hCs2.x23_eq.trans hCs1.x23_eq, hCs2.x24_eq.trans hCs1.x24_eq,
     hCs2.x25_eq.trans hCs1.x25_eq, hCs2.x26_eq.trans hCs1.x26_eq, hCs2.x27_eq.trans hCs1.x27_eq,
     hCs2.x28_eq.trans hCs1.x28_eq, rfl, hCs2.sp_eq.trans hCs1.sp_eq,
     hCs2.d8_eq.trans hCs1.d8_eq, hCs2.d9_eq.trans hCs1.d9_eq, hCs2.d10_eq.trans hCs1.d10_eq,
     hCs2.d11_eq.trans hCs1.d11_eq, hCs2.d12_eq.trans hCs1.d12_eq, hCs2.d13_eq.trans hCs1.d13_eq,
     hCs2.d14_eq.trans hCs1.d14_eq, hCs2.d15_eq.trans hCs1.d15_eq⟩
  let setTidV4 : V4CallSpec SepProp :=
    { cc := 3
      pre := fun args =>
        match args with
        | [.int .w64 nr, .int .w64 _] => ⌜nr = SYS_SET_TID_ADDRESS⌝
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [.int .w64 r] => ⌜r = SIM_TID⌝
        | _ => ⌜False⌝ }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun s =>
        match s with
        | 2 => pl.symAddr "__libc"
        | 3 => pl.symAddr "__thread_list_lock"
        | 4 => pl.symAddr "__sysinfo"
        | 5 => pl.symAddr "__libc" + 56#64
        | _ => 0#64
      calls := fun sym cc spec => sym = 6 ∧ cc = 3 ∧ spec = setTidV4
      callsInd := fun _ _ _ => False }
  let QPost := ErrnoOwn ∗
    ptsTo (pl.symAddr "__libc") .full (AtomSep.Pure.writeSlice libcBs 0 [1#8]) ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs
  have hSvc : ∀ spec, envCtx.calls 6 3 spec →
      ∀ (pc0 : BitVec 64) (rbS : MachineRegs) (tp0 : BitVec 64),
        pc0.toNat % 4 = 0 →
        Reaches onExit pc0
          ((ctx ∗ isMainThread) ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗
            regsOwn rbS ∗ tpidrOwn .discarded tp0 ∗
            spec.pre ([Arm64Loc.x8, Arm64Loc.x0].map (Arm64Loc.readMachineRegs rbS)))
          (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
            ∃ₛ r : BitVec 64, regsOwn { rbS with x0 := r } ∗
              spec.post ([Arm64Loc.x8, Arm64Loc.x0].map (Arm64Loc.readMachineRegs rbS)) [.int .w64 r]) := by
    intro spec ⟨_, _, hEq⟩ pc0 rbS tp0 hAl
    subst hEq
    have hR8 : Arm64Loc.readMachineRegs rbS Arm64Loc.x8 = .int .w64 rbS.x8 := rfl
    have hR0 : Arm64Loc.readMachineRegs rbS Arm64Loc.x0 = .int .w64 rbS.x0 := rfl
    simp only [setTidV4, List.map_cons, List.map_nil, hR8, hR0]
    refine Reaches.mono_pre
      (P' := ⌜rbS.x8 = SYS_SET_TID_ADDRESS⌝ ∗
        ((isMainThread ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗ regsOwn rbS) ∗
          (ctx ∗ tpidrOwn .discarded tp0)))
      (by sep_perm) ?_
    refine Reaches.pure_left fun hNr => ?_
    refine Reaches.mono_post ?_
      (Reaches.frame (R := ctx ∗ tpidrOwn .discarded tp0)
        (Reaches.step_sys_tid hAl (Or.inl hNr)))
    intro pc'
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (affine_elim ctx))) ?_
    refine Entails.trans
      (Q := ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗ regsOwn { rbS with x0 := SIM_TID })
      (by sep_perm) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ SIM_TID)
    exact Entails.trans (by sep_perm : regsOwn { rbS with x0 := SIM_TID } ⊢ regsOwn { rbS with x0 := SIM_TID } ∗ emp)
      (sepConj_mono_right _ (pure_intro rfl))
  have hS2 : envCtx.symAddr 2 = pl.symAddr "__libc" := rfl
  have hS3 : envCtx.symAddr 3 = pl.symAddr "__thread_list_lock" := rfl
  have hS4 : envCtx.symAddr 4 = pl.symAddr "__sysinfo" := rfl
  have hS5 : envCtx.symAddr 5 = pl.symAddr "__libc" + 56#64 := rfl
  have hWp :
      (ErrnoOwn ∗ ptsTo td .full (leBytes64 td) ∗ TdRest ∗
       ptsTo (pl.symAddr "__libc") .full libcBs ∗
       ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs) ⊢
      wpOps arm64V4Arch .erased envCtx { tlsBase := newTp } (fun _ => rb.sp - 32#64)
        (fun out _ => onExit out) init_tp_libc_ops [.int .w64 rb.x0]
        (fun env1 =>
          ⌜envGet env1 10 = .int .w64 rb.x0⌝ ∗
          wpOps arm64V4Arch .erased envCtx { tlsBase := newTp } (fun _ => rb.sp - 32#64)
            (fun out _ => onExit out) init_tp_tail_ops [.int .w64 rb.x0]
            (fun env' => ⌜envGet env' 13 = .int .w64 0#64⌝ ∗ QPost)) := by
    let libc := pl.symAddr "__libc"
    let sysinfo := pl.symAddr "__sysinfo"
    have hA2 : arm64V4Arch.symAddr envCtx 2 = libc := rfl
    have hA4 : arm64V4Arch.symAddr envCtx 4 = sysinfo := rfl
    refine Entails.trans
      (Q := ptsTo libc .full libcBs ∗
        (ptsTo sysinfo sysinfoDq sysinfoBs ∗ ErrnoOwn ∗ ptsTo td .full (leBytes64 td) ∗ TdRest))
      (by dsimp only [libc, sysinfo]; sep_perm) ?_
    -- Step `init_tp_libc_ops`: write `1#8` to `libc.can_do_threads` (`libc + 0`)
    dsimp only [init_tp_libc_ops]
    repeat prog_pure
    refine wpOps_store_slice0_erased (A := arm64V4Arch) (newBs := [1#8]) (wLen := 1)
      ?_ rfl rfl (by dsimp only [MemW.bytes]; omega) rfl ?_
    · simp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some, Val.as64, hA2]
    dsimp only [wpOps]
    refine pure_sepConj_intro_left rfl ?_
    -- Step `init_tp_tail_ops`
    dsimp only [init_tp_tail_ops]
    repeat prog_pure
    dsimp only [TdRest]
    -- Store `td->detach_state := 2` at `td + 0x28`
    prog_store
    -- `SYS_set_tid_address` via `.call 6 3 [7, 3]`
    refine wpOps_call_erased_v5 (spec := setTidV4) ⟨rfl, rfl, rfl⟩
      (F := ptsTo (td + 0x28#64) .full (Val.encodeLE .w32 (.int .w32 2#32)) ∗
        ptsTo libc .full ([1#8] ++ libcBs.drop 1) ∗
        ptsTo sysinfo sysinfoDq sysinfoBs ∗
        ErrnoOwn ∗ ptsTo td .full (leBytes64 td) ∗
        ptsToUninit (td + 8#64) 8 ∗ ptsToUninit (td + 16#64) 8 ∗
        ptsToUninit (td + 24#64) 8 ∗ ptsToUninit (td + 32#64) 4 ∗
        ptsToUninit (td + 0x2c#64) 76 ∗ ptsToUninit (td + 0x78#64) 8 ∗
        ptsToUninit (td + 0x80#64) 24 ∗ ptsToUninit (td + 0x98#64) 8 ∗
        ptsToUninit (td + 0xa0#64) 40) ?_ fun rets => ?_
    · refine pure_sepConj_intro_left rfl (by sep_perm)
    · cases rets with
      | nil => dsimp only [setTidV4]; exact pure_sepConj_elim_left False.elim
      | cons r rest =>
        cases r with
        | bool _ | v128 _ => dsimp only [setTidV4]; exact pure_sepConj_elim_left False.elim
        | int w tidVal =>
          cases w with
          | w8 | w16 | w32 => dsimp only [setTidV4]; exact pure_sepConj_elim_left False.elim
          | w64 =>
            cases rest with
            | cons _ _ => dsimp only [setTidV4]; exact pure_sepConj_elim_left False.elim
            | nil =>
              refine pure_sepConj_elim_left fun _hTid => ?_
              dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
              repeat prog_pure
              -- Load `*__sysinfo` from `ptsTo sysinfo sysinfoDq sysinfoBs` (off 0)
              refine Entails.trans
                (Q := ptsTo sysinfo sysinfoDq sysinfoBs ∗
                  (ptsTo (td + 0x28#64) .full (Val.encodeLE .w32 (.int .w32 2#32)) ∗
                   ptsTo libc .full ([1#8] ++ libcBs.drop 1) ∗
                   ErrnoOwn ∗ ptsTo td .full (leBytes64 td) ∗
                   ptsToUninit (td + 8#64) 8 ∗ ptsToUninit (td + 16#64) 8 ∗
                   ptsToUninit (td + 24#64) 8 ∗ ptsToUninit (td + 32#64) 4 ∗
                   ptsToUninit (td + 0x2c#64) 76 ∗ ptsToUninit (td + 0x78#64) 8 ∗
                   ptsToUninit (td + 0x80#64) 24 ∗ ptsToUninit (td + 0x98#64) 8 ∗
                   ptsToUninit (td + 0xa0#64) 40))
                (by sep_perm) ?_
              refine wpOps_load_slice_erased (A := arm64V4Arch) (off := 0) ?_
                (by dsimp only [MemW.bytes]; omega) ?_
              · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
                  Val.as64, hA4, BitVec.add_zero]
              repeat prog_pure
              -- Store `td->prev`, `td->next`, `td->sysinfo`, `td->tid`, `td->robust_list.head`, `td->locale`
              prog_store
              repeat prog_pure
              prog_store
              repeat prog_pure
              prog_store
              repeat prog_pure
              prog_store
              repeat prog_pure
              prog_store
              repeat prog_pure
              prog_store
              dsimp only [wpOps]
              refine pure_sepConj_intro_left rfl ?_
              have hLibcWr : ([1#8] ++ libcBs.drop 1) = AtomSep.Pure.writeSlice libcBs 0 [1#8] := rfl
              rw [hLibcWr]
              dsimp only [QPost, libc, sysinfo]
              sep_cancel
  refine Reaches.mono_post ?_
    (init_tp_suffix_reaches_v4 pl (ctx ∗ isMainThread)
      (ErrnoOwn ∗ ptsTo td .full (leBytes64 td) ∗ TdRest ∗
       ptsTo (pl.symAddr "__libc") .full libcBs ∗
       ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs)
      QPost envCtx newTp rb rbMid cap (Entails.trans (sepConj_elim_left _ _) hcode)
      hsp hcap hSp32 hCsMid hX0Zero
      hS2 hS3 hS4 hS5 hSvc hWp)
  intro pc'
  refine sepConj_mono_right _ ?_
  refine sepExists_elim fun rb' => ?_
  refine Entails.trans ?_ (sepExists_intro _ rb')
  refine pure_sepConj_elim_left fun ⟨hCs, hRet0⟩ => ?_
  refine pure_sepConj_intro_left hCs ?_
  refine Entails.trans
    (Q := regsOwn rb' ∗ StackBelow rb.sp cap ∗
      (tpidrOwn .discarded newTp ∗ QPost))
    (by sep_perm) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
  refine pure_sepConj_intro_left hRet0 ?_
  dsimp only [QPost, newTp, td]
  exact Entails.refl _

/-- Concrete `init_tpAtom` contract against `set_thread_areaAtom`. -/
theorem init_tp_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (oldTp : BitVec 64) (tdBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hsym_set : pl.symAddr "__set_thread_area" = pl.atomAddr set_thread_areaAtom.id)
    (hven_set : pl.veneerAt init_tpAtom.id 0x18 = none) :
    AbiCallOk onExit (pl.atomAddr init_tpAtom.id)
      (CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl)
      (initTpSpec pl oldTp tdBs libcBs sysinfoDq sysinfoBs) := by
  apply init_tp_ok_of_ctx onExit pl
    (CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl)
    oldTp tdBs libcBs sysinfoDq sysinfoBs
  · exact sepConj_elim_left _ _
  · rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven_set]
    exact AbiCallOk.mono_ctx (sepConj_elim_right _ _) (set_thread_area_sym_ok oldTp hsym_set)

@[fn_spec "__init_tp"]
theorem init_tp_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (oldTp : BitVec 64) (tdBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hsym : pl.symAddr "__init_tp" = pl.atomAddr init_tpAtom.id)
    (hsym_set : pl.symAddr "__set_thread_area" = pl.atomAddr set_thread_areaAtom.id)
    (hven_set : pl.veneerAt init_tpAtom.id 0x18 = none) :
    AbiCallOk onExit (pl.symAddr "__init_tp")
      (CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl)
      (initTpSpec pl oldTp tdBs libcBs sysinfoDq sysinfoBs) := by
  rw [hsym]
  exact init_tp_atom_ok onExit pl oldTp tdBs libcBs sysinfoDq sysinfoBs hsym_set hven_set

end -- public section

end VerifiedLibraries.MuslRust
