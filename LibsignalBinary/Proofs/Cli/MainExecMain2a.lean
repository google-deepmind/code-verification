/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoDefs
public import LibsignalBinary.Proofs.Cli.MainExecDefs
public import LibsignalBinary.Proofs.Cli.MainExecParse1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecParse3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecParse5 -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.MainExecParse2
import LibsignalBinary.Proofs.Cli.MainExecCommit
import LibsignalBinary.Proofs.Cli.MainExecCommit1

/-!
# `libsignal-cli` `main` Shared Exit Epilogues & `ParsedCallPost5c8` (`Cli.MainExecMain2a`)

Proves shared exit epilogues (`+0xb84`, `+0xb74`, `+0xb28`, `+0x660`), `CleanupCallAt660`,
`ParsedCallPost5c8`, and `CliCallOwn` packing (`pack_callOwn_at_78`) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainExecMain2a

open Arm64 ProofLib
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails CodeAtomLoaded MachineRegs StackBelow CalleeSavedPreserved
  Reaches emp ptsTo ptsToU64 ptsToUninit regsOwn pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_mono sepConj_mono_right sepConj_elim_left sepExists_elim sepExists_intro bupd_mono)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Protocol.DefsLayout (speTagBaseWord)
open LibsignalBinary.Proofs.Cli.Base (CliLoadedCtx)
open LibsignalBinary.Proofs.Cli.Coins (CoinsGlobalsOwn CoinsState coinsState_of_install)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressOwn CliCallVal CliCallOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.HrmSpecs (cliAllLoadedCtx_to_hrm)
open LibsignalBinary.Proofs.Cli.IoDefs (RustVecU8Buf readSavedFrame reaches_inspect_regs
  reaches_bupd_focus reaches_extract_pure reaches_dealloc_vec_buf rustVecU8Buf_zero_pure
  readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append)
open LibsignalBinary.Proofs.Cli.ParseAlloc (ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec_frameX16
  freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_runtime_ctx ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.MainExecDefs (MainCalleeDeps MainSimdPreserved mainStackNeed)
open LibsignalBinary.Proofs.Cli.MainExecParse1 (MainCstrBufOwn mainCstrBufOwn_dealloc)
open LibsignalBinary.Proofs.Cli.MainExecParse2 (mainSimdPreserved_step)
open LibsignalBinary.Proofs.Cli.MainExecParse3 (mainStackRem spF_props main_ret_exit_epilogue)
open LibsignalBinary.Proofs.Cli.MainExecParse5 (VecHeapOwn vecHeapOwn_dealloc
  rustVecU8Own_of_vecHeapOwn cliAddressOwn_of_words)
open LibsignalBinary.Proofs.Cli.MainExecCommit (reaches_inspect_any)
open LibsignalBinary.Proofs.Cli.MainExecCommit1 (getLsbD_63_false_of_lt)
open LibsignalBinary.Generated.Cli (mainAtom)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append

/-- Relative path bytes `"coins"` (`5` B) read by `main` before `coins::install`. -/
@[expose] def coinsPathBytes : List (BitVec 8) := [0x63#8, 0x6f#8, 0x69#8, 0x6e#8, 0x73#8]

/-- Maximum plaintext length (`1_000_000` B) accepted by `send` in `main`. -/
@[expose] def MAX_SEND_PLAINTEXT : Nat := 1000000

theorem reaches_perm {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P P' : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc P' post) (hp : P ⊢ P') : Reaches onExit pc P post :=
  Reaches.mono_pre hp h

private theorem mask_hi32_bit : ∀ j : Fin 64, (0xffffffff00000000#64).getLsbD j.val = decide (32 ≤ j.val) := by
  decide

theorem orr_hi32_lo32 (v : BitVec 64) :
    (v &&& 0xffffffff00000000#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; have hm := mask_hi32_bit ⟨i, hi⟩
  dsimp only [BitVec.zeroExtend, BitVec.truncate]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi, hm]
  by_cases h32 : i < 32
  · have hle : ¬ 32 ≤ i := by omega
    simp [h32, hle]
  · have hle : 32 ≤ i := by omega
    simp [h32, hle]

theorem ofNat64_eq_zero {n : Nat} (hlt : n < 2 ^ 64) (h : BitVec.ofNat 64 n = 0#64) : n = 0 := by
  have htn := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at htn
  exact htn

theorem msb_ofNat_false_of_lt {n : Nat} (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 n - 0#64).msb = false := by
  rw [BitVec.sub_zero, BitVec.msb_eq_getLsbD_last]; exact getLsbD_63_false_of_lt hn

theorem ofNat_add_one_ne_zero {cap : Nat} (hc : cap < 2 ^ 63) :
    BitVec.ofNat 64 cap + 1#64 ≠ 0#64 := by
  intro heq; have htn := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at htn; omega

theorem reaches_materialize_u64 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {post : BitVec 64 → SepProp} (addr : BitVec 64)
    (hperm : P ⊢ ptsToUninit addr 8 ∗ Frame)
    (hk : ∀ w : BitVec 64, Reaches onExit pc (ptsTo addr .full (leBytes64 w) ∗ Frame) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm (Reaches.materialize_uninit addr 8 fun bs hbs => ?_)
  let w : BitVec 64 := word64OfBytesLE bs 0
  have hle : leBytes64 w = bs := by
    simpa [List.take_of_length_le (by omega : bs.length ≤ 8)] using
      Carbon.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)
  rw [← hle]; exact hk w

private theorem reaches_dealloc_vecHeap {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {post : BitVec 64 → SepProp} (block : BitVec 64 → Nat → SepProp)
    {cap : Nat} {bufPtr : BitVec 64} {bs : List (BitVec 8)} (hcap : cap ≠ 0)
    (hperm : P ⊢ VecHeapOwn block cap bufPtr bs ∗ Frame)
    (hk : bufPtr ≠ 0#64 → Reaches onExit pc ((ptsToUninit bufPtr cap ∗ block bufPtr cap) ∗ Frame) post) :
    Reaches onExit pc P post := by
  refine reaches_bupd_focus (vecHeapOwn_dealloc block hcap) hperm
    (postTarget := ⌜bufPtr ≠ 0#64 ∧ cap < 2 ^ 63 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
      ((ptsToUninit bufPtr cap ∗ block bufPtr cap) ∗ Frame))
    (by sep_perm) (Reaches.pure_left fun ⟨hnz, _, _⟩ => hk hnz)

private theorem vecHeapOwn_zero_pure (block : BitVec 64 → Nat → SepProp)
    (bufPtr : BitVec 64) (bs : List (BitVec 8)) :
    VecHeapOwn block 0 bufPtr bs ⊢ ⌜bs = [] ∧ bufPtr ≠ 0#64⌝ := by
  unfold VecHeapOwn; simp only [↓reduceIte, Carbon.sepConj_emp]
  exact Carbon.pure_elim fun h => Carbon.pure_intro ⟨List.eq_nil_of_length_eq_zero (by omega), h.2.2.1⟩

theorem rustVecU8Buf_len_le_cap {block : BitVec 64 → Nat → SepProp}
    {cap : Nat} {ptr : BitVec 64} {bs : List (BitVec 8)} :
    RustVecU8Buf block cap ptr bs ⊢ ⌜bs.length ≤ cap⌝ ∗ RustVecU8Buf block cap ptr bs := by
  unfold RustVecU8Buf
  by_cases hc : cap = 0
  · subst hc; simp only [↓reduceIte]
    exact Carbon.pure_elim fun h =>
      pure_sepConj_intro_left (by simp [h.1]) (Carbon.pure_intro h)
  · simp only [hc, ↓reduceIte]; apply pure_sepConj_elim_left; intro hp
    exact pure_sepConj_intro_left hp.1 (pure_sepConj_intro_left hp Entails.rfl)

theorem rustVecU8Buf_leak_persist (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    {cap : Nat} {ptr : BitVec 64} {bs : List (BitVec 8)} (hcap_lt : cap < 2 ^ 63) :
    (CoinsGlobalsOwn pl ptr bs.length ∗ RustVecU8Buf block cap ptr bs) ⊢
      |==> CoinsState pl .discarded ptr bs := by
  unfold RustVecU8Buf
  by_cases hc0 : cap = 0
  · subst hc0; simp only [↓reduceIte]
    rw [Carbon.sepConj_comm]
    refine pure_sepConj_elim_left fun ⟨hbs, _⟩ => ?_; subst hbs
    have hbnd : ptr.toNat + ([] : List (BitVec 8)).length ≤ 2 ^ 64 := by have := ptr.isLt; simp; omega
    refine Entails.trans ?_ (bupd_mono (coinsState_of_install pl .discarded ptr [] (by decide) hbnd))
    simp [Carbon.ptsTo_nil, Carbon.bupd_intro]
  · simp only [hc0, ↓reduceIte]
    refine Entails.trans (Q := ⌜bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
        ptr.toNat + cap ≤ USER_VA_LIMIT ∧ ptr.toNat + cap ≤ 2 ^ 64⌝ ∗
      (CoinsGlobalsOwn pl ptr bs.length ∗
        (ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptr cap)))
      (by sep_perm) (pure_sepConj_elim_left fun ⟨hle, _, _, _, _, hbnd⟩ => ?_)
    refine Entails.trans
      (sepConj_mono Entails.rfl (Entails.trans (sepConj_elim_left _ _) (Carbon.ptsTo_persist ptr .full bs))) ?_
    exact Entails.trans (Carbon.bupd_frame_l _ _)
      (bupd_mono (coinsState_of_install pl .discarded ptr bs (by omega) (by omega)))

/-! ## 1. Shared Exit Epilogues (`+0xb84`, `+0xb74`, `+0xb28`, `+0x660`) & `ParsedCallPost5c8` -/

/-- Executes `mainAtom + 0xb84 .. +0xba4` (`mov w0, w26; add sp, #0x480; ldp ...; ret`). -/
theorem main_ret_at_b84 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv} (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv)
    {rb0 rb : MachineRegs} {exitCode32 : BitVec 32} {pa sa : Nat}
    {rest : SepProp} {postRes : MachineRegs → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : mainStackNeed m rstk ≤ rb0.sp.toNat)
    (hsp : rb.sp = rb0.sp - 1248#64) (h26 : rb.x26.truncate 32 = exitCode32)
    (hsimd : MainSimdPreserved rb0 rb)
    (hpost : ∀ (pa' : Nat) (rb' : MachineRegs),
      pa ≤ pa' → rb'.x0 = exitCode32.zeroExtend 64 → (m.Heap pa' sa ∗ rest) ⊢ postRes rb') :
    Reaches onExit (pl.atomAddr mainAtom.id + 0xb84#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
        ptsToUninit (rb0.sp - 1248#64) 1152 ∗ readSavedFrame rb0 ∗ m.Heap pa sa ∗ rest)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ Carbon.sepExists fun rb' =>
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb0.sp (mainStackNeed m rstk) ∗ postRes rb') := by
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl :=
    Entails.trans (cliAllLoadedCtx_to_hrm deps.loadedCtx) (by unfold CliHrmLoadedCtx CliLoadedCtx; sep_cancel)
  obtain ⟨_, _, _, _, _⟩ := spF_props m rstk hsp0_al hsp0_bnd
  have hsp_sub1152 : (rb0.sp - 96#64) - 1152#64 = rb0.sp - 1248#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have hsp_add1152 : (rb0.sp - 1248#64) + 1152#64 = rb0.sp - 96#64 := by rw [← hsp_sub1152, BitVec.sub_add_cancel]
  have h96_eq : (rb0.sp - 96#64).toNat = rb0.sp.toNat - 96 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 96 ≤ rb0.sp.toNat; dsimp [mainStackNeed] at hsp0_bnd; omega)]
    rfl
  have h96_al : (rb0.sp - 96#64).toNat % 16 = 0 := by rw [h96_eq]; omega
  have hrb_eq : rb = { rb with sp := rb0.sp - 1248#64 } := by cases rb; dsimp only at hsp; subst hsp; rfl
  rw [show regsOwn rb = regsOwn _ from congrArg regsOwn hrb_eq]; clear hrb_eq
  sym_steps 2; rw [hsp_add1152, ← hsp_sub1152]
  refine reaches_inspect_regs fun rbMid hrbMid => ?_
  have hfree1 : (StackBelow ((rb0.sp - 96#64) - 1152#64) (mainStackRem m rstk) ∗
      ptsToUninit ((rb0.sp - 96#64) - 1152#64) 1152) =
      StackBelow (rb0.sp - 96#64) (1152 + mainStackRem m rstk) := by
    rw [Nat.add_comm]; exact Carbon.stackBelow_free_uninit (by rw [h96_eq]; dsimp [mainStackNeed] at hsp0_bnd; omega)
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rbMid ∗ StackBelow (rb0.sp - 96#64) (1152 + mainStackRem m rstk) ∗
      readSavedFrame rb0 ∗ m.Heap pa sa ∗ rest)
    (by rw [← hfree1]; sep_perm) ?_
  rw [hrbMid]; dsimp only [readSavedFrame]; sym_steps 6
  refine reaches_inspect_regs fun rbFin hrbFin => ?_
  have hx0_fin : rbFin.x0 = exitCode32.zeroExtend 64 := by
    rw [hrbFin]; dsimp only; rw [h26]; apply BitVec.eq_of_toNat_eq; simp
  have hframe96_uninit :
      (ptsTo (rb0.sp - 96#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo ((rb0.sp - 96#64) + 16#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
        ptsTo ((rb0.sp - 96#64) + 32#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
        ptsTo ((rb0.sp - 96#64) + 48#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
        ptsTo ((rb0.sp - 96#64) + 64#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
        ptsTo ((rb0.sp - 96#64) + 80#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ⊢
      |==> ptsToUninit (rb0.sp - 96#64) 96 := by
    rw [Carbon.ptsToUninit_add (addr := rb0.sp - 96#64) (m := 16) (n := 80) (by decide),
        Carbon.ptsToUninit_add (addr := (rb0.sp - 96#64) + 16#64) (m := 16) (n := 64) (by decide),
        show ((rb0.sp - 96#64) + 16#64) + 16#64 = (rb0.sp - 96#64) + 32#64 by rw [BitVec.add_assoc]; rfl,
        Carbon.ptsToUninit_add (addr := (rb0.sp - 96#64) + 32#64) (m := 16) (n := 48) (by decide),
        show ((rb0.sp - 96#64) + 32#64) + 16#64 = (rb0.sp - 96#64) + 48#64 by rw [BitVec.add_assoc]; rfl,
        Carbon.ptsToUninit_add (addr := (rb0.sp - 96#64) + 48#64) (m := 16) (n := 32) (by decide),
        show ((rb0.sp - 96#64) + 48#64) + 16#64 = (rb0.sp - 96#64) + 64#64 by rw [BitVec.add_assoc]; rfl,
        Carbon.ptsToUninit_add (addr := (rb0.sp - 96#64) + 64#64) (m := 16) (n := 16) (by decide),
        show ((rb0.sp - 96#64) + 64#64) + 16#64 = (rb0.sp - 96#64) + 80#64 by rw [BitVec.add_assoc]; rfl]
    change _ ⊢ |==> (ptsToUninit _ (leBytes64 rb0.x29 ++ leBytes64 rb0.x30).length ∗
      (ptsToUninit _ (leBytes64 rb0.x28 ++ leBytes64 rb0.x27).length ∗
        (ptsToUninit _ (leBytes64 rb0.x26 ++ leBytes64 rb0.x25).length ∗
          (ptsToUninit _ (leBytes64 rb0.x24 ++ leBytes64 rb0.x23).length ∗
            (ptsToUninit _ (leBytes64 rb0.x22 ++ leBytes64 rb0.x21).length ∗
              ptsToUninit _ (leBytes64 rb0.x20 ++ leBytes64 rb0.x19).length)))))
    sep_frame
  have hfree2 : (StackBelow (rb0.sp - 96#64) (1152 + mainStackRem m rstk) ∗
      ptsToUninit (rb0.sp - 96#64) 96) = StackBelow rb0.sp (mainStackNeed m rstk) := by
    have h := Carbon.stackBelow_free_uninit (sp := rb0.sp) (rem := 1152 + mainStackRem m rstk)
      (frame := 96) (by dsimp [mainStackNeed] at hsp0_bnd; omega)
    rwa [show (1152 + mainStackRem m rstk) + 96 = mainStackNeed m rstk by dsimp [mainStackRem, mainStackNeed]; omega] at h
  refine reaches_bupd_focus hframe96_uninit (by sep_frame; exact Entails.rfl)
    (postTarget := ctx ∗ regsOwn rbFin ∗ StackBelow rb0.sp (mainStackNeed m rstk) ∗ postRes rbFin)
    (Entails.trans (Q := ctx ∗ regsOwn rbFin ∗ StackBelow rb0.sp (mainStackNeed m rstk) ∗ (m.Heap pa sa ∗ rest))
      (by rw [← hfree2]; sep_perm)
      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (hpost pa rbFin (Nat.le_refl pa) hx0_fin))))) ?_
  have ⟨d8, d9, d10, d11, d12, d13, d14, d15⟩ := hsimd
  rw [hrbFin]; sym_ret

/-- Executes `mainAtom + 0xb74 .. +0xba4` when `1 ≤ pairs.length ≤ 2048`. -/
theorem main_ret_at_b74 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv} (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv)
    {rb0 rb : MachineRegs} {cstrBufPtr : BitVec 64} {exitCode32 : BitVec 32}
    {pairs : List (BitVec 64 × List (BitVec 8))} {pa sa : Nat}
    {rest : SepProp} {postRes : MachineRegs → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : mainStackNeed m rstk ≤ rb0.sp.toNat)
    (hne : 1 ≤ pairs.length) (_hn_le : pairs.length ≤ 2048)
    (hsp : rb.sp = rb0.sp - 1248#64) (h19 : rb.x19 = cstrBufPtr)
    (h24 : rb.x24 = BitVec.ofNat 64 pairs.length) (h26 : rb.x26.truncate 32 = exitCode32)
    (hsimd : MainSimdPreserved rb0 rb)
    (hpost : ∀ (pa' : Nat) (rb' : MachineRegs),
      pa ≤ pa' → rb'.x0 = exitCode32.zeroExtend 64 → (m.Heap pa' sa ∗ rest) ⊢ postRes rb') :
    Reaches onExit (pl.atomAddr mainAtom.id + 0xb74#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
        ptsToUninit (rb0.sp - 1248#64) 1152 ∗ readSavedFrame rb0 ∗
        MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa sa ∗ rest)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ Carbon.sepExists fun rb' =>
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb0.sp (mainStackNeed m rstk) ∗ postRes rb') := by
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl :=
    Entails.trans (cliAllLoadedCtx_to_hrm deps.loadedCtx) (by unfold CliHrmLoadedCtx CliLoadedCtx; sep_cancel)
  have hven_b80 := deps.placement.hrm.no_veneers mainAtom.id 0xb80
  obtain ⟨_, hspF_al, _, _, _⟩ := spF_props m rstk hsp0_al hsp0_bnd
  have hne_nil : pairs.isEmpty = false := by cases pairs with | nil => simp at hne | cons _ _ => rfl
  have hrb_eq : rb = { rb with sp := rb0.sp - 1248#64, x19 := cstrBufPtr, x24 := BitVec.ofNat 64 pairs.length } := by
    cases rb; dsimp only at hsp h19 h24 ⊢; subst hsp h19 h24; rfl
  rw [show regsOwn rb = regsOwn _ from congrArg regsOwn hrb_eq]; clear hrb_eq
  refine reaches_bupd_focus (mainCstrBufOwn_dealloc m.Block hne_nil) (by sep_frame; exact Entails.rfl)
    (postTarget := ⌜cstrBufPtr ≠ 0#64⌝ ∗
      (ctx ∗ regsOwn { rb with sp := rb0.sp - 1248#64, x19 := cstrBufPtr, x24 := BitVec.ofNat 64 pairs.length } ∗
        StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗ ptsToUninit (rb0.sp - 1248#64) 1152 ∗
        readSavedFrame rb0 ∗ ptsToUninit cstrBufPtr (16 * pairs.length) ∗
        m.Block cstrBufPtr (16 * pairs.length) ∗ m.Heap pa sa ∗ rest))
    (by sep_perm) (Reaches.pure_left fun hcstr_nz => ?_)
  sym_steps 3
  have hfree_stk : m.freeStackNeed ≤ mainStackRem m rstk := by dsimp [mainStackRem]; omega
  sym_call (dealloc_no_refund_in_runtime_ctx m cstrBufPtr (16 * pairs.length) pa sa
    deps.placement.storesDrop deps.runtimeCtx deps.mallocCtx)
  have hsimd_fr := mainSimdPreserved_step hsimd hcs
  refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbB84 hrbB84 => ?_
  exact reaches_perm (main_ret_at_b84 (rb := rbB84) (exitCode32 := exitCode32) (pa := pa) (sa := sa) (rest := rest)
    deps hsp0_al hsp0_bnd (by rw [hrbB84]) (by rw [hrbB84]; exact hcs.x26_eq.symm ▸ h26)
    (by rw [hrbB84]; exact hsimd_fr) hpost) (by sep_perm)

/-- Executes `mainAtom + 0xb28` (`run` `Err(Rejected)` path): frees `stdinBuf` and returns `1#64`. -/
theorem main_run_err_at_b28 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv} (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv)
    {rb0 rb : MachineRegs} {cstrBufPtr stdinPtr : BitVec 64} {stdinCap pa sa : Nat}
    {stdinBs : List (BitVec 8)} {pairs : List (BitVec 64 × List (BitVec 8))}
    {rest : SepProp} {postRes : MachineRegs → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : mainStackNeed m rstk ≤ rb0.sp.toNat)
    (hne : 1 ≤ pairs.length) (hn_le : pairs.length ≤ 2048) (hcin_lt : stdinCap < 2 ^ 63)
    (hsp : rb.sp = rb0.sp - 1248#64) (h19 : rb.x19 = cstrBufPtr)
    (h24 : rb.x24 = BitVec.ofNat 64 pairs.length) (hsimd : MainSimdPreserved rb0 rb)
    (hpost : ∀ (pa' : Nat) (rb' : MachineRegs),
      pa ≤ pa' → rb'.x0 = 1#64 → (m.Heap pa' sa ∗ rest) ⊢ postRes rb') :
    Reaches onExit (pl.atomAddr mainAtom.id + 0xb28#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
        ptsToUninit (rb0.sp - 1248#64) 56 ∗
        ptsTo ((rb0.sp - 1248#64) + 0x38#64) .full (leBytes64 (BitVec.ofNat 64 stdinCap)) ∗
        ptsToUninit ((rb0.sp - 1248#64) + 0x40#64) 16 ∗
        ptsTo ((rb0.sp - 1248#64) + 0x50#64) .full (leBytes64 stdinPtr) ∗
        ptsToUninit ((rb0.sp - 1248#64) + 0x58#64) 1064 ∗
        readSavedFrame rb0 ∗ RustVecU8Buf m.Block stdinCap stdinPtr stdinBs ∗
        MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa sa ∗ rest)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ Carbon.sepExists fun rb' =>
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb0.sp (mainStackNeed m rstk) ∗ postRes rb') := by
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl :=
    Entails.trans (cliAllLoadedCtx_to_hrm deps.loadedCtx) (by unfold CliHrmLoadedCtx CliLoadedCtx; sep_cancel)
  have hven_b3c := deps.placement.hrm.no_veneers mainAtom.id 0xb3c
  obtain ⟨_, hspF_al, _, _, _⟩ := spF_props m rstk hsp0_al hsp0_bnd
  have hfree_stk : m.freeStackNeed ≤ mainStackRem m rstk := by dsimp [mainStackRem]; omega
  have hb_stk : (ptsToUninit (rb0.sp - 1248#64) 56 ∗
      ptsTo ((rb0.sp - 1248#64) + 0x38#64) .full (leBytes64 (BitVec.ofNat 64 stdinCap)) ∗
      ptsToUninit ((rb0.sp - 1248#64) + 0x40#64) 16 ∗
      ptsTo ((rb0.sp - 1248#64) + 0x50#64) .full (leBytes64 stdinPtr) ∗
      ptsToUninit ((rb0.sp - 1248#64) + 0x58#64) 1064) ⊢ |==> ptsToUninit (rb0.sp - 1248#64) 1152 := by
    let spF := rb0.sp - 1248#64
    rw [Carbon.ptsToUninit_add (addr := spF) (m := 56) (n := 1096) (by decide),
        Carbon.ptsToUninit_add (addr := spF + 0x38#64) (m := 8) (n := 1088) (by decide),
        show (spF + 0x38#64) + 8#64 = spF + 0x40#64 by rw [BitVec.add_assoc]; rfl,
        Carbon.ptsToUninit_add (addr := spF + 0x40#64) (m := 16) (n := 1072) (by decide),
        show (spF + 0x40#64) + 16#64 = spF + 0x50#64 by rw [BitVec.add_assoc]; rfl,
        Carbon.ptsToUninit_add (addr := spF + 0x50#64) (m := 8) (n := 1064) (by decide),
        show (spF + 0x50#64) + 8#64 = spF + 0x58#64 by rw [BitVec.add_assoc]; rfl]
    change _ ⊢ |==> (ptsToUninit spF 56 ∗ (ptsToUninit (spF + 0x38#64) (leBytes64 (BitVec.ofNat 64 stdinCap)).length ∗
      (ptsToUninit (spF + 0x40#64) 16 ∗ (ptsToUninit (spF + 0x50#64) (leBytes64 stdinPtr).length ∗
        ptsToUninit (spF + 0x58#64) 1064))))
    sep_frame
  have hrb_eq : rb = { rb with sp := rb0.sp - 1248#64, x19 := cstrBufPtr, x24 := BitVec.ofNat 64 pairs.length } := by
    cases rb; dsimp only at hsp h19 h24 ⊢; subst hsp h19 h24; rfl
  rw [show regsOwn rb = regsOwn _ from congrArg regsOwn hrb_eq]; clear hrb_eq
  sym_steps 1; sym_branch hbr_in0
  · have hc0 : stdinCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hbr_in0
    subst hc0
    refine reaches_extract_pure (by sep_frame; exact Entails.rfl)
      (rustVecU8Buf_zero_pure m.Block stdinPtr stdinBs) fun _ => ?_
    sym_steps 1; sym_branch hbr_x24
    · refine reaches_bupd_focus hb_stk (by sep_frame; exact Entails.rfl) Entails.rfl ?_
      refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbB74 hrbB74 => ?_
      exact reaches_perm (main_ret_at_b74 (rb := rbB74) (cstrBufPtr := cstrBufPtr) (exitCode32 := 1#32)
        (pa := pa) (sa := sa) (rest := rest) deps hsp0_al hsp0_bnd hne hn_le
        (by rw [hrbB74]) (by rw [hrbB74]) (by rw [hrbB74]) (by rw [hrbB74]; rfl)
        (by rw [hrbB74]; exact hsimd) hpost) (by sep_perm)
    · have hz : BitVec.ofNat 64 pairs.length = 0#64 := by simpa using hbr_x24
      exact absurd (ofNat64_eq_zero (by omega) hz) (by omega)
  · have hc_ne : stdinCap ≠ 0 := fun h0 => by subst h0; simp at hbr_in0
    refine reaches_dealloc_vec_buf hc_ne (by sep_frame; exact Entails.rfl) fun hin_nz => ?_
    sym_steps 3
    sym_call (dealloc_no_refund_in_runtime_ctx m stdinPtr stdinCap pa sa
      deps.placement.storesDrop deps.runtimeCtx deps.mallocCtx)
    have hsm_fr := mainSimdPreserved_step hsimd hcs
    sym_branch hbr_x24
    · refine reaches_bupd_focus hb_stk (by sep_frame; exact Entails.rfl) Entails.rfl ?_
      refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbB74 hrbB74 => ?_
      exact reaches_perm (main_ret_at_b74 (rb := rbB74) (cstrBufPtr := cstrBufPtr) (exitCode32 := 1#32)
        (pa := pa) (sa := sa) (rest := rest) deps hsp0_al hsp0_bnd hne hn_le
        (by rw [hrbB74]) (by rw [hrbB74]) (by rw [hrbB74])
        (by rw [hrbB74]; rfl) (by rw [hrbB74]; exact hsm_fr) hpost) (by sep_perm)
    · have hz : BitVec.ofNat 64 pairs.length = 0#64 := by simpa using hbr_x24
      exact absurd (ofNat64_eq_zero (by omega) hz) (by omega)

@[expose] def CleanupCallAt660 (block : BitVec 64 → Nat → SepProp)
    (spF : BitVec 64) (rb : MachineRegs) : SepProp :=
  (∃ₛ (nameCap bundleCap : Nat) (namePtr bundlePtr : BitVec 64) (peerName bundleBs : List (BitVec 8)),
    ⌜nameCap < 2 ^ 63 ∧ bundleCap < 2 ^ 63 ∧
      rb.x20 = 1#64 ∧ rb.x21 = bundlePtr ∧ rb.x22 = namePtr ∧ rb.x25 = BitVec.ofNat 64 nameCap⌝ ∗
    ptsTo (spF + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 bundleCap)) ∗
    VecHeapOwn block nameCap namePtr peerName ∗ VecHeapOwn block bundleCap bundlePtr bundleBs) ∨ₛ
  (∃ₛ (nameCap : Nat) (namePtr w48 : BitVec 64) (peerName : List (BitVec 8)),
    ⌜nameCap < 2 ^ 63 ∧ (rb.x20 = 2#64 ∨ rb.x20 = 3#64) ∧
      rb.x22 = BitVec.ofNat 64 nameCap ∧ rb.x27 = namePtr⌝ ∗
    ptsTo (spF + 0x48#64) .full (leBytes64 w48) ∗ VecHeapOwn block nameCap namePtr peerName)

private theorem reaches_forget_slot48 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {post : BitVec 64 → SepProp} (spF w48 : BitVec 64)
    (hperm : P ⊢ (ptsToUninit spF 72 ∗ ptsTo (spF + 0x48#64) .full (leBytes64 w48) ∗
      ptsToUninit (spF + 0x50#64) 1072) ∗ Frame)
    (hcont : Reaches onExit pc (ptsToUninit spF 1152 ∗ Frame) post) :
    Reaches onExit pc P post := by
  have hb : (ptsToUninit spF 72 ∗ ptsTo (spF + 0x48#64) .full (leBytes64 w48) ∗
      ptsToUninit (spF + 0x50#64) 1072) ⊢ |==> ptsToUninit spF 1152 := by
    rw [Carbon.ptsToUninit_add (addr := spF) (m := 72) (n := 1080) (by decide),
        Carbon.ptsToUninit_add (addr := spF + 0x48#64) (m := 8) (n := 1072) (by decide),
        show (spF + 0x48#64) + 8#64 = spF + 0x50#64 by rw [BitVec.add_assoc]; rfl]
    change _ ⊢ |==> (ptsToUninit spF 72 ∗ (ptsToUninit (spF + 0x48#64) (leBytes64 w48).length ∗
      ptsToUninit (spF + 0x50#64) 1072))
    sep_frame
  exact reaches_bupd_focus hb hperm Entails.rfl hcont

set_option maxHeartbeats 400000 in
theorem main_cleanup_parsed_at_660 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv} (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv)
    {rb0 rb : MachineRegs} {cstrBufPtr : BitVec 64} {exitCode32 : BitVec 32}
    {pairs : List (BitVec 64 × List (BitVec 8))} {pa sa : Nat}
    {rest : SepProp} {postRes : MachineRegs → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : mainStackNeed m rstk ≤ rb0.sp.toNat)
    (hne : 1 ≤ pairs.length) (hn_le : pairs.length ≤ 2048)
    (hsp : rb.sp = rb0.sp - 1248#64) (h19 : rb.x19 = cstrBufPtr)
    (h24 : rb.x24 = BitVec.ofNat 64 pairs.length) (h26 : rb.x26.truncate 32 = exitCode32)
    (hsimd : MainSimdPreserved rb0 rb)
    (hpost : ∀ (pa' : Nat) (rb' : MachineRegs),
      pa ≤ pa' → rb'.x0 = exitCode32.zeroExtend 64 → (m.Heap pa' sa ∗ rest) ⊢ postRes rb') :
    Reaches onExit (pl.atomAddr mainAtom.id + 0x660#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
        ptsToUninit (rb0.sp - 1248#64) 72 ∗ ptsToUninit ((rb0.sp - 1248#64) + 0x50#64) 1072 ∗
        readSavedFrame rb0 ∗ CleanupCallAt660 m.Block (rb0.sp - 1248#64) rb ∗
        MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa sa ∗ rest)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ Carbon.sepExists fun rb' =>
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb0.sp (mainStackNeed m rstk) ∗ postRes rb') := by
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl :=
    Entails.trans (cliAllLoadedCtx_to_hrm deps.loadedCtx) (by unfold CliHrmLoadedCtx CliLoadedCtx; sep_cancel)
  have hven_af8 := deps.placement.hrm.no_veneers mainAtom.id 0xaf8
  have hven_b1c := deps.placement.hrm.no_veneers mainAtom.id 0xb1c
  obtain ⟨_, hspF_al, _, _, _⟩ := spF_props m rstk hsp0_al hsp0_bnd
  have hfree_stk : m.freeStackNeed ≤ mainStackRem m rstk := by dsimp [mainStackRem]; omega
  refine Reaches.mono_pre
    (P' := CleanupCallAt660 m.Block (rb0.sp - 1248#64) rb ∗
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
        ptsToUninit (rb0.sp - 1248#64) 72 ∗ ptsToUninit ((rb0.sp - 1248#64) + 0x50#64) 1072 ∗
        readSavedFrame rb0 ∗ MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa sa ∗ rest))
    (by sep_perm) ?_
  unfold CleanupCallAt660; rw [Carbon.sepOr_sepConj_left]
  refine Reaches.or_left ?_ ?_
  · sym_open_inv as ⟨nameCap, bundleCap, namePtr, bundlePtr, peerName, bundleBs,
      hnc63, hbc63, hx20, hx21, hx22, hx25⟩
    refine Reaches.mono_pre
      (P' := ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
        ptsToUninit (rb0.sp - 1248#64) 72 ∗ ptsToUninit ((rb0.sp - 1248#64) + 0x50#64) 1072 ∗
        readSavedFrame rb0 ∗ ptsTo ((rb0.sp - 1248#64) + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 bundleCap)) ∗
        VecHeapOwn m.Block nameCap namePtr peerName ∗ VecHeapOwn m.Block bundleCap bundlePtr bundleBs ∗
        MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa sa ∗ rest)
      (by sep_perm) ?_
    have hrb_eq : rb =
        { rb with sp := rb0.sp - 1248#64, x19 := cstrBufPtr, x20 := 1#64,
                  x21 := bundlePtr, x22 := namePtr, x24 := BitVec.ofNat 64 pairs.length, x25 := BitVec.ofNat 64 nameCap } := by
      cases rb; dsimp only at hsp h19 hx20 hx21 hx22 h24 hx25 ⊢; subst hsp h19 hx20 hx21 hx22 h24 hx25; rfl
    rw [show regsOwn rb = regsOwn _ from congrArg regsOwn hrb_eq]; clear hrb_eq
    sym_branch hbr_cbz20; sym_steps 1; sym_branch hbr_eq1
    have hstep_afc : ∀ (rbA : MachineRegs),
        rbA.sp = rb0.sp - 1248#64 → rbA.x19 = cstrBufPtr → rbA.x21 = bundlePtr →
        rbA.x24 = BitVec.ofNat 64 pairs.length → rbA.x26.truncate 32 = exitCode32 →
        MainSimdPreserved rb0 rbA →
        Reaches onExit (pl.atomAddr mainAtom.id + 0xafc#64)
          (ctx ∗ regsOwn rbA ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
            ptsToUninit (rb0.sp - 1248#64) 72 ∗
            ptsTo ((rb0.sp - 1248#64) + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 bundleCap)) ∗
            ptsToUninit ((rb0.sp - 1248#64) + 0x50#64) 1072 ∗
            readSavedFrame rb0 ∗ VecHeapOwn m.Block bundleCap bundlePtr bundleBs ∗
            MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa sa ∗ rest)
          (fun pc' => ⌜pc' = rb0.x30⌝ ∗ Carbon.sepExists fun rb' =>
            ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
              StackBelow rb0.sp (mainStackNeed m rstk) ∗ postRes rb') := by
      intro rbA hspA h19A h21A h24A h26A hsmA
      have heqA : rbA =
          { rbA with sp := rb0.sp - 1248#64, x19 := cstrBufPtr, x21 := bundlePtr, x24 := BitVec.ofNat 64 pairs.length } := by
        cases rbA; dsimp only at hspA h19A h21A h24A ⊢; subst hspA h19A h21A h24A; rfl
      rw [show regsOwn rbA = regsOwn _ from congrArg regsOwn heqA]; clear heqA
      sym_steps 2
      refine reaches_forget_slot48 (rb0.sp - 1248#64) (BitVec.ofNat 64 bundleCap)
        (by sep_frame; exact Entails.rfl) ?_
      sym_branch hbr_bcap
      · have hbc_ne : bundleCap ≠ 0 := fun h0 => by subst h0; simp at hbr_bcap
        refine reaches_dealloc_vecHeap m.Block hbc_ne (by sep_frame; exact Entails.rfl) fun hbun_nz => ?_
        sym_steps 2
        sym_call (dealloc_no_refund_in_runtime_ctx m bundlePtr bundleCap pa sa
          deps.placement.storesDrop deps.runtimeCtx deps.mallocCtx)
        have hsmB := mainSimdPreserved_step hsmA hcs
        sym_branch hbr_x24
        · refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbB74 hrbB74 => ?_
          exact reaches_perm (main_ret_at_b74 (rb := rbB74) (cstrBufPtr := cstrBufPtr) (exitCode32 := exitCode32)
            (pa := pa) (sa := sa) (rest := rest) deps hsp0_al hsp0_bnd hne hn_le
            (by rw [hrbB74]) (by rw [hrbB74]) (by rw [hrbB74])
            (by rw [hrbB74]; exact h26A) (by rw [hrbB74]; exact hsmB) hpost) (by sep_perm)
        · have hz : BitVec.ofNat 64 pairs.length = 0#64 := by simpa using hbr_x24
          exact absurd (ofNat64_eq_zero (by omega) hz) (by omega)
      · have hzb : BitVec.ofNat 64 bundleCap = 0#64 := by simpa using hbr_bcap
        have hbc0 : bundleCap = 0 := ofNat64_eq_zero (by omega) hzb; subst hbc0
        refine reaches_extract_pure (by sep_frame; exact Entails.rfl)
          (vecHeapOwn_zero_pure m.Block bundlePtr bundleBs) fun _ => ?_
        sym_steps 1
        refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbB70 hrbB70 => ?_
        exact reaches_perm (main_ret_exit_epilogue (rb := rbB70) (cstrBufPtr := cstrBufPtr) (exitCode32 := exitCode32)
          (pa := pa) (sa := sa) (rest := rest) deps hsp0_al hsp0_bnd hn_le
          (by rw [hrbB70]) (by rw [hrbB70]) (by rw [hrbB70])
          (by rw [hrbB70]; exact h26A) (by rw [hrbB70]; exact hsmA) hpost) (by sep_perm)
    sym_branch hbr_ncap0
    · have hnc0 : nameCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hbr_ncap0; subst hnc0
      refine reaches_extract_pure (by sep_frame; exact Entails.rfl)
        (vecHeapOwn_zero_pure m.Block namePtr peerName) fun _ => ?_
      refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbA hrbA => ?_
      exact reaches_perm (hstep_afc rbA (by rw [hrbA]) (by rw [hrbA]) (by rw [hrbA]) (by rw [hrbA])
        (by rw [hrbA]; exact h26) (by rw [hrbA]; exact hsimd)) (by sep_perm)
    · have hnc_ne : nameCap ≠ 0 := fun h0 => by subst h0; simp at hbr_ncap0
      refine reaches_dealloc_vecHeap m.Block hnc_ne (by sep_frame; exact Entails.rfl) fun hnm_nz => ?_
      sym_steps 3
      sym_call (dealloc_no_refund_in_runtime_ctx m namePtr nameCap pa sa
        deps.placement.storesDrop deps.runtimeCtx deps.mallocCtx)
      have hsm_fr := mainSimdPreserved_step hsimd hcs
      refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbA hrbA => ?_
      exact reaches_perm (hstep_afc rbA (by rw [hrbA]) (by rw [hrbA]) (by rw [hrbA]) (by rw [hrbA])
        (by rw [hrbA]; exact h26) (by rw [hrbA]; exact hsm_fr)) (by sep_perm)
  · sym_open_inv as ⟨nameCap, namePtr, w48, peerName, hnc63, hx20_sr, hx22, hx27⟩
    refine Reaches.mono_pre
      (P' := ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
        ptsToUninit (rb0.sp - 1248#64) 72 ∗ ptsTo ((rb0.sp - 1248#64) + 0x48#64) .full (leBytes64 w48) ∗
        ptsToUninit ((rb0.sp - 1248#64) + 0x50#64) 1072 ∗
        readSavedFrame rb0 ∗ VecHeapOwn m.Block nameCap namePtr peerName ∗
        MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa sa ∗ rest)
      (by sep_perm) ?_
    refine reaches_forget_slot48 (rb0.sp - 1248#64) w48 (by sep_frame; exact Entails.rfl) ?_
    refine Reaches.mono_pre
      (P' := ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
        ptsToUninit (rb0.sp - 1248#64) 1152 ∗ readSavedFrame rb0 ∗
        VecHeapOwn m.Block nameCap namePtr peerName ∗
        MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa sa ∗ rest)
      (by sep_perm) ?_
    have hb10 : ∀ (rbB : MachineRegs),
        rbB.sp = rb0.sp - 1248#64 → rbB.x1 = BitVec.ofNat 64 nameCap → rbB.x19 = cstrBufPtr →
        rbB.x22 = BitVec.ofNat 64 nameCap → rbB.x24 = BitVec.ofNat 64 pairs.length →
        rbB.x26.truncate 32 = exitCode32 → rbB.x27 = namePtr → MainSimdPreserved rb0 rbB →
        Reaches onExit (pl.atomAddr mainAtom.id + 0xb10#64)
          (ctx ∗ regsOwn rbB ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
            ptsToUninit (rb0.sp - 1248#64) 1152 ∗ readSavedFrame rb0 ∗
            VecHeapOwn m.Block nameCap namePtr peerName ∗
            MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa sa ∗ rest)
          (fun pc' => ⌜pc' = rb0.x30⌝ ∗ Carbon.sepExists fun rb' =>
            ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
              StackBelow rb0.sp (mainStackNeed m rstk) ∗ postRes rb') := by
      intro rbB hsB h1B h19B h22B h24B h26B h27B hsmB
      have heqB : rbB =
          { rbB with sp := rb0.sp - 1248#64, x1 := BitVec.ofNat 64 nameCap,
                     x19 := cstrBufPtr, x22 := BitVec.ofNat 64 nameCap, x24 := BitVec.ofNat 64 pairs.length, x27 := namePtr } := by
        cases rbB; dsimp only at hsB h1B h19B h22B h24B h27B ⊢; subst hsB h1B h19B h22B h24B h27B; rfl
      rw [show regsOwn rbB = regsOwn _ from congrArg regsOwn heqB]; clear heqB
      sym_branch hbr_ncap0
      · have hnc0 : nameCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hbr_ncap0; subst hnc0
        refine reaches_extract_pure (by sep_frame; exact Entails.rfl)
          (vecHeapOwn_zero_pure m.Block namePtr peerName) fun _ => ?_
        refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbB70 hrbB70 => ?_
        exact reaches_perm (main_ret_exit_epilogue (rb := rbB70) (cstrBufPtr := cstrBufPtr) (exitCode32 := exitCode32)
          (pa := pa) (sa := sa) (rest := rest) deps hsp0_al hsp0_bnd hn_le
          (by rw [hrbB70]) (by rw [hrbB70]) (by rw [hrbB70])
          (by rw [hrbB70]; exact h26B) (by rw [hrbB70]; exact hsmB) hpost) (by sep_perm)
      · have hnc_ne : nameCap ≠ 0 := fun h0 => by subst h0; simp at hbr_ncap0
        refine reaches_dealloc_vecHeap m.Block hnc_ne (by sep_frame; exact Entails.rfl) fun hnm_nz => ?_
        sym_steps 2
        sym_call (dealloc_no_refund_in_runtime_ctx m namePtr nameCap pa sa
          deps.placement.storesDrop deps.runtimeCtx deps.mallocCtx)
        have hsm_fr := mainSimdPreserved_step hsmB hcs
        sym_branch hbr_x24
        · refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbB74 hrbB74 => ?_
          exact reaches_perm (main_ret_at_b74 (rb := rbB74) (cstrBufPtr := cstrBufPtr) (exitCode32 := exitCode32)
            (pa := pa) (sa := sa) (rest := rest) deps hsp0_al hsp0_bnd hne hn_le
            (by rw [hrbB74]) (by rw [hrbB74]) (by rw [hrbB74])
            (by rw [hrbB74]; exact h26B) (by rw [hrbB74]; exact hsm_fr) hpost) (by sep_perm)
        · have hz : BitVec.ofNat 64 pairs.length = 0#64 := by simpa using hbr_x24
          exact absurd (ofNat64_eq_zero (by omega) hz) (by omega)
    rcases hx20_sr with hx20 | hx20
    · have heq : rb = { rb with x20 := 2#64, x22 := BitVec.ofNat 64 nameCap } := by
        cases rb; dsimp only at hx20 hx22 ⊢; subst hx20 hx22; rfl
      rw [show regsOwn rb = regsOwn _ from congrArg regsOwn heq]; clear heq
      sym_branch hbr_cbz20; sym_steps 1; sym_branch hbr_eq1; sym_steps 3
      exact reaches_inspect_regs fun rbB hrbB => hb10 rbB (by rw [hrbB]; exact hsp) (by rw [hrbB])
        (by rw [hrbB]; exact h19) (by rw [hrbB]) (by rw [hrbB]; exact h24) (by rw [hrbB]; exact h26)
        (by rw [hrbB]; exact hx27) (by rw [hrbB]; exact hsimd)
    · have heq : rb = { rb with x20 := 3#64, x22 := BitVec.ofNat 64 nameCap } := by
        cases rb; dsimp only at hx20 hx22 ⊢; subst hx20 hx22; rfl
      rw [show regsOwn rb = regsOwn _ from congrArg regsOwn heq]; clear heq
      sym_branch hbr_cbz20; sym_steps 1; sym_branch hbr_eq1; sym_steps 3
      exact reaches_inspect_regs fun rbB hrbB => hb10 rbB (by rw [hrbB]; exact hsp) (by rw [hrbB])
        (by rw [hrbB]; exact h19) (by rw [hrbB]) (by rw [hrbB]; exact h24) (by rw [hrbB]; exact h26)
        (by rw [hrbB]; exact hx27) (by rw [hrbB]; exact hsimd)

/-- Post-`+0x5c8` state of parsed call fields at `(x20, x21, x22, x25, x26)` + `[spF+0x40, +0x48, +0x58]`. -/
@[expose] def ParsedCallPost5c8 (block : BitVec 64 → Nat → SepProp)
    (spF : BitVec 64) (rb : MachineRegs) (call : CliCallVal) : SepProp :=
  match call with
  | .init peerName peerDev bundleBs =>
    ∃ₛ (nameCap bundleCap : Nat) (namePtr bundlePtr devWord : BitVec 64),
      ⌜devWord.truncate 8 = peerDev ∧ nameCap < 2 ^ 63 ∧ bundleCap < 2 ^ 63 ∧
        rb.x20 = 1#64 ∧ rb.x21 = bundlePtr ∧ rb.x22 = BitVec.ofNat 64 peerName.length ∧
        rb.x25 = BitVec.ofNat 64 nameCap ∧ rb.x26 = BitVec.ofNat 64 bundleBs.length⌝ ∗
      ptsTo (spF + 0x40#64) .full (leBytes64 devWord) ∗
      ptsTo (spF + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 bundleCap)) ∗
      ptsTo (spF + 0x58#64) .full (leBytes64 namePtr) ∗
      VecHeapOwn block nameCap namePtr peerName ∗ VecHeapOwn block bundleCap bundlePtr bundleBs
  | .send peerName peerDev =>
    ∃ₛ (nameCap : Nat) (namePtr devWord : BitVec 64),
      ⌜devWord.truncate 8 = peerDev ∧ nameCap < 2 ^ 63 ∧
        rb.x20 = 2#64 ∧ rb.x22 = namePtr ∧ rb.x25 = 0x8000000000000002#64⌝ ∗
      ptsTo (spF + 0x40#64) .full (leBytes64 (BitVec.ofNat 64 peerName.length)) ∗
      ptsTo (spF + 0x48#64) .full (leBytes64 devWord) ∗
      ptsTo (spF + 0x58#64) .full (leBytes64 (BitVec.ofNat 64 nameCap)) ∗
      VecHeapOwn block nameCap namePtr peerName
  | .recv peerName peerDev =>
    ∃ₛ (nameCap : Nat) (namePtr devWord : BitVec 64),
      ⌜devWord.truncate 8 = peerDev ∧ nameCap < 2 ^ 63 ∧
        rb.x20 = 3#64 ∧ rb.x22 = namePtr ∧ rb.x25 = 0x8000000000000003#64⌝ ∗
      ptsTo (spF + 0x40#64) .full (leBytes64 (BitVec.ofNat 64 peerName.length)) ∗
      ptsTo (spF + 0x48#64) .full (leBytes64 devWord) ∗
      ptsTo (spF + 0x58#64) .full (leBytes64 (BitVec.ofNat 64 nameCap)) ∗
      VecHeapOwn block nameCap namePtr peerName
  | .keygen _ _ _ => ⌜False⌝

/-- Heap-only projection of `ParsedCallPost5c8` after exposing stack slots `+0x40, +0x48, +0x58`. -/
@[expose] def CallHeapAt678 (block : BitVec 64 → Nat → SepProp)
    (x21 x22 x25 x26 w40 w48 w58 : BitVec 64) (call : CliCallVal) : SepProp :=
  match call with
  | .init peerName peerDev bundleBs =>
    ∃ₛ (nameCap bundleCap : Nat) (namePtr bundlePtr : BitVec 64),
      ⌜w40.truncate 8 = peerDev ∧ nameCap < 2 ^ 63 ∧ bundleCap < 2 ^ 63 ∧ x21 = bundlePtr ∧
        x22 = BitVec.ofNat 64 peerName.length ∧ x25 = BitVec.ofNat 64 nameCap ∧
        x26 = BitVec.ofNat 64 bundleBs.length ∧ w48 = BitVec.ofNat 64 bundleCap ∧ w58 = namePtr⌝ ∗
      VecHeapOwn block nameCap namePtr peerName ∗ VecHeapOwn block bundleCap bundlePtr bundleBs
  | .send peerName peerDev =>
    ∃ₛ (nameCap : Nat) (namePtr : BitVec 64),
      ⌜w48.truncate 8 = peerDev ∧ nameCap < 2 ^ 63 ∧ x22 = namePtr ∧ x25 = 0x8000000000000002#64 ∧
        w40 = BitVec.ofNat 64 peerName.length ∧ w58 = BitVec.ofNat 64 nameCap⌝ ∗
      VecHeapOwn block nameCap namePtr peerName
  | .recv peerName peerDev =>
    ∃ₛ (nameCap : Nat) (namePtr : BitVec 64),
      ⌜w48.truncate 8 = peerDev ∧ nameCap < 2 ^ 63 ∧ x22 = namePtr ∧ x25 = 0x8000000000000003#64 ∧
        w40 = BitVec.ofNat 64 peerName.length ∧ w58 = BitVec.ofNat 64 nameCap⌝ ∗
      VecHeapOwn block nameCap namePtr peerName
  | .keygen _ _ _ => ⌜False⌝

theorem parsedCallPost5c8_to_678 (block : BitVec 64 → Nat → SepProp)
    (spF : BitVec 64) (rb : MachineRegs) (call : CliCallVal) :
    ParsedCallPost5c8 block spF rb call ⊢
      ∃ₛ (w40 w48 w58 : BitVec 64),
        ptsTo (spF + 0x40#64) .full (leBytes64 w40) ∗ ptsTo (spF + 0x48#64) .full (leBytes64 w48) ∗
        ptsTo (spF + 0x58#64) .full (leBytes64 w58) ∗
        CallHeapAt678 block rb.x21 rb.x22 rb.x25 rb.x26 w40 w48 w58 call := by
  cases call with
  | keygen _ _ _ => unfold ParsedCallPost5c8; exact Carbon.false_elim _
  | init peerName peerDev bundleBs =>
    unfold ParsedCallPost5c8 CallHeapAt678
    apply sepExists_elim; intro nc; apply sepExists_elim; intro bc
    apply sepExists_elim; intro np; apply sepExists_elim; intro bp; apply sepExists_elim; intro dw
    apply pure_sepConj_elim_left; intro ⟨htr, hnc, hbc, _, hx21, hx22, hx25, hx26⟩
    refine Entails.trans ?_ (sepExists_intro _ dw)
    refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 bc))
    refine Entails.trans ?_ (sepExists_intro _ np)
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine Entails.trans ?_ (sepExists_intro _ nc); refine Entails.trans ?_ (sepExists_intro _ bc)
    refine Entails.trans ?_ (sepExists_intro _ np); refine Entails.trans ?_ (sepExists_intro _ bp)
    exact pure_sepConj_intro_left ⟨htr, hnc, hbc, hx21, hx22, hx25, hx26, rfl, rfl⟩ Entails.rfl
  | send peerName peerDev =>
    unfold ParsedCallPost5c8 CallHeapAt678
    apply sepExists_elim; intro nc; apply sepExists_elim; intro np; apply sepExists_elim; intro dw
    apply pure_sepConj_elim_left; intro ⟨htr, hnc, _, hx22, hx25⟩
    refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 peerName.length))
    refine Entails.trans ?_ (sepExists_intro _ dw)
    refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 nc))
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine Entails.trans ?_ (sepExists_intro _ nc); refine Entails.trans ?_ (sepExists_intro _ np)
    exact pure_sepConj_intro_left ⟨htr, hnc, hx22, hx25, rfl, rfl⟩ Entails.rfl
  | recv peerName peerDev =>
    unfold ParsedCallPost5c8 CallHeapAt678
    apply sepExists_elim; intro nc; apply sepExists_elim; intro np; apply sepExists_elim; intro dw
    apply pure_sepConj_elim_left; intro ⟨htr, hnc, _, hx22, hx25⟩
    refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 peerName.length))
    refine Entails.trans ?_ (sepExists_intro _ dw)
    refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 nc))
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine Entails.trans ?_ (sepExists_intro _ nc); refine Entails.trans ?_ (sepExists_intro _ np)
    exact pure_sepConj_intro_left ⟨htr, hnc, hx22, hx25, rfl, rfl⟩ Entails.rfl

private theorem pack_callOwn_sr (block : BitVec 64 → Nat → SepProp) (spF tagOff : BitVec 64)
    (h56 : (spF + 0x78#64).toNat + 56 ≤ 2 ^ 64)
    {nc : Nat} {np x21 x22 x25 x26 w40 w48 w58 : BitVec 64}
    {peerName : List (BitVec 8)} {peerDev : BitVec 8}
    (htr : w48.truncate 8 = peerDev) (hx22 : x22 = np) (hx25 : x25 = speTagBaseWord + tagOff)
    (hw40 : w40 = BitVec.ofNat 64 peerName.length) (hw58 : w58 = BitVec.ofNat 64 nc) :
    (VecHeapOwn block nc np peerName ∗
      ptsToU64 (spF + 0x78#64) .full x25 ∗ ptsToU64 ((spF + 0x78#64) + 8#64) .full w58 ∗
      ptsToU64 (spF + 0x88#64) .full x22 ∗ ptsToU64 ((spF + 0x88#64) + 8#64) .full w40 ∗
      ptsToU64 (spF + 0x98#64) .full w48 ∗ ptsToU64 ((spF + 0x98#64) + 8#64) .full x21 ∗
      ptsToU64 (spF + 0xa8#64) .full x26) ⊢
    ∃ₛ tail16 : List (BitVec 8),
      ⌜(spF + 0x78#64).toNat + 56 ≤ 2 ^ 64 ∧ tail16.length = 16⌝ ∗
      ptsToU64 (spF + 0x78#64) .full (speTagBaseWord + tagOff) ∗
      CliAddressOwn block ((spF + 0x78#64) + 8#64) .full peerName peerDev ∗
      ptsTo ((spF + 0x78#64) + 40#64) .full tail16 := by
  rw [hx22, hx25, hw40, hw58]
  refine Entails.trans ?_ (sepExists_intro _ (leBytes64 x21 ++ leBytes64 x26))
  refine pure_sepConj_intro_left ⟨h56, rfl⟩ ?_
  have hb8 : spF + 0x88#64 = ((spF + 0x78#64) + 8#64) + 8#64 := by simp only [BitVec.add_assoc]; rfl
  have hb16 : (spF + 0x88#64) + 8#64 = ((spF + 0x78#64) + 8#64) + 16#64 := by simp only [BitVec.add_assoc]; rfl
  have hb24 : spF + 0x98#64 = ((spF + 0x78#64) + 8#64) + 24#64 := by simp only [BitVec.add_assoc]; rfl
  have htail : (ptsToU64 ((spF + 0x98#64) + 8#64) .full x21 ∗ ptsToU64 (spF + 0xa8#64) .full x26) =
      ptsTo ((spF + 0x78#64) + 40#64) .full (leBytes64 x21 ++ leBytes64 x26) := by
    have hp := ptsToU64_pair_eq ((spF + 0x78#64) + 40#64) x21 x26
    rw [show (spF + 0x98#64) + 8#64 = (spF + 0x78#64) + 40#64 by simp only [BitVec.add_assoc]; rfl,
        show spF + 0xa8#64 = ((spF + 0x78#64) + 40#64) + 8#64 by simp only [BitVec.add_assoc]; rfl]; exact hp
  rw [hb16, hb8, hb24]
  refine Entails.trans (Q :=
    ptsToU64 (spF + 0x78#64) .full (speTagBaseWord + tagOff) ∗
    (ptsToU64 ((spF + 0x78#64) + 8#64) .full (BitVec.ofNat 64 nc) ∗
      ptsToU64 (((spF + 0x78#64) + 8#64) + 8#64) .full np ∗
      ptsToU64 (((spF + 0x78#64) + 8#64) + 16#64) .full (BitVec.ofNat 64 peerName.length) ∗
      ptsToU64 (((spF + 0x78#64) + 8#64) + 24#64) .full w48 ∗ VecHeapOwn block nc np peerName) ∗
    (ptsToU64 ((spF + 0x98#64) + 8#64) .full x21 ∗ ptsToU64 (spF + 0xa8#64) .full x26)) (by sep_perm) ?_
  have ha32 : ((spF + 0x78#64) + 8#64).toNat + 32 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  rw [htail]; exact sepConj_mono Entails.rfl (sepConj_mono (cliAddressOwn_of_words block ha32 htr) Entails.rfl)

theorem pack_callOwn_at_78 (block : BitVec 64 → Nat → SepProp) (spF : BitVec 64)
    (h56 : (spF + 0x78#64).toNat + 56 ≤ 2 ^ 64)
    (x21 x22 x25 x26 w40 w48 w58 : BitVec 64) (call : CliCallVal) :
    (CallHeapAt678 block x21 x22 x25 x26 w40 w48 w58 call ∗
      ptsTo (spF + 0x78#64) .full (leBytes64 x25 ++ leBytes64 w58) ∗
      ptsTo (spF + 0x88#64) .full (leBytes64 x22 ++ leBytes64 w40) ∗
      ptsTo (spF + 0x98#64) .full (leBytes64 w48 ++ leBytes64 x21) ∗
      ptsTo (spF + 0xa8#64) .full (leBytes64 x26)) ⊢ CliCallOwn block (spF + 0x78#64) .full call := by
  rw [← ptsToU64_pair_eq (spF + 0x78#64), ← ptsToU64_pair_eq (spF + 0x88#64), ← ptsToU64_pair_eq (spF + 0x98#64)]
  change CallHeapAt678 block x21 x22 x25 x26 w40 w48 w58 call ∗
    (ptsToU64 (spF + 0x78#64) .full x25 ∗ ptsToU64 ((spF + 0x78#64) + 8#64) .full w58) ∗
    (ptsToU64 (spF + 0x88#64) .full x22 ∗ ptsToU64 ((spF + 0x88#64) + 8#64) .full w40) ∗
    (ptsToU64 (spF + 0x98#64) .full w48 ∗ ptsToU64 ((spF + 0x98#64) + 8#64) .full x21) ∗
    ptsToU64 (spF + 0xa8#64) .full x26 ⊢ _
  cases call with
  | keygen _ _ _ => unfold CallHeapAt678; exact pure_sepConj_elim_left False.elim
  | init peerName peerDev bundleBs =>
    unfold CallHeapAt678 CliCallOwn
    rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro nc
    rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro bc
    rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro np
    rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro bp
    simp only [Carbon.sepConj_assoc]
    apply pure_sepConj_elim_left; intro ⟨htr, _, _, hx21, hx22, hx25, hx26, hw48, hw58⟩
    rw [hx21, hx22, hx25, hx26, hw48, hw58]
    refine pure_sepConj_intro_left h56 ?_
    rw [show (spF + 0x88#64) + 8#64 = (spF + 0x78#64) + 24#64 by simp only [BitVec.add_assoc]; rfl,
        show spF + 0x88#64 = (spF + 0x78#64) + 16#64 by rw [BitVec.add_assoc]; rfl,
        show spF + 0x98#64 = (spF + 0x78#64) + 32#64 by rw [BitVec.add_assoc]; rfl,
        show spF + 0xa8#64 = ((spF + 0x78#64) + 32#64) + 16#64 by simp only [BitVec.add_assoc]; rfl]
    refine Entails.trans (Q :=
      (ptsToU64 (spF + 0x78#64) .full (BitVec.ofNat 64 nc) ∗
        ptsToU64 ((spF + 0x78#64) + 8#64) .full np ∗
        ptsToU64 ((spF + 0x78#64) + 16#64) .full (BitVec.ofNat 64 peerName.length) ∗
        ptsToU64 ((spF + 0x78#64) + 24#64) .full w40 ∗ VecHeapOwn block nc np peerName) ∗
      (ptsToU64 ((spF + 0x78#64) + 32#64) .full (BitVec.ofNat 64 bc) ∗
        ptsToU64 (((spF + 0x78#64) + 32#64) + 8#64) .full bp ∗
        ptsToU64 (((spF + 0x78#64) + 32#64) + 16#64) .full (BitVec.ofNat 64 bundleBs.length) ∗
        VecHeapOwn block bc bp bundleBs)) (by sep_perm) ?_
    have hv24 : ((spF + 0x78#64) + 32#64).toNat + 24 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, show (32#64 : BitVec 64).toNat = 32 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
    exact sepConj_mono (cliAddressOwn_of_words block (by omega) htr) (rustVecU8Own_of_vecHeapOwn block hv24)
  | send peerName peerDev =>
    unfold CallHeapAt678 CliCallOwn
    rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro nc
    rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro np
    simp only [Carbon.sepConj_assoc]
    exact pure_sepConj_elim_left fun ⟨htr, _, hx22, hx25, hw40, hw58⟩ =>
      pack_callOwn_sr block spF 2#64 h56 htr hx22 hx25 hw40 hw58
  | recv peerName peerDev =>
    unfold CallHeapAt678 CliCallOwn
    rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro nc
    rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro np
    simp only [Carbon.sepConj_assoc]
    exact pure_sepConj_elim_left fun ⟨htr, _, hx22, hx25, hw40, hw58⟩ =>
      pack_callOwn_sr block spF 3#64 h56 htr hx22 hx25 hw40 hw58

end LibsignalBinary.Proofs.Cli.MainExecMain2a
