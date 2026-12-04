/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDropSpe -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDropRec -- proof-setup: allow-public-import
import GeneratedLean.CliAtoms

/-!
# `libsignal_cli` `SessionFiles`, `IdentityFiles`, & `Stores` `drop_glue` (`Cli.StoresDrop`)

Proves `0-sorry` `AbiCallOk` contracts for `drop_glue<SessionFiles>` (`37i`),
`drop_glue<IdentityFiles>` (`62i`), and `drop_glue<Stores>` (`115i`), and re-exports all
`Cli.StoresDrop{1,Spe,Rec}` contracts for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.StoresDrop

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk MachineRegs CalleeSavedPreserved StackBelow SepProp SepPersistent Entails
  Reaches ReachesAt regsOwn emp ptsToU64 ptsToUninit emp_sepConj pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  DirEntrySliceOwn DirOwn IdentityFilesOwn StoresState StoresOwn
  CliStoresDropPlacement CliStoresDropLoadedCtx
  cliDropGlueSessionFilesAtom cliDropGlueIdentityFilesAtom cliDropGlueStoresAtom
  dealloc_no_refund_in_runtime_ctx reaches_bind_framed reaches_finish_tail_dealloc
  reaches_merge_uninit reaches_forget_vecHdr24 reaches_forget_pair16 reaches_forget_vec_data
  ofNat64_eq_zero_iff ofNat64_eq_one_iff ofNat64_sub_one CsAboveX22
)
open LibsignalBinary.Generated.Cli (
  lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom
  lanon_003f00a79e91920624d59726495b7b90_53Atom
  cst8Atom
)

local macro "prove_cs" : tactic => `(tactic|
  (try dsimp only [CsAboveX22] at *
   repeat cases ‹CalleeSavedPreserved _ _›
   try dsimp only at *
   refine { x19_eq := ?_, x20_eq := ?_, x21_eq := ?_, x22_eq := ?_, x23_eq := ?_,
            x24_eq := ?_, x25_eq := ?_, x26_eq := ?_, x27_eq := ?_, x28_eq := ?_,
            x29_eq := ?_, sp_eq := ?_, d8_eq := ?_, d9_eq := ?_, d10_eq := ?_,
            d11_eq := ?_, d12_eq := ?_, d13_eq := ?_, d14_eq := ?_, d15_eq := ?_ } <;>
   first
   | rfl
   | assumption
   | exact Eq.trans ‹_› ‹_›
   | exact Eq.trans ‹_› (Eq.trans ‹_› ‹_›)
   | exact Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› ‹_›))
   | exact Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› ‹_›)))
   | simp))

local macro "unpack_cs" h:ident : tactic => `(tactic|
  (dsimp only [CsAboveX22] at $h:ident;
   rcases $h:ident with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩))

set_option hygiene false in
local macro "drop_vec_cbz_step" atom:ident callOff:num nextOff:num vecPtr:term : tactic => `(tactic| {
  try sym_steps
  sym_branch hcbz
  · have hc0 : cap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz
    subst hc0; simp only [↓reduceIte]
    refine reaches_forget_vecHdr24 $vecPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
  · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcbz
    simp only [hc_ne, ↓reduceIte]
    refine reaches_forget_vec_data bufPtr cap _ (by omega) (by omega) (by sep_frame; exact Entails.rfl) ?_
    have hven := hpl.no_veneers (Carbon.ObjLink.CodeAtom.id $atom) $callOff
    sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufPtr cap pa sa hpl hrt hm)
    try sym_steps to $nextOff
    refine reaches_forget_vecHdr24 $vecPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs })

set_option hygiene false in
local macro "seq_vec_cbz" "(" atom:ident "," callOff:num "," off2:num "," spE:term "," stCap:term "," vecPtr:term "," bs:term "," inv:term ")" : tactic => `(tactic|
  refine reaches_bind_framed (nextPc := pl.atomAddr (Carbon.ObjLink.CodeAtom.id $atom) + BitVec.ofNat 64 $off2)
    (A := ctx ∗ regsOwn _ ∗ StackBelow $spE $stCap ∗ RustVecU8Own m.Block $vecPtr .full $bs ∗ m.Heap pa sa)
    (Q := ∃ₛ r : MachineRegs, ⌜$inv r⌝ ∗ regsOwn r ∗ StackBelow $spE $stCap ∗ ptsToUninit $vecPtr 24 ∗ m.Heap pa sa)
    (by sep_frame; exact Entails.rfl)
    (by unfold ReachesAt; sym_open_inv [RustVecU8Own]; drop_vec_cbz_step $atom $callOff $off2 $vecPtr)
    ?_)

private theorem forget_dir_hdr40 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (dirPtr w0 w1 w2 w3 w4 : BitVec 64) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToU64 dirPtr .full w0 ∗ ptsToU64 (dirPtr + 8#64) .full w1 ∗
      ptsToU64 (dirPtr + 16#64) .full w2 ∗ ptsToU64 (dirPtr + 24#64) .full w3 ∗
      ptsToU64 (dirPtr + 32#64) .full w4) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit dirPtr 40 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  refine reaches_forget_vecHdr24 dirPtr w0 w1 w2 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_pair16 (dirPtr + 24#64) w3 w4
    (by rw [show (dirPtr + 24#64) + 8#64 = dirPtr + 32#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  exact reaches_merge_uninit dirPtr 24 16 (by decide) (by sep_frame) hk

/-! ## 1. Reusable `DirEntrySliceOwn` Element & Loop Generator -/

set_option hygiene false in
local macro "def_dir_loop" elemThm:ident loopThm:ident atom:ident
    loopBackOff:num loopBodyOff:num kCallOff:num kNextOff:num vCallOff:num loopExitOff:num : command => `(
  private theorem $elemThm {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
      {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pa sa remStack : Nat)
      (hpl : CliStoresDropPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded $atom pl)
      (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hle_free : m.freeStackNeed ≤ remStack)
      (spFrame : BitVec 64) (rb0 : MachineRegs) (hsp_al : spFrame.toNat % 16 = 0)
      (x19v x20v x21v elemPtr : BitVec 64) (kv : List (BitVec 8) × List (BitVec 8)) (rb : MachineRegs)
      (hsp : rb.sp = spFrame) (hx19 : rb.x19 = x19v) (hx20 : rb.x20 = x20v)
      (hx21 : rb.x21 = x21v) (hx22 : rb.x22 = elemPtr + 32#64) (hcs0 : CsAboveX22 rb0 rb) :
      ReachesAt onExit (pl.atomAddr (Carbon.ObjLink.CodeAtom.id $atom) + BitVec.ofNat 64 $loopBodyOff)
        (pl.atomAddr (Carbon.ObjLink.CodeAtom.id $atom) + BitVec.ofNat 64 $loopBackOff)
        (ctx ∗ regsOwn rb ∗ StackBelow spFrame remStack ∗
          RustVecU8Own m.Block elemPtr .full kv.1 ∗
          RustVecU8Own m.Block (elemPtr + 24#64) .full kv.2 ∗ m.Heap pa sa)
        (∃ₛ rb' : MachineRegs,
          ⌜rb'.sp = spFrame ∧ rb'.x19 = x19v ∧ rb'.x20 = x20v ∧ rb'.x21 = x21v ∧
            rb'.x22 = elemPtr + 32#64 ∧ CsAboveX22 rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow spFrame remStack ∗ ptsToUninit elemPtr 48 ∗ m.Heap pa sa) := by
    unfold ReachesAt
    have hr0 : rb = { rb with sp := spFrame, x19 := x19v, x20 := x20v, x21 := x21v, x22 := elemPtr + 32#64 } := by
      cases rb; subst hsp hx19 hx20 hx21 hx22; rfl
    rw [hr0]
    seq_vec_cbz ($atom, $kCallOff, $kNextOff, spFrame, remStack, elemPtr, kv.1,
      fun r => r.sp = spFrame ∧ r.x19 = x19v ∧ r.x20 = x20v ∧ r.x21 = x21v ∧ r.x22 = elemPtr + 32#64 ∧ CsAboveX22 rb0 r)
    sym_open_inv as ⟨rb1, hsp1, hx19_1, hx20_1, hx21_1, hx22_1, hcs1⟩
    have hr1 : rb1 = { rb1 with sp := spFrame, x19 := x19v, x20 := x20v, x21 := x21v, x22 := elemPtr + 32#64 } := by
      cases rb1; subst hsp1 hx19_1 hx20_1 hx21_1 hx22_1; rfl
    rw [hr1]
    seq_vec_cbz ($atom, $vCallOff, $loopBackOff, spFrame, remStack, elemPtr + 24#64, kv.2,
      fun r => r.sp = spFrame ∧ r.x19 = x19v ∧ r.x20 = x20v ∧ r.x21 = x21v ∧ r.x22 = elemPtr + 32#64 ∧ CsAboveX22 rb0 r)
    sym_open_inv as ⟨rb2, hsp2, hx19_2, hx20_2, hx21_2, hx22_2, hcs2⟩
    refine reaches_merge_uninit elemPtr 24 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
    sym_pack_post [rb2]

  private theorem $loopThm {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
      {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pa sa remStack : Nat)
      (hpl : CliStoresDropPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded $atom pl)
      (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hle_free : m.freeStackNeed ≤ remStack)
      (spFrame : BitVec 64) (rb0 : MachineRegs) (hsp_al : spFrame.toNat % 16 = 0) (x19v x20v : BitVec 64) :
      ∀ (kv : List (BitVec 8) × List (BitVec 8)) (rest : List (List (BitVec 8) × List (BitVec 8)))
        (elemPtr : BitVec 64) (rb : MachineRegs),
        (kv :: rest).length < 2 ^ 63 → elemPtr.toNat + 48 * (kv :: rest).length ≤ 2 ^ 64 →
        rb.sp = spFrame → rb.x19 = x19v → rb.x20 = x20v →
        rb.x21 = BitVec.ofNat 64 (kv :: rest).length → rb.x22 = elemPtr + 32#64 → CsAboveX22 rb0 rb →
        ReachesAt onExit (pl.atomAddr (Carbon.ObjLink.CodeAtom.id $atom) + BitVec.ofNat 64 $loopBodyOff)
          (pl.atomAddr (Carbon.ObjLink.CodeAtom.id $atom) + BitVec.ofNat 64 $loopExitOff)
          (ctx ∗ regsOwn rb ∗ StackBelow spFrame remStack ∗
            DirEntrySliceOwn m.Block elemPtr .full (kv :: rest) ∗ m.Heap pa sa)
          (∃ₛ rb' : MachineRegs,
            ⌜rb'.sp = spFrame ∧ rb'.x19 = x19v ∧ rb'.x20 = x20v ∧ CsAboveX22 rb0 rb'⌝ ∗
            regsOwn rb' ∗ StackBelow spFrame remStack ∗
            ptsToUninit elemPtr (48 * (kv :: rest).length) ∗ m.Heap pa sa)
    | kv, rest, elemPtr, rb, hlen, hbnd, hsp, hx19, hx20, hx21, hx22, hcs0 => by
      unfold ReachesAt; dsimp only [DirEntrySliceOwn]
      have hone := $elemThm m pa sa remStack hpl hcode hrt hm hle_free spFrame rb0 hsp_al x19v x20v
        (BitVec.ofNat 64 (kv :: rest).length) elemPtr kv rb hsp hx19 hx20 hx21 hx22 hcs0
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hone ?_
      sym_open_inv as ⟨rb1, hsp1, hx19_1, hx20_1, hx21_1, hx22_1, hcs1⟩
      have hr1 : rb1 = { rb1 with sp := spFrame, x19 := x19v, x20 := x20v, x21 := BitVec.ofNat 64 (kv :: rest).length, x22 := elemPtr + 32#64 } := by
        cases rb1; subst hsp1 hx19_1 hx20_1 hx21_1 hx22_1; rfl
      rw [hr1]; cases rest with
      | nil =>
        simp only [List.length_singleton, DirEntrySliceOwn, Nat.mul_one]
        sym_steps to $loopExitOff; sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
      | cons kv2 rest2 =>
        have hstepOff : $loopBackOff + 8 = $loopBodyOff - 4 := by decide
        sym_steps; sym_branch hbeq
        · exfalso; simp only [List.length_cons] at hlen hbeq
          have := (ofNat64_eq_one_iff (by omega)).mp hbeq; omega
        · have hsub := ofNat64_sub_one (n := (kv :: kv2 :: rest2).length) (by simp) hlen
          have hbnd' : (elemPtr + 48#64).toNat + 48 * (kv2 :: rest2).length ≤ 2 ^ 64 := by
            rw [BitVec.toNat_add, show (48#64 : BitVec 64).toNat = 48 from rfl,
              Nat.mod_eq_of_lt (by simp only [List.length_cons] at hbnd; omega)]
            simp only [List.length_cons] at hbnd ⊢; omega
          sym_bind_regs rbNext
          have hih := $loopThm m pa sa remStack hpl hcode hrt hm hle_free spFrame rb0 hsp_al x19v x20v
            kv2 rest2 (elemPtr + 48#64) rbNext
            (by simp only [List.length_cons] at hlen ⊢; omega) hbnd' rfl rfl rfl
            (by simpa [List.length_cons] using hsub) (by dsimp [rbNext]; bv_omega) (by prove_cs)
          refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hih ?_
          sym_open_inv as ⟨rb', hsp', hx19', hx20', hcs'⟩
          refine reaches_merge_uninit elemPtr 48 (48 * (kv2 :: rest2).length)
            (by simp only [List.length_cons] at hbnd ⊢; omega) (by sep_frame; exact Entails.rfl) ?_
          rw [show 48 + 48 * (kv2 :: rest2).length = 48 * (kv :: kv2 :: rest2).length by
            simp only [List.length_cons]; omega]
          sym_pack_post [rb']
)

/-! ## 2. `drop_glue<SessionFiles>` (`cliDropGlueSessionFilesAtom`, `37i`, `40` B) -/

def_dir_loop drop_sf_elem drop_sf_loop cliDropGlueSessionFilesAtom 0x24 0x30 0x40 0x44 0x54 0x5c

@[expose] def dropGlueSessionFilesSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr pathPtr : BitVec 64) (pathLen : Nat)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 48 + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr⌝ ∗ DirOwn block selfPtr pathPtr pathLen .full changed ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit selfPtr 40 ∗ heap physAvail slotsAvail

theorem dropGlueSessionFilesSpec_frameX16 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr pathPtr : BitVec 64) (pathLen : Nat)
    (ch : List (List (BitVec 8) × List (BitVec 8))) (pa sa fn : Nat) :
    (dropGlueSessionFilesSpec heap block selfPtr pathPtr pathLen ch pa sa fn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem dropGlueSessionFilesSpec_frameX30 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr pathPtr : BitVec 64) (pathLen : Nat)
    (ch : List (List (BitVec 8) × List (BitVec 8))) (pa sa fn : Nat) :
    (dropGlueSessionFilesSpec heap block selfPtr pathPtr pathLen ch pa sa fn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem cli_drop_glue_session_files_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfPtr pathPtr : BitVec 64) (pathLen : Nat)
    (changed : List (List (BitVec 8) × List (BitVec 8))) (physAvail slotsAvail : Nat)
    (hpl : CliStoresDropPlacement pl) (hctx : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliDropGlueSessionFilesAtom.id) ctx
      (dropGlueSessionFilesSpec m.Heap m.Block selfPtr pathPtr pathLen changed
        physAvail slotsAvail m.freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliDropGlueSessionFilesAtom pl :=
    Entails.trans hctx (by unfold CliStoresDropLoadedCtx; sep_cancel)
  have hven80 := hpl.no_veneers cliDropGlueSessionFilesAtom.id 0x80
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueSessionFilesSpec]
  sym_open_inv [DirOwn]; subst ‹rb0.x0 = selfPtr›; sym_stack_alloc 48
  have hsp_al : (rb0.sp - 48#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 48 ≤ rb0.sp.toNat; omega)]
    change (rb0.sp.toNat - 48) % 16 = 0; omega
  sym_steps to 0x10; sym_bind_regs rbInit
  have hs_body : ReachesAt onExit (pl.atomAddr cliDropGlueSessionFilesAtom.id + 0x10#64)
      (pl.atomAddr cliDropGlueSessionFilesAtom.id + 0x5c#64)
      (ctx ∗ regsOwn rbInit ∗ StackBelow (rb0.sp - 48#64) m.freeStackNeed ∗
        ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (rb0.x0 + 8#64) .full bufPtr ∗
        ptsToU64 (rb0.x0 + 16#64) .full (BitVec.ofNat 64 changed.length) ∗
        (if cap = 0 then emp else DirEntrySliceOwn m.Block bufPtr .full changed ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * changed.length)) (48 * (cap - changed.length)) ∗
          m.Block bufPtr (48 * cap)) ∗ m.Heap physAvail slotsAvail)
      (∃ₛ rb' : MachineRegs, ⌜rb'.sp = rb0.sp - 48#64 ∧ rb'.x19 = bufPtr ∧ rb'.x20 = rb0.x0 ∧ CsAboveX22 rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow (rb0.sp - 48#64) m.freeStackNeed ∗
        ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (rb0.x0 + 8#64) .full bufPtr ∗
        ptsToU64 (rb0.x0 + 16#64) .full (BitVec.ofNat 64 changed.length) ∗
        (if cap = 0 then emp else ptsToUninit bufPtr (48 * cap) ∗ m.Block bufPtr (48 * cap)) ∗
        m.Heap physAvail slotsAvail) := by
    unfold ReachesAt; cases changed with
    | nil =>
      simp only [List.length_nil, DirEntrySliceOwn, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, emp_sepConj]
      sym_steps to 0x5c; sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
    | cons kv rest =>
      have hc_ne : cap ≠ 0 := by simp only [List.length_cons] at ‹(kv :: rest).length ≤ cap›; omega
      simp only [hc_ne, ↓reduceIte]; sym_steps to 0x18; sym_branch hcbz
      · exfalso; simp only [List.length_cons] at *; have := (ofNat64_eq_zero_iff (by omega)).mp hcbz; omega
      · sym_steps to 0x30; sym_bind_regs rbEntry
        have hloop := drop_sf_loop m physAvail slotsAvail m.freeStackNeed hpl hcode hrt hm (Nat.le_refl _)
          (rb0.sp - 48#64) rb0 hsp_al bufPtr rb0.x0 kv rest bufPtr rbEntry
          (by omega) (by omega) rfl rfl rfl rfl rfl (by prove_cs)
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hloop ?_
        sym_open_inv as ⟨rb', hsp', hx19', hx20', hcs'⟩
        refine reaches_merge_uninit bufPtr (48 * (kv :: rest).length) (48 * (cap - (kv :: rest).length))
          (by omega) (by sep_frame; exact Entails.rfl) ?_
        rw [show 48 * (kv :: rest).length + 48 * (cap - (kv :: rest).length) = 48 * cap by
          rw [← Nat.mul_add, Nat.add_sub_of_le ‹(kv :: rest).length ≤ cap›]]
        sym_pack_post [rb']
  refine reaches_bind_framed (by simp only [↓reduceIte]; sep_frame; exact Entails.rfl) hs_body ?_
  sym_open_inv as ⟨rb', hsp', hx19', hx20', hcs'⟩
  have hr' : rb' = { rb' with sp := rb0.sp - 48#64, x19 := bufPtr, x20 := rb0.x0 } := by
    cases rb'; subst hsp' hx19' hx20'; rfl
  rw [hr']; sym_steps to 0x60; sym_branch hcap0
  · have hc0 : cap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcap0
    subst hc0; simp only [↓reduceIte]; sym_steps; sym_stack_free
    refine forget_dir_hdr40 rb0.x0 _ _ _ _ _ (by sep_frame; exact Entails.rfl) ?_
    unpack_cs hcs'; sym_ret
  · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcap0
    simp only [hc_ne, ↓reduceIte]; sym_steps to 0x80; sym_stack_free
    refine forget_dir_hdr40 rb0.x0 _ _ _ _ _ (by sep_frame; exact Entails.rfl) ?_
    sym_step; sym_bind_regs rbTail
    exact reaches_finish_tail_dealloc m rb0 rbTail bufPtr (48 * cap) physAvail slotsAvail
      (48 + m.freeStackNeed) hpl hrt hm hsp0 (by omega) rfl (by prove_cs) ⟨‹bufPtr ≠ 0#64›, rfl⟩ (by sep_frame)

/-! ## 3. Reusable Inline `Dir` Block Helpers (`x19 = basePtr`, `x20 = bufPtr`) -/

set_option hygiene false in
local macro "def_inline_dir_non_tail" blockThm:ident elemThm:ident loopThm:ident atom:ident
    dirByteOff:num startOff:num cbzLenOff:num loopBackOff:num loopBodyOff:num
    kCallOff:num kNextOff:num vCallOff:num loopExitOff:num cbzCapOff:num bufCallOff:num doneOff:num : command => `(
  def_dir_loop $elemThm $loopThm $atom $loopBackOff $loopBodyOff $kCallOff $kNextOff $vCallOff $loopExitOff

  private theorem $blockThm {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
      {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pa sa remStack : Nat)
      (hpl : CliStoresDropPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded $atom pl)
      (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hle_free : m.freeStackNeed ≤ remStack)
      (spFrame basePtr pathPtr : BitVec 64) (pathLen : Nat)
      (changed : List (List (BitVec 8) × List (BitVec 8))) (rb0 rb : MachineRegs)
      (hsp_al : spFrame.toNat % 16 = 0)
      (hsp : rb.sp = spFrame) (hx19 : rb.x19 = basePtr) (hcs0 : CsAboveX22 rb0 rb) :
      ReachesAt onExit (pl.atomAddr (Carbon.ObjLink.CodeAtom.id $atom) + BitVec.ofNat 64 $startOff)
        (pl.atomAddr (Carbon.ObjLink.CodeAtom.id $atom) + BitVec.ofNat 64 $doneOff)
        (ctx ∗ regsOwn rb ∗ StackBelow spFrame remStack ∗
          DirOwn m.Block (basePtr + BitVec.ofNat 64 $dirByteOff) pathPtr pathLen .full changed ∗
          m.Heap pa sa)
        (∃ₛ rb' : MachineRegs, ⌜rb'.sp = spFrame ∧ rb'.x19 = basePtr ∧ CsAboveX22 rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow spFrame remStack ∗
          ptsToUninit (basePtr + BitVec.ofNat 64 $dirByteOff) 40 ∗ m.Heap pa sa) := by
    unfold ReachesAt; sym_open_inv [DirOwn]
    let dirPtr := basePtr + BitVec.ofNat 64 $dirByteOff
    have hr0 : rb = { rb with sp := spFrame, x19 := basePtr } := by cases rb; subst hsp hx19; rfl
    rw [hr0]
    have hvenBuf := hpl.no_veneers (Carbon.ObjLink.CodeAtom.id $atom) $bufCallOff
    have hs_loop : ReachesAt onExit (pl.atomAddr (Carbon.ObjLink.CodeAtom.id $atom) + BitVec.ofNat 64 $startOff)
        (pl.atomAddr (Carbon.ObjLink.CodeAtom.id $atom) + BitVec.ofNat 64 $loopExitOff)
        (ctx ∗ regsOwn { rb with sp := spFrame, x19 := basePtr } ∗ StackBelow spFrame remStack ∗
          ptsToU64 dirPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (dirPtr + 8#64) .full bufPtr ∗
          ptsToU64 (dirPtr + 16#64) .full (BitVec.ofNat 64 changed.length) ∗
          (if cap = 0 then emp else DirEntrySliceOwn m.Block bufPtr .full changed ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * changed.length)) (48 * (cap - changed.length)) ∗
            m.Block bufPtr (48 * cap)) ∗ m.Heap pa sa)
        (∃ₛ r : MachineRegs, ⌜r.sp = spFrame ∧ r.x19 = basePtr ∧ r.x20 = bufPtr ∧ CsAboveX22 rb0 r⌝ ∗
          regsOwn r ∗ StackBelow spFrame remStack ∗
          ptsToU64 dirPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (dirPtr + 8#64) .full bufPtr ∗
          ptsToU64 (dirPtr + 16#64) .full (BitVec.ofNat 64 changed.length) ∗
          (if cap = 0 then emp else ptsToUninit bufPtr (48 * cap) ∗ m.Block bufPtr (48 * cap)) ∗
          m.Heap pa sa) := by
      unfold ReachesAt; dsimp only [dirPtr]
      have had8 : (basePtr + BitVec.ofNat 64 $dirByteOff) + 8#64 = basePtr + BitVec.ofNat 64 ($dirByteOff + 8) := by bv_omega
      have had16 : (basePtr + BitVec.ofNat 64 $dirByteOff) + 16#64 = basePtr + BitVec.ofNat 64 ($dirByteOff + 16) := by bv_omega
      rw [had8, had16]
      cases changed with
      | nil =>
        simp only [List.length_nil, DirEntrySliceOwn, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, emp_sepConj]
        sym_steps to $loopExitOff
        rw [← had8, ← had16]
        sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
      | cons kv rest =>
        have hc_ne : cap ≠ 0 := by simp only [List.length_cons] at ‹(kv :: rest).length ≤ cap›; omega
        simp only [hc_ne, ↓reduceIte]; sym_steps to $cbzLenOff; sym_branch hcbz
        · exfalso; simp only [List.length_cons] at *; have := (ofNat64_eq_zero_iff (by omega)).mp hcbz; omega
        · sym_steps to $loopBodyOff; sym_bind_regs rbEntry
          have hloop := $loopThm m pa sa remStack hpl hcode hrt hm hle_free spFrame rb0 hsp_al
            basePtr bufPtr kv rest bufPtr rbEntry (by omega) (by omega) rfl rfl rfl rfl rfl (by prove_cs)
          refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hloop ?_
          sym_open_inv as ⟨rb', hsp', hx19', hx20', hcs'⟩
          refine reaches_merge_uninit bufPtr (48 * (kv :: rest).length) (48 * (cap - (kv :: rest).length))
            (by omega) (by sep_frame; exact Entails.rfl) ?_
          rw [show 48 * (kv :: rest).length + 48 * (cap - (kv :: rest).length) = 48 * cap by
            rw [← Nat.mul_add, Nat.add_sub_of_le ‹(kv :: rest).length ≤ cap›], ← had8, ← had16]
          sym_pack_post [rb']
    refine reaches_bind_framed (by dsimp only [dirPtr]; simp only [↓reduceIte]; sep_frame; exact Entails.rfl) hs_loop ?_
    sym_open_inv as ⟨r1, hsp1, hx19_1, hx20_1, hcs1⟩
    have hr1 : r1 = { r1 with sp := spFrame, x19 := basePtr, x20 := bufPtr } := by
      cases r1; subst hsp1 hx19_1 hx20_1; rfl
    rw [hr1]; dsimp only [dirPtr]
    sym_steps to $cbzCapOff; sym_branch hcap0
    · have hc0 : cap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcap0
      subst hc0; simp only [↓reduceIte]
      refine forget_dir_hdr40 (basePtr + BitVec.ofNat 64 $dirByteOff) _ _ _ _ _ (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
    · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcap0
      simp only [hc_ne, ↓reduceIte]
      sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufPtr (48 * cap) pa sa hpl hrt hm)
      try sym_steps to $doneOff
      refine forget_dir_hdr40 (basePtr + BitVec.ofNat 64 $dirByteOff) _ _ _ _ _ (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
)

set_option hygiene false in
local macro "def_inline_dir_tail" finishThm:ident elemThm:ident loopThm:ident atom:ident
    dirByteOff:num totalBytes:num startOff:num cbzLenOff:num loopBackOff:num loopBodyOff:num
    kCallOff:num kNextOff:num vCallOff:num loopExitOff:num cbzCapOff:num tailBrOff:num : command => `(
  def_dir_loop $elemThm $loopThm $atom $loopBackOff $loopBodyOff $kCallOff $kNextOff $vCallOff $loopExitOff

  private theorem $finishThm {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
      {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pa sa remStack : Nat)
      (hpl : CliStoresDropPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded $atom pl)
      (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hle_free : m.freeStackNeed ≤ remStack)
      (basePtr pathPtr : BitVec 64) (pathLen : Nat)
      (changed : List (List (BitVec 8) × List (BitVec 8))) (rb0 rb : MachineRegs)
      (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_al : (rb0.sp - 48#64).toNat % 16 = 0)
      (hsp : rb.sp = rb0.sp - 48#64) (hx19 : rb.x19 = basePtr) (hcs0 : CsAboveX22 rb0 rb)
      (hstack : 48 ≤ rb0.sp.toNat) :
      Reaches onExit (pl.atomAddr (Carbon.ObjLink.CodeAtom.id $atom) + BitVec.ofNat 64 $startOff)
        (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 48#64) remStack ∗
          Carbon.ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          Carbon.ptsTo (rb0.sp - 48#64 + 16#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
          Carbon.ptsTo (rb0.sp - 48#64 + 16#64 + 16#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
          ptsToUninit basePtr $dirByteOff ∗
          DirOwn m.Block (basePtr + BitVec.ofNat 64 $dirByteOff) pathPtr pathLen .full changed ∗
          m.Heap pa sa)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (48 + remStack) ∗
          (ptsToUninit basePtr $totalBytes ∗ m.Heap pa sa)) := by
    sym_open_inv [DirOwn]
    let dirPtr := basePtr + BitVec.ofNat 64 $dirByteOff
    have hr0 : rb = { rb with sp := rb0.sp - 48#64, x19 := basePtr } := by cases rb; subst hsp hx19; rfl
    rw [hr0]
    have hvenTail := hpl.no_veneers (Carbon.ObjLink.CodeAtom.id $atom) $tailBrOff
    have htotEq : $dirByteOff + 40 = $totalBytes := by decide
    have hs_loop : ReachesAt onExit (pl.atomAddr (Carbon.ObjLink.CodeAtom.id $atom) + BitVec.ofNat 64 $startOff)
        (pl.atomAddr (Carbon.ObjLink.CodeAtom.id $atom) + BitVec.ofNat 64 $loopExitOff)
        (ctx ∗ regsOwn { rb with sp := rb0.sp - 48#64, x19 := basePtr } ∗ StackBelow (rb0.sp - 48#64) remStack ∗
          ptsToU64 dirPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (dirPtr + 8#64) .full bufPtr ∗
          ptsToU64 (dirPtr + 16#64) .full (BitVec.ofNat 64 changed.length) ∗
          (if cap = 0 then emp else DirEntrySliceOwn m.Block bufPtr .full changed ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * changed.length)) (48 * (cap - changed.length)) ∗
            m.Block bufPtr (48 * cap)) ∗ m.Heap pa sa)
        (∃ₛ r : MachineRegs, ⌜r.sp = rb0.sp - 48#64 ∧ r.x19 = basePtr ∧ r.x20 = bufPtr ∧ CsAboveX22 rb0 r⌝ ∗
          regsOwn r ∗ StackBelow (rb0.sp - 48#64) remStack ∗
          ptsToU64 dirPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (dirPtr + 8#64) .full bufPtr ∗
          ptsToU64 (dirPtr + 16#64) .full (BitVec.ofNat 64 changed.length) ∗
          (if cap = 0 then emp else ptsToUninit bufPtr (48 * cap) ∗ m.Block bufPtr (48 * cap)) ∗
          m.Heap pa sa) := by
      unfold ReachesAt; dsimp only [dirPtr]
      have had8 : (basePtr + BitVec.ofNat 64 $dirByteOff) + 8#64 = basePtr + BitVec.ofNat 64 ($dirByteOff + 8) := by bv_omega
      have had16 : (basePtr + BitVec.ofNat 64 $dirByteOff) + 16#64 = basePtr + BitVec.ofNat 64 ($dirByteOff + 16) := by bv_omega
      rw [had8, had16]
      cases changed with
      | nil =>
        simp only [List.length_nil, DirEntrySliceOwn, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, emp_sepConj]
        sym_steps to $loopExitOff
        rw [← had8, ← had16]
        sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
      | cons kv rest =>
        have hc_ne : cap ≠ 0 := by simp only [List.length_cons] at ‹(kv :: rest).length ≤ cap›; omega
        simp only [hc_ne, ↓reduceIte]; sym_steps to $cbzLenOff; sym_branch hcbz
        · exfalso; simp only [List.length_cons] at *; have := (ofNat64_eq_zero_iff (by omega)).mp hcbz; omega
        · sym_steps to $loopBodyOff; sym_bind_regs rbEntry
          have hloop := $loopThm m pa sa remStack hpl hcode hrt hm hle_free (rb0.sp - 48#64) rb0 hsp_al
            basePtr bufPtr kv rest bufPtr rbEntry (by omega) (by omega) rfl rfl rfl rfl rfl (by prove_cs)
          refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hloop ?_
          sym_open_inv as ⟨rb', hsp', hx19', hx20', hcs'⟩
          refine reaches_merge_uninit bufPtr (48 * (kv :: rest).length) (48 * (cap - (kv :: rest).length))
            (by omega) (by sep_frame; exact Entails.rfl) ?_
          rw [show 48 * (kv :: rest).length + 48 * (cap - (kv :: rest).length) = 48 * cap by
            rw [← Nat.mul_add, Nat.add_sub_of_le ‹(kv :: rest).length ≤ cap›], ← had8, ← had16]
          sym_pack_post [rb']
    refine reaches_bind_framed (by dsimp only [dirPtr]; simp only [↓reduceIte]; sep_frame; exact Entails.rfl) hs_loop ?_
    sym_open_inv as ⟨r1, hsp1, hx19_1, hx20_1, hcs1⟩
    have hr1 : r1 = { r1 with sp := rb0.sp - 48#64, x19 := basePtr, x20 := bufPtr } := by
      cases r1; subst hsp1 hx19_1 hx20_1; rfl
    rw [hr1]; dsimp only [dirPtr]
    sym_steps to $cbzCapOff; sym_branch hcap0
    · have hc0 : cap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcap0
      subst hc0; simp only [↓reduceIte]; sym_steps; sym_stack_free
      refine forget_dir_hdr40 (basePtr + BitVec.ofNat 64 $dirByteOff) _ _ _ _ _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit basePtr $dirByteOff 40 (by decide) (by sep_frame; exact Entails.rfl) ?_
      rw [htotEq]; unpack_cs hcs1; sym_ret
    · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcap0
      simp only [hc_ne, ↓reduceIte]; sym_steps to $tailBrOff; sym_stack_free
      refine forget_dir_hdr40 (basePtr + BitVec.ofNat 64 $dirByteOff) _ _ _ _ _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit basePtr $dirByteOff 40 (by decide) (by sep_frame; exact Entails.rfl) ?_
      rw [htotEq]; sym_step; sym_bind_regs rbTail
      exact reaches_finish_tail_dealloc m rb0 rbTail bufPtr (48 * cap) pa sa
        (48 + remStack) hpl hrt hm hsp0 (by omega) rfl (by prove_cs) ⟨‹bufPtr ≠ 0#64›, rfl⟩ (by sep_frame)
)

/-! ## 4. `drop_glue<IdentityFiles>` (`cliDropGlueIdentityFilesAtom`, `62i`, `80` B) -/

def_dir_loop drop_if_elem0 drop_if_loop0 cliDropGlueIdentityFilesAtom 0x24 0x30 0x40 0x44 0x54 0x5c
def_inline_dir_tail finish_if_dir1 drop_if_elem1 drop_if_loop1 cliDropGlueIdentityFilesAtom
  40 80 0x78 0x7c 0x88 0x94 0xa4 0xa8 0xb8 0xc0 0xc4 0xe4

@[expose] def dropGlueIdentityFilesSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr p0 : BitVec 64) (l0 : Nat) (p1 : BitVec 64) (l1 : Nat)
    (ch0 ch1 : List (List (BitVec 8) × List (BitVec 8)))
    (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 48 + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr⌝ ∗ IdentityFilesOwn block selfPtr p0 l0 p1 l1 .full ch0 ch1 ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit selfPtr 80 ∗ heap physAvail slotsAvail

theorem dropGlueIdentityFilesSpec_frameX16 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr p0 : BitVec 64) (l0 : Nat) (p1 : BitVec 64) (l1 : Nat)
    (ch0 ch1 : List (List (BitVec 8) × List (BitVec 8))) (pa sa fn : Nat) :
    (dropGlueIdentityFilesSpec heap block selfPtr p0 l0 p1 l1 ch0 ch1 pa sa fn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem dropGlueIdentityFilesSpec_frameX30 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr p0 : BitVec 64) (l0 : Nat) (p1 : BitVec 64) (l1 : Nat)
    (ch0 ch1 : List (List (BitVec 8) × List (BitVec 8))) (pa sa fn : Nat) :
    (dropGlueIdentityFilesSpec heap block selfPtr p0 l0 p1 l1 ch0 ch1 pa sa fn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem cli_drop_glue_identity_files_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfPtr p0 : BitVec 64) (l0 : Nat) (p1 : BitVec 64) (l1 : Nat)
    (ch0 ch1 : List (List (BitVec 8) × List (BitVec 8))) (physAvail slotsAvail : Nat)
    (hpl : CliStoresDropPlacement pl) (hctx : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliDropGlueIdentityFilesAtom.id) ctx
      (dropGlueIdentityFilesSpec m.Heap m.Block selfPtr p0 l0 p1 l1 ch0 ch1
        physAvail slotsAvail m.freeStackNeed) := by
  let pa := physAvail; let sa := slotsAvail
  have hcode : ctx ⊢ CodeAtomLoaded cliDropGlueIdentityFilesAtom pl :=
    Entails.trans hctx (by unfold CliStoresDropLoadedCtx; sep_cancel)
  have hven74 := hpl.no_veneers cliDropGlueIdentityFilesAtom.id 0x74
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueIdentityFilesSpec]
  sym_open_inv [IdentityFilesOwn]; subst ‹rb0.x0 = selfPtr›; sym_stack_alloc 48
  have hstack48 : 48 ≤ rb0.sp.toNat := by omega
  have hsp_al : (rb0.sp - 48#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 48 ≤ rb0.sp.toNat; omega)]
    change (rb0.sp.toNat - 48) % 16 = 0; omega
  sym_steps to 0x10; sym_bind_regs rbInit
  have hs_dir0 : ReachesAt onExit (pl.atomAddr cliDropGlueIdentityFilesAtom.id + 0x10#64)
      (pl.atomAddr cliDropGlueIdentityFilesAtom.id + 0x78#64)
      (ctx ∗ regsOwn rbInit ∗ StackBelow (rb0.sp - 48#64) m.freeStackNeed ∗
        DirOwn m.Block rb0.x0 p0 l0 .full ch0 ∗ m.Heap pa sa)
      (∃ₛ r : MachineRegs, ⌜r.sp = rb0.sp - 48#64 ∧ r.x19 = rb0.x0 ∧ CsAboveX22 rb0 r⌝ ∗
        regsOwn r ∗ StackBelow (rb0.sp - 48#64) m.freeStackNeed ∗
        ptsToUninit rb0.x0 40 ∗ m.Heap pa sa) := by
    unfold ReachesAt; sym_open_inv [DirOwn]
    have hs_loop : ReachesAt onExit (pl.atomAddr cliDropGlueIdentityFilesAtom.id + 0x10#64)
        (pl.atomAddr cliDropGlueIdentityFilesAtom.id + 0x5c#64)
        (ctx ∗ regsOwn rbInit ∗ StackBelow (rb0.sp - 48#64) m.freeStackNeed ∗
          ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (rb0.x0 + 8#64) .full bufPtr ∗
          ptsToU64 (rb0.x0 + 16#64) .full (BitVec.ofNat 64 ch0.length) ∗
          (if cap = 0 then emp else DirEntrySliceOwn m.Block bufPtr .full ch0 ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * ch0.length)) (48 * (cap - ch0.length)) ∗
            m.Block bufPtr (48 * cap)) ∗ m.Heap pa sa)
        (∃ₛ r : MachineRegs, ⌜r.sp = rb0.sp - 48#64 ∧ r.x19 = rb0.x0 ∧ r.x20 = bufPtr ∧ CsAboveX22 rb0 r⌝ ∗
          regsOwn r ∗ StackBelow (rb0.sp - 48#64) m.freeStackNeed ∗
          ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (rb0.x0 + 8#64) .full bufPtr ∗
          ptsToU64 (rb0.x0 + 16#64) .full (BitVec.ofNat 64 ch0.length) ∗
          (if cap = 0 then emp else ptsToUninit bufPtr (48 * cap) ∗ m.Block bufPtr (48 * cap)) ∗
          m.Heap pa sa) := by
      unfold ReachesAt; cases ch0 with
      | nil =>
        simp only [List.length_nil, DirEntrySliceOwn, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, emp_sepConj]
        sym_steps to 0x5c; sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
      | cons kv rest =>
        have hc_ne : cap ≠ 0 := by simp only [List.length_cons] at ‹(kv :: rest).length ≤ cap›; omega
        simp only [hc_ne, ↓reduceIte]; sym_steps to 0x18; sym_branch hcbz
        · exfalso; simp only [List.length_cons] at *; have := (ofNat64_eq_zero_iff (by omega)).mp hcbz; omega
        · sym_steps to 0x30; sym_bind_regs rbEntry
          have hloop := drop_if_loop0 m pa sa m.freeStackNeed hpl hcode hrt hm (Nat.le_refl _)
            (rb0.sp - 48#64) rb0 hsp_al rb0.x0 bufPtr kv rest bufPtr rbEntry
            (by omega) (by omega) rfl rfl rfl rfl rfl (by prove_cs)
          refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hloop ?_
          sym_open_inv as ⟨rb', hsp', hx19', hx20', hcs'⟩
          refine reaches_merge_uninit bufPtr (48 * (kv :: rest).length) (48 * (cap - (kv :: rest).length))
            (by omega) (by sep_frame; exact Entails.rfl) ?_
          rw [show 48 * (kv :: rest).length + 48 * (cap - (kv :: rest).length) = 48 * cap by
            rw [← Nat.mul_add, Nat.add_sub_of_le ‹(kv :: rest).length ≤ cap›]]
          sym_pack_post [rb']
    refine reaches_bind_framed (by simp only [↓reduceIte]; sep_frame; exact Entails.rfl) hs_loop ?_
    sym_open_inv as ⟨r1, hsp1, hx19_1, hx20_1, hcs1⟩
    have hr1 : r1 = { r1 with sp := rb0.sp - 48#64, x19 := rb0.x0, x20 := bufPtr } := by
      cases r1; subst hsp1 hx19_1 hx20_1; rfl
    rw [hr1]; sym_steps to 0x60; sym_branch hcap0
    · have hc0 : cap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcap0
      subst hc0; simp only [↓reduceIte]
      refine forget_dir_hdr40 rb0.x0 _ _ _ _ _ (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
    · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcap0
      simp only [hc_ne, ↓reduceIte]
      sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufPtr (48 * cap) pa sa hpl hrt hm)
      refine forget_dir_hdr40 rb0.x0 _ _ _ _ _ (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs_dir0 ?_
  sym_open_inv as ⟨rb1, hsp1, hx19_1, hcs1⟩
  exact Reaches.mono_pre (by sep_frame)
    (finish_if_dir1 m physAvail slotsAvail m.freeStackNeed hpl hcode hrt hm (Nat.le_refl _)
      rb0.x0 p1 l1 ch1 rb0 rb1 hsp0 hsp_al hsp1 hx19_1 hcs1 hstack48)

/-! ## 5. `drop_glue<Stores>` (`cliDropGlueStoresAtom`, `115i`, `320` B) -/

def_inline_dir_non_tail drop_st_signed drop_st_s_elem drop_st_s_loop cliDropGlueStoresAtom
  80 0x18 0x1c 0x28 0x34 0x44 0x48 0x58 0x60 0x64 0x78 0x7c
def_inline_dir_non_tail drop_st_onetime drop_st_o_elem drop_st_o_loop cliDropGlueStoresAtom
  200 0x84 0x88 0x94 0xa0 0xb0 0xb4 0xc4 0xcc 0xd0 0xe4 0xe8
def_inline_dir_non_tail drop_st_sessions drop_st_ss_elem drop_st_ss_loop cliDropGlueStoresAtom
  240 0xe8 0xec 0xf8 0x104 0x114 0x118 0x128 0x130 0x134 0x148 0x14c
def_inline_dir_tail finish_st_pub drop_st_p_elem drop_st_p_loop cliDropGlueStoresAtom
  280 320 0x14c 0x150 0x15c 0x168 0x178 0x17c 0x18c 0x194 0x198 0x1b8

@[expose] def dropGlueStoresSpec (pl : LinkPlacement) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (st : StoresState)
    (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 96 + freeStackNeed
  pre := fun rb => ⌜rb.x0 = selfPtr⌝ ∗ StoresOwn pl block selfPtr .full st ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit selfPtr 320 ∗ heap physAvail slotsAvail

theorem dropGlueStoresSpec_frameX16 (pl : LinkPlacement) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (st : StoresState) (pa sa fn : Nat) :
    (dropGlueStoresSpec pl heap block selfPtr st pa sa fn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem dropGlueStoresSpec_frameX30 (pl : LinkPlacement) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (st : StoresState) (pa sa fn : Nat) :
    (dropGlueStoresSpec pl heap block selfPtr st pa sa fn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem fold_identity_files (block : BitVec 64 → Nat → SepProp)
    (p p0 : BitVec 64) (l0 : Nat) (p1 : BitVec 64) (l1 : Nat)
    (ch0 ch1 : List (List (BitVec 8) × List (BitVec 8))) (hbnd : p.toNat + 80 ≤ 2 ^ 64) :
    (DirOwn block p p0 l0 .full ch0 ∗ DirOwn block (p + 40#64) p1 l1 .full ch1) ⊢
      IdentityFilesOwn block p p0 l0 p1 l1 .full ch0 ch1 :=
  pure_sepConj_intro_left hbnd Entails.rfl

set_option maxHeartbeats 400000 in
theorem cli_drop_glue_stores_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfPtr : BitVec 64) (st : StoresState) (physAvail slotsAvail : Nat)
    (hpl : CliStoresDropPlacement pl) (hctx : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliDropGlueStoresAtom.id) ctx
      (dropGlueStoresSpec pl m.Heap m.Block selfPtr st physAvail slotsAvail m.freeStackNeed) := by
  let pa := physAvail; let sa := slotsAvail
  have hcode : ctx ⊢ CodeAtomLoaded cliDropGlueStoresAtom pl :=
    Entails.trans hctx (by unfold CliStoresDropLoadedCtx; sep_cancel)
  have hven14 := hpl.no_veneers cliDropGlueStoresAtom.id 0x14
  have hven80 := hpl.no_veneers cliDropGlueStoresAtom.id 0x80
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueStoresSpec]
  rw [show 96 + m.freeStackNeed = 48 + (48 + m.freeStackNeed) by omega]
  sym_open_inv [StoresOwn]; subst ‹rb0.x0 = selfPtr›; sym_stack_alloc 48
  have hstack48 : 48 ≤ rb0.sp.toNat := by omega
  have hsp_al : (rb0.sp - 48#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 48 ≤ rb0.sp.toNat; omega)]
    change (rb0.sp.toNat - 48) % 16 = 0; omega
  have hbnd0 : rb0.x0.toNat + 80 ≤ 2 ^ 64 := by omega
  have hbnd120 : (rb0.x0 + 120#64).toNat + 80 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (120#64 : BitVec 64).toNat = 120 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  -- 1. Call `drop_glue<IdentityFiles>` on `identityOwn + identityPeers` (`+0x00..+0x50`)
  rw [show rb0.x0 + 160#64 = (rb0.x0 + 120#64) + 40#64 by bv_omega]
  sep_rw [fold_identity_files m.Block rb0.x0 1#64 0
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 st.identityOwn st.identityPeers hbnd0]
  sep_rw [fold_identity_files m.Block (rb0.x0 + 120#64)
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 st.kyberOneTime st.kyberLastResort hbnd120]
  sym_steps to 0x14
  sym_call (cli_drop_glue_identity_files_atom_ok m rb0.x0 1#64 0
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10
    st.identityOwn st.identityPeers pa sa hpl hctx hrt hm)
  sym_bind_regs rbAfterIf0
  -- 2. Inline `signed` (`+80`, `0x18..0x7c`)
  have hs_sig := drop_st_signed m pa sa (48 + m.freeStackNeed) hpl hcode hrt hm (by omega)
    (rb0.sp - 48#64) rb0.x0 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15
    st.signed rb0 rbAfterIf0 hsp_al rfl rfl (by prove_cs)
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs_sig ?_
  sym_open_inv as ⟨rbAfterSig, hsp_sig, hx19_sig, hcs_sig⟩
  refine reaches_merge_uninit rb0.x0 80 40 (by decide) (by sep_frame; exact Entails.rfl) ?_
  -- 3. Call `drop_glue<IdentityFiles>` on `kyberOneTime + kyberLastResort` (`+120`, `0x7c..0x84`)
  have hrSig : rbAfterSig = { rbAfterSig with sp := rb0.sp - 48#64, x19 := rb0.x0 } := by
    cases rbAfterSig; subst hsp_sig hx19_sig; rfl
  rw [hrSig]; sym_steps to 0x80
  sym_call (cli_drop_glue_identity_files_atom_ok m (rb0.x0 + 120#64)
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26
    st.kyberOneTime st.kyberLastResort pa sa hpl hctx hrt hm)
  refine reaches_merge_uninit rb0.x0 120 80 (by decide) (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rbAfterKyber
  -- 4. Inline `oneTime` (`+200`, `0x84..0xe8`)
  have hs_ot := drop_st_onetime m pa sa (48 + m.freeStackNeed) hpl hcode hrt hm (by omega)
    (rb0.sp - 48#64) rb0.x0 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17
    st.oneTime rb0 rbAfterKyber hsp_al rfl rfl (by prove_cs)
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs_ot ?_
  sym_open_inv as ⟨rbAfterOt, hsp_ot, hx19_ot, hcs_ot⟩
  refine reaches_merge_uninit rb0.x0 200 40 (by decide) (by sep_frame; exact Entails.rfl) ?_
  -- 5. Inline `sessions` (`+240`, `0xe8..0x14c`)
  have hs_ss := drop_st_sessions m pa sa (48 + m.freeStackNeed) hpl hcode hrt hm (by omega)
    (rb0.sp - 48#64) rb0.x0 (pl.atomAddr cst8Atom.id) 8
    st.sessions rb0 rbAfterOt hsp_al hsp_ot hx19_ot hcs_ot
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs_ss ?_
  sym_open_inv as ⟨rbAfterSs, hsp_ss, hx19_ss, hcs_ss⟩
  refine reaches_merge_uninit rb0.x0 240 40 (by decide) (by sep_frame; exact Entails.rfl) ?_
  -- 6. Tail inline `pubDir` (`+280`, `0x14c..0x1c8`)
  rw [show 240 + 40 = 280 by rfl]
  exact Reaches.mono_pre (by sep_frame)
    (finish_st_pub m physAvail slotsAvail (48 + m.freeStackNeed) hpl hcode hrt hm (by omega)
      rb0.x0 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6
      st.pubDir rb0 rbAfterSs hsp0 hsp_al hsp_ss hx19_ss hcs_ss hstack48)

end LibsignalBinary.Proofs.Cli.StoresDrop
