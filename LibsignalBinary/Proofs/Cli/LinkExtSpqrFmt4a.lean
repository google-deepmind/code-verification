/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ErrorFmt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt2 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.LinkPanicHookFmt3
import LibsignalBinary.Proofs.Cli.LinkExtProtocol2c

/-!
# Infallible `core::fmt::write` 1-Argument Template (`Cli.LinkExtSpqrFmt4a`)

Verifies `fmt_write_tpl1_custom_ok` and `bfmt_write1_ok` by delegating the `core::fmt::write`
template loop to `Cli.LinkExtProtocol2c` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt4a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk CodeAtomLoaded Dfrac Entails
  RODataAtomLoaded Reaches SepPersistent SepProp StackBelow
  ptsTo pure_sepConj_elim_left pure_sepConj_intro_left regsOwn sepConj_mono_left
)
open Carbon.ObjLink (LinkPlacement ObjDataAtom roDataAtomLoaded_bounds roDataAtomLoaded_extract_slice)
open VerifiedLibraries.RustStd (
  defaultFmtFlags formatterBytes rNvNtCs2kXltWtc1W_4core3fmt5writeAtom
)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (
  PanicHookChunk4 PanicHookLoadedCtx PanicHookPlacement
)
open LibsignalBinary.Proofs.Spqr.ErrorFmt (fmtTemplate1Bytes)
open LibsignalBinary.Proofs.Cli.LinkPanicHookFmt3 (add_off_1 rodata_off_lit_bnd)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol2c (
  DirectFmtPost direct_fmt_arg_at_74 direct_fmt_end_68 direct_fmt_entry
  direct_fmt_lit_at_74 direct_fmt_step_68
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt2 (BoundedFmtVtable bfmtArgSpec)

/-- One-step infallible `write_str` transition spec (`curRecv → nextRecv`, `w0 = 0#32`). -/
@[expose] def fmtStepWsSpec (stackNeed : Nat) (curRecv nextRecv : SepProp)
    (dataPtr strPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = dataPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsTo strPtr dq bs ∗ curRecv
  post := fun _ rb' => ptsTo strPtr dq bs ∗ ⌜rb'.x0.truncate 32 = 0#32⌝ ∗ nextRecv

@[simp] theorem fmtStepWsSpec_frameX16 (sn : Nat) (c n : SepProp) (dp sp : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    (fmtStepWsSpec sn c n dp sp dq bs).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem fmtStepWsSpec_frameX30 (sn : Nat) (c n : SepProp) (dp sp : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    (fmtStepWsSpec sn c n dp sp dq bs).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- One-step infallible `Arguments` callback transition spec (`curRecv → nextRecv`, `w0 = 0#32`). -/
@[expose] def fmtStepArgSpec (stackNeed : Nat) (argRes curRecv nextRecv : SepProp)
    (valPtr fmtPtr dataPtr vtablePtr : BitVec 64) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗ argRes ∗
    ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗ curRecv
  post := fun _ rb' =>
    argRes ∗ ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
    ⌜rb'.x0.truncate 32 = 0#32⌝ ∗ nextRecv

@[simp] theorem fmtStepArgSpec_frameX16 (sn : Nat) (ar c n : SepProp) (vp fp dp vtp : BitVec 64) :
    (fmtStepArgSpec sn ar c n vp fp dp vtp).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem fmtStepArgSpec_frameX30 (sn : Nat) (ar c n : SepProp) (vp fp dp vtp : BitVec 64) :
    (fmtStepArgSpec sn ar c n vp fp dp vtp).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Custom `preRecv → midRecv → postRecv` contract for `core::fmt::write` on `fmtTemplate1Bytes lit0`. -/
@[expose] def fmtWriteTpl1CustomSpec (wsStackNeed argStackNeed : Nat) (argRes preRecv postRecv : SepProp)
    (lit0 : List (BitVec 8)) (dataPtr vtablePtr tplPtr argsPtr valPtr fmtFn : BitVec 64) (adq : Dfrac) : AbiSpec where
  stackNeed := 112 + Nat.max argStackNeed wsStackNeed
  pre := fun rb =>
    ⌜rb.x0 = dataPtr ∧ rb.x1 = vtablePtr ∧ rb.x2 = tplPtr ∧ rb.x3 = argsPtr ∧
      1 ≤ lit0.length ∧ lit0.length < 128 ∧ argsPtr.toNat % 8 = 0⌝ ∗
    ptsTo argsPtr adq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ argRes ∗ preRecv
  post := fun _ rb' =>
    ptsTo argsPtr adq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ argRes ∗
    ⌜rb'.x0.truncate 32 = 0#32⌝ ∗ postRecv

@[simp] theorem fmtWriteTpl1CustomSpec_frameX16 (ws as_ : Nat) (ar pr qr : SepProp) (l : List (BitVec 8))
    (dp vtp tp ap vp fn : BitVec 64) (adq : Dfrac) :
    (fmtWriteTpl1CustomSpec ws as_ ar pr qr l dp vtp tp ap vp fn adq).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem fmtWriteTpl1CustomSpec_frameX30 (ws as_ : Nat) (ar pr qr : SepProp) (l : List (BitVec 8))
    (dp vtp tp ap vp fn : BitVec 64) (adq : Dfrac) :
    (fmtWriteTpl1CustomSpec ws as_ ar pr qr l dp vtp tp ap vp fn adq).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem list_drop_take_mid (a b c : List (BitVec 8)) :
    ((a ++ b ++ c).drop a.length).take b.length = b := by
  induction a with
  | nil => simp
  | cons _ xs _ => simp [List.cons_append]

private theorem ro_slice {pl : LinkPlacement} {ctx : SepProp} {atom : ObjDataAtom}
    {off len : Nat} {bs : List (BitVec 8)}
    (hro : ctx ⊢ RODataAtomLoaded atom pl) (hbnd : off + len ≤ atom.size)
    (hrel : atom.relocs = []) (hsz : atom.bytes.length = atom.size)
    (hslice : (atom.bytes.drop off).take len = bs) :
    ctx ⊢ ptsTo (pl.atomAddr atom.id + BitVec.ofNat 64 off) .discarded bs :=
  hslice ▸ Entails.trans hro (roDataAtomLoaded_extract_slice (atom := atom) (pl := pl) hbnd hrel hsz)

/-- Symbol-level `AbiCallOk` for `core::fmt::write` on `atom.bytes = fmtTemplate1Bytes lit0`. -/
theorem fmt_write_tpl1_custom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (wsStackNeed argStackNeed : Nat)
    (argRes preRecv midRecv postRecv : SepProp) (atom : ObjDataAtom) (lit0 : List (BitVec 8))
    (dataPtr vtablePtr writeStrFn argsPtr valPtr fmtFn : BitVec 64) (adq : Dfrac)
    (hrel : atom.relocs = []) (hsz : atom.bytes.length = atom.size)
    (htpl : atom.bytes = fmtTemplate1Bytes lit0)
    (hvt_al : (vtablePtr + 24#64).toNat % 8 = 0)
    (hvt_slot : ctx ⊢ ptsTo (vtablePtr + 24#64) .discarded (leBytes64 writeStrFn))
    (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hplPh : PanicHookPlacement pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl)
    (hws : AbiCallOk onExit writeStrFn ctx
      (fmtStepWsSpec wsStackNeed preRecv midRecv dataPtr (pl.atomAddr atom.id + 1#64) .discarded lit0))
    (hfn : ∀ fmtPtr : BitVec 64, fmtPtr.toNat % 8 = 0 → fmtPtr.toNat + 24 ≤ 2 ^ 64 →
      AbiCallOk onExit fmtFn ctx (fmtStepArgSpec argStackNeed argRes midRecv postRecv valPtr fmtPtr dataPtr vtablePtr)) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx
      (fmtWriteTpl1CustomSpec wsStackNeed argStackNeed argRes preRecv postRecv lit0
        dataPtr vtablePtr (pl.atomAddr atom.id) argsPtr valPtr fmtFn adq) := by
  rw [hplPh.sym_fmt_write]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl :=
    Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk4; sep_cancel)
  have hsz_eq : atom.size = lit0.length + 3 := by rw [← hsz, htpl]; simp [fmtTemplate1Bytes]
  let cap := 112 + Nat.max argStackNeed wsStackNeed
  let invRes := ptsTo argsPtr adq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ argRes
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [fmtWriteTpl1CustomSpec]
  have hbnd_ctx : ctx ⊢ ⌜(pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ :=
    Entails.trans hro (Entails.trans (roDataAtomLoaded_bounds atom pl)
      (Carbon.pure_elim fun ⟨_, hb⟩ => Carbon.pure_intro hb))
  refine Reaches.mono_pre (P' :=
    ⌜(pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48 ∧ rb.x0 = dataPtr ∧ rb.x1 = vtablePtr ∧
      rb.x2 = pl.atomAddr atom.id ∧ rb.x3 = argsPtr ∧ 1 ≤ lit0.length ∧ lit0.length < 128 ∧
      argsPtr.toNat % 8 = 0⌝ ∗
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ invRes ∗ preRecv))
    (by
      refine Entails.trans (sepConj_mono_left _ (Entails.trans (Entails.of_eq (Carbon.pers_dup ctx))
        (Carbon.sepConj_mono hbnd_ctx Entails.rfl))) ?_
      refine Entails.trans (by dsimp only [invRes]; sep_perm : _ ⊢
        ⌜(pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗
        ⌜rb.x0 = dataPtr ∧ rb.x1 = vtablePtr ∧ rb.x2 = pl.atomAddr atom.id ∧
          rb.x3 = argsPtr ∧ 1 ≤ lit0.length ∧ lit0.length < 128 ∧ argsPtr.toNat % 8 = 0⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ invRes ∗ preRecv)) ?_
      exact pure_sepConj_elim_left fun hb48 => pure_sepConj_elim_left fun hp =>
        pure_sepConj_intro_left ⟨hb48, hp⟩ Entails.rfl)
    (Reaches.pure_left fun ⟨hb48, hx0, hx1, hx2, hx3, hl1, hl128, hargs_al⟩ => ?_)
  have htag0 : ctx ⊢ ptsTo (pl.atomAddr atom.id) .discarded [BitVec.ofNat 8 lit0.length] := by
    simpa [BitVec.add_zero] using ro_slice hro (off := 0) (len := 1) (by omega) hrel hsz
      (by rw [htpl]; simp [fmtTemplate1Bytes])
  have hlit0 : ctx ⊢ ptsTo (pl.atomAddr atom.id + 1#64) .discarded lit0 :=
    ro_slice hro (off := 1) (len := lit0.length) (by omega) hrel hsz
      (by rw [htpl]; exact list_drop_take_mid [BitVec.ofNat 8 lit0.length] lit0 [0xc0#8, 0x00#8])
  have htag_c0 : ctx ⊢ ptsTo (pl.atomAddr atom.id + BitVec.ofNat 64 (1 + lit0.length)) .discarded [0xc0#8] :=
    ro_slice hro (off := 1 + lit0.length) (len := 1) (by omega) hrel hsz
      (by rw [htpl, show 1 + lit0.length = lit0.length + 1 by omega]; simp [fmtTemplate1Bytes])
  have htag_00 : ctx ⊢ ptsTo (pl.atomAddr atom.id + BitVec.ofNat 64 (1 + lit0.length + 1)) .discarded [0x00#8] :=
    ro_slice hro (off := 1 + lit0.length + 1) (len := 1) (by omega) hrel hsz
      (by rw [htpl, show 1 + lit0.length + 1 = lit0.length + 1 + 1 by omega]; simp [fmtTemplate1Bytes])
  have htag0_ne : BitVec.ofNat 8 lit0.length ≠ 0#8 := by
    intro hz; have ht := congrArg BitVec.toNat hz
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; change lit0.length = 0 at ht; omega
  have hlit0_bnd : (pl.atomAddr atom.id + 1#64).toNat + lit0.length ≤ 2 ^ 64 := by
    simpa [BitVec.add_zero] using rodata_off_lit_bnd (off := 0) hb48 (by omega)
  have hcap112 : 112 ≤ cap := by dsimp [cap]; omega
  refine Reaches.mono_post (post' := DirectFmtPost rb cap invRes postRecv)
    (fun _ => Carbon.sepConj_mono_right _ (Carbon.sepExists_mono fun _ => by dsimp only [cap, invRes]; sep_perm)) ?_
  refine direct_fmt_entry vtablePtr writeStrFn rb cap invRes preRecv postRecv dataPtr (pl.atomAddr atom.id) argsPtr
    (BitVec.ofNat 8 lit0.length) hsp hcap112 hargs_al htag0_ne hvt_al hvt_slot
    hx0 hx1 hx2 hx3 hcode htag0 fun rb1 hsp_b hx2_1 hx8_1 hregs1 => ?_
  refine direct_fmt_lit_at_74 vtablePtr writeStrFn rb rb1 cap wsStackNeed invRes preRecv midRecv postRecv
    dataPtr argsPtr (pl.atomAddr atom.id) lit0 0 hsp hsp_b hcap112
    (by dsimp only [cap]; rw [Nat.add_sub_cancel_left]; exact Nat.le_max_right _ _)
    hl128 hlit0_bnd hcode hlit0 hws hx2_1 hx8_1 hregs1 fun rb2 hx22_2 hregs2 => ?_
  have hx22_2' : rb2.x22 = pl.atomAddr atom.id + BitVec.ofNat 64 (1 + lit0.length) := by
    rw [hx22_2, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine direct_fmt_step_68 vtablePtr writeStrFn rb rb2 cap invRes midRecv postRecv dataPtr argsPtr
    atom (1 + lit0.length) 0 0xc0#8 (by decide) hcode htag_c0 hx22_2' hregs2 fun rb3 hx2_3 hx8_3 hregs3 => ?_
  refine direct_fmt_arg_at_74 vtablePtr writeStrFn rb rb3 cap argStackNeed invRes argRes
    (ptsTo argsPtr adq (leBytes64 valPtr ++ leBytes64 fmtFn)) argRes midRecv postRecv postRecv
    dataPtr argsPtr (pl.atomAddr atom.id + BitVec.ofNat 64 (1 + lit0.length))
    valPtr fmtFn adq 0 hsp hsp_b hcap112
    (by dsimp only [cap]; rw [Nat.add_sub_cancel_left]; exact Nat.le_max_left _ _) (by decide)
    (by simpa using hargs_al)
    (by dsimp only [invRes]; rw [show BitVec.ofNat 64 (16 * 0) = 0#64 from rfl, BitVec.add_zero])
    (by dsimp only [invRes]; exact Carbon.sepConj_comm _ _) hcode hfn hx2_3 hx8_3 hregs3 fun rb4 hx22_4 hregs4 => ?_
  rw [add_off_1] at hx22_4
  exact direct_fmt_end_68 vtablePtr writeStrFn rb rb4 cap invRes postRecv dataPtr argsPtr
    atom (1 + lit0.length + 1) 1 hsp hsp_b hcap112 hcode htag_00 hx22_4 hregs4

/-- Bounded `core::fmt::write` on `atom.bytes = fmtTemplate1Bytes lit0` over `vt : BoundedFmtVtable`. -/
theorem bfmt_write1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vt : BoundedFmtVtable onExit ctx)
    (argStackNeed argBudget : Nat) (argRes : SepProp) (atom : ObjDataAtom) (lit0 : List (BitVec 8))
    (dataPtr argsPtr valPtr fmtFn : BitVec 64) (adq : Dfrac) (rem : Nat)
    (hrem : lit0.length + argBudget ≤ rem)
    (hrel : atom.relocs = []) (hsz : atom.bytes.length = atom.size)
    (htpl : atom.bytes = fmtTemplate1Bytes lit0)
    (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hplPh : PanicHookPlacement pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl)
    (hfn : ∀ fmtPtr : BitVec 64, fmtPtr.toNat % 8 = 0 → fmtPtr.toNat + 24 ≤ 2 ^ 64 →
      AbiCallOk onExit fmtFn ctx (bfmtArgSpec vt argStackNeed argBudget argRes valPtr fmtPtr dataPtr (rem - lit0.length))) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx
      (fmtWriteTpl1CustomSpec vt.stackNeed argStackNeed argRes (vt.recv dataPtr rem)
        (vt.recv dataPtr (rem - (lit0.length + argBudget))) lit0
        dataPtr vt.vtablePtr (pl.atomAddr atom.id) argsPtr valPtr fmtFn adq) := by
  rw [← Nat.sub_sub rem lit0.length argBudget]
  exact fmt_write_tpl1_custom_ok vt.stackNeed argStackNeed argRes
    (vt.recv dataPtr rem) (vt.recv dataPtr (rem - lit0.length)) (vt.recv dataPtr (rem - lit0.length - argBudget))
    atom lit0 dataPtr vt.vtablePtr vt.writeStrFn argsPtr valPtr fmtFn adq hrel hsz htpl
    vt.slot_align vt.hvtable_slot hro hplPh hctxPh
    (vt.hwrite_str dataPtr (pl.atomAddr atom.id + 1#64) .discarded lit0 rem (by omega))
    hfn

end LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt4a
