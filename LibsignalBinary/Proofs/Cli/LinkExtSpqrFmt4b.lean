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
# Bounded 2-Argument `core::fmt::write` Template (`Cli.LinkExtSpqrFmt4b`)

Verifies `bfmt_write2_ok` on `fmtTemplate2Bytes` by delegating the `core::fmt::write` loop to
`Cli.LinkExtProtocol2c` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt4b

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk CodeAtomLoaded Dfrac Entails
  RODataAtomLoaded Reaches SepPersistent SepProp StackBelow
  ptsTo ptsTo_append pure_sepConj_elim_left pure_sepConj_intro_left regsOwn sepConj_mono_left
)
open Carbon.ObjLink (LinkPlacement ObjDataAtom roDataAtomLoaded_bounds roDataAtomLoaded_extract_slice)
open VerifiedLibraries.RustStd (rNvNtCs2kXltWtc1W_4core3fmt5writeAtom)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (
  PanicHookChunk4 PanicHookLoadedCtx PanicHookPlacement
)
open LibsignalBinary.Proofs.Spqr.ErrorFmt (fmtTemplate2Bytes fmtTemplateSuffix)
open LibsignalBinary.Proofs.Cli.LinkPanicHookFmt3 (add_off_1 add_off_lit rodata_off_lit_bnd)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol2c (
  DirectFmtPost direct_fmt_arg_at_74 direct_fmt_end_68 direct_fmt_entry
  direct_fmt_lit_at_74 direct_fmt_step_68
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt2 (BoundedFmtVtable bfmtArgSpec)

/-- Bounded `core::fmt::write` contract on `atom.bytes = fmtTemplate2Bytes lit0 lit1 lit2`. -/
@[expose] def fmtWriteTpl2BoundedSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    (vt : BoundedFmtVtable onExit ctx) (argStack0 argStack1 b0 b1 : Nat) (argRes0 argRes1 : SepProp)
    (lit0 lit1 lit2 : List (BitVec 8)) (dataPtr tplPtr argsPtr valPtr0 fmtFn0 valPtr1 fmtFn1 : BitVec 64)
    (adq : Dfrac) (rem : Nat) : AbiSpec where
  stackNeed := 112 + Nat.max (Nat.max argStack0 argStack1) vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = dataPtr ∧ rb.x1 = vt.vtablePtr ∧ rb.x2 = tplPtr ∧ rb.x3 = argsPtr ∧
      1 ≤ lit0.length ∧ lit0.length < 128 ∧ 1 ≤ lit1.length ∧ lit1.length < 128 ∧ lit2.length < 128 ∧
      argsPtr.toNat % 8 = 0 ∧ argsPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo argsPtr adq (leBytes64 valPtr0 ++ leBytes64 fmtFn0 ++ (leBytes64 valPtr1 ++ leBytes64 fmtFn1)) ∗
    argRes0 ∗ argRes1 ∗ vt.recv dataPtr rem
  post := fun _ rb' =>
    ptsTo argsPtr adq (leBytes64 valPtr0 ++ leBytes64 fmtFn0 ++ (leBytes64 valPtr1 ++ leBytes64 fmtFn1)) ∗
    argRes0 ∗ argRes1 ∗ ⌜rb'.x0.truncate 32 = 0#32⌝ ∗
    vt.recv dataPtr (rem - (lit0.length + b0 + lit1.length + b1 + lit2.length))

@[simp] theorem fmtWriteTpl2BoundedSpec_frameX16 {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    (vt : BoundedFmtVtable onExit ctx) (s0 s1 b0 b1 : Nat) (r0 r1 : SepProp)
    (l0 l1 l2 : List (BitVec 8)) (dp tp ap vp0 fn0 vp1 fn1 : BitVec 64) (adq : Dfrac) (rem : Nat) :
    (fmtWriteTpl2BoundedSpec vt s0 s1 b0 b1 r0 r1 l0 l1 l2 dp tp ap vp0 fn0 vp1 fn1 adq rem).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem fmtWriteTpl2BoundedSpec_frameX30 {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    (vt : BoundedFmtVtable onExit ctx) (s0 s1 b0 b1 : Nat) (r0 r1 : SepProp)
    (l0 l1 l2 : List (BitVec 8)) (dp tp ap vp0 fn0 vp1 fn1 : BitVec 64) (adq : Dfrac) (rem : Nat) :
    (fmtWriteTpl2BoundedSpec vt s0 s1 b0 b1 r0 r1 l0 l1 l2 dp tp ap vp0 fn0 vp1 fn1 adq rem).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem drop_app (l r : List (BitVec 8)) (n : Nat) :
    (l ++ r).drop (l.length + n) = r.drop n := by
  induction l with
  | nil => simp
  | cons _ tl ih =>
    rw [List.cons_append, List.length_cons, show tl.length + 1 + n = (tl.length + n) + 1 by omega]
    exact ih

private theorem ro_slice {pl : LinkPlacement} {ctx : SepProp} {atom : ObjDataAtom}
    {off len : Nat} {bs : List (BitVec 8)}
    (hro : ctx ⊢ RODataAtomLoaded atom pl) (hbnd : off + len ≤ atom.size)
    (hrel : atom.relocs = []) (hsz : atom.bytes.length = atom.size)
    (hslice : (atom.bytes.drop off).take len = bs) :
    ctx ⊢ ptsTo (pl.atomAddr atom.id + BitVec.ofNat 64 off) .discarded bs :=
  hslice ▸ Entails.trans hro (roDataAtomLoaded_extract_slice (atom := atom) (pl := pl) hbnd hrel hsz)

private theorem bv8_ne0_of_pos {n : Nat} (h1 : 1 ≤ n) (h2 : n < 128) : BitVec.ofNat 8 n ≠ 0#8 := by
  intro hz; have ht := congrArg BitVec.toNat hz
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; change n = 0 at ht; omega

/-- Symbol-level `AbiCallOk` for `core::fmt::write` on `atom.bytes = fmtTemplate2Bytes lit0 lit1 lit2`. -/
theorem bfmt_write2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vt : BoundedFmtVtable onExit ctx)
    (argStack0 argStack1 b0 b1 : Nat) (argRes0 argRes1 : SepProp)
    (atom : ObjDataAtom) (lit0 lit1 lit2 : List (BitVec 8))
    (dataPtr argsPtr valPtr0 fmtFn0 valPtr1 fmtFn1 : BitVec 64) (adq : Dfrac) (rem : Nat)
    (hrem : lit0.length + b0 + lit1.length + b1 + lit2.length ≤ rem)
    (hrel : atom.relocs = []) (hsz : atom.bytes.length = atom.size)
    (htpl : atom.bytes = fmtTemplate2Bytes lit0 lit1 lit2)
    (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hplPh : PanicHookPlacement pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl)
    (hfn0 : ∀ fmtPtr : BitVec 64, fmtPtr.toNat % 8 = 0 → fmtPtr.toNat + 24 ≤ 2 ^ 64 →
      AbiCallOk onExit fmtFn0 ctx (bfmtArgSpec vt argStack0 b0 argRes0 valPtr0 fmtPtr dataPtr (rem - lit0.length)))
    (hfn1 : ∀ fmtPtr : BitVec 64, fmtPtr.toNat % 8 = 0 → fmtPtr.toNat + 24 ≤ 2 ^ 64 →
      AbiCallOk onExit fmtFn1 ctx (bfmtArgSpec vt argStack1 b1 argRes1 valPtr1 fmtPtr dataPtr
        (rem - lit0.length - b0 - lit1.length))) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx
      (fmtWriteTpl2BoundedSpec vt argStack0 argStack1 b0 b1 argRes0 argRes1 lit0 lit1 lit2
        dataPtr (pl.atomAddr atom.id) argsPtr valPtr0 fmtFn0 valPtr1 fmtFn1 adq rem) := by
  rw [hplPh.sym_fmt_write]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl :=
    Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk4; sep_cancel)
  have hsz_ge : (fmtTemplateSuffix lit2).length = if lit2 = [] then 1 else lit2.length + 2 := by
    by_cases h2 : lit2 = [] <;> simp [fmtTemplateSuffix, h2]
  have hsz_eq : atom.size = lit0.length + lit1.length + 4 + (fmtTemplateSuffix lit2).length := by
    rw [← hsz, htpl]; simp [fmtTemplate2Bytes]; omega
  let cap := 112 + Nat.max (Nat.max argStack0 argStack1) vt.stackNeed
  have hcap112 : 112 ≤ cap := by dsimp [cap]; omega
  let args0Bs := leBytes64 valPtr0 ++ leBytes64 fmtFn0
  let args1Bs := leBytes64 valPtr1 ++ leBytes64 fmtFn1
  let invRes := ptsTo argsPtr adq (args0Bs ++ args1Bs) ∗ argRes0 ∗ argRes1
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [fmtWriteTpl2BoundedSpec]
  have hbnd_ctx : ctx ⊢ ⌜(pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ :=
    Entails.trans hro (Entails.trans (roDataAtomLoaded_bounds atom pl)
      (Carbon.pure_elim fun ⟨_, hb⟩ => Carbon.pure_intro hb))
  refine Reaches.mono_pre (P' :=
    ⌜(pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48 ∧ rb.x0 = dataPtr ∧ rb.x1 = vt.vtablePtr ∧
      rb.x2 = pl.atomAddr atom.id ∧ rb.x3 = argsPtr ∧ 1 ≤ lit0.length ∧ lit0.length < 128 ∧
      1 ≤ lit1.length ∧ lit1.length < 128 ∧ lit2.length < 128 ∧ argsPtr.toNat % 8 = 0 ∧
      argsPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ invRes ∗ vt.recv dataPtr rem))
    (by
      refine Entails.trans (sepConj_mono_left _ (Entails.trans (Entails.of_eq (Carbon.pers_dup ctx))
        (Carbon.sepConj_mono hbnd_ctx Entails.rfl))) ?_
      refine Entails.trans (by dsimp only [invRes, args0Bs, args1Bs]; sep_perm : _ ⊢
        ⌜(pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗
        ⌜rb.x0 = dataPtr ∧ rb.x1 = vt.vtablePtr ∧ rb.x2 = pl.atomAddr atom.id ∧
          rb.x3 = argsPtr ∧ 1 ≤ lit0.length ∧ lit0.length < 128 ∧ 1 ≤ lit1.length ∧
          lit1.length < 128 ∧ lit2.length < 128 ∧ argsPtr.toNat % 8 = 0 ∧
          argsPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ invRes ∗ vt.recv dataPtr rem)) ?_
      exact pure_sepConj_elim_left fun hb48 => pure_sepConj_elim_left fun hp =>
        pure_sepConj_intro_left ⟨hb48, hp⟩ Entails.rfl)
    (Reaches.pure_left fun ⟨hb48, hx0, hx1, hx2, hx3, hl0a, hl0b, hl1a, hl1b, hl2b, hargs_al, hargs_bnd⟩ => ?_)
  have hsz_pos : 1 ≤ (fmtTemplateSuffix lit2).length := by cases lit2 <;> simp [fmtTemplateSuffix]
  have hargs_split : ptsTo argsPtr adq (args0Bs ++ args1Bs) =
      (ptsTo argsPtr adq args0Bs ∗ ptsTo (argsPtr + 16#64) adq args1Bs) :=
    ptsTo_append (addr := argsPtr) (dq := adq) (bs1 := args0Bs) (bs2 := args1Bs) (by simp [args0Bs, args1Bs])
  have htag0 : ctx ⊢ ptsTo (pl.atomAddr atom.id) .discarded [BitVec.ofNat 8 lit0.length] := by
    simpa [BitVec.add_zero] using ro_slice hro (off := 0) (len := 1) (by omega) hrel hsz
      (by rw [htpl]; simp [fmtTemplate2Bytes])
  have hlit0 : ctx ⊢ ptsTo (pl.atomAddr atom.id + 1#64) .discarded lit0 :=
    ro_slice hro (off := 1) (len := lit0.length) (by omega) hrel hsz
      (by rw [htpl]; simp [fmtTemplate2Bytes, List.cons_append, List.append_assoc])
  have htag_c0a : ctx ⊢ ptsTo (pl.atomAddr atom.id + BitVec.ofNat 64 (1 + lit0.length)) .discarded [0xc0#8] :=
    ro_slice hro (off := 1 + lit0.length) (len := 1) (by omega) hrel hsz
      (by rw [htpl, show 1 + lit0.length = lit0.length + 1 by omega]; simp [fmtTemplate2Bytes, List.cons_append, List.append_assoc])
  have htag1 : ctx ⊢ ptsTo (pl.atomAddr atom.id + BitVec.ofNat 64 (2 + lit0.length)) .discarded [BitVec.ofNat 8 lit1.length] :=
    ro_slice hro (off := 2 + lit0.length) (len := 1) (by omega) hrel hsz
      (by rw [htpl, show 2 + lit0.length = lit0.length + 1 + 1 by omega]; simp [fmtTemplate2Bytes, List.cons_append, List.append_assoc])
  have hlit1 : ctx ⊢ ptsTo ((pl.atomAddr atom.id + BitVec.ofNat 64 (2 + lit0.length)) + 1#64) .discarded lit1 := by
    rw [add_off_1, show (2 + lit0.length) + 1 = 3 + lit0.length by omega]
    exact ro_slice hro (off := 3 + lit0.length) (len := lit1.length) (by omega) hrel hsz
      (by rw [htpl, show 3 + lit0.length = lit0.length + 1 + 1 + 1 by omega]; simp [fmtTemplate2Bytes, List.cons_append, List.append_assoc])
  have htag_c0b : ctx ⊢ ptsTo (pl.atomAddr atom.id + BitVec.ofNat 64 (3 + lit0.length + lit1.length)) .discarded [0xc0#8] :=
    ro_slice hro (off := 3 + lit0.length + lit1.length) (len := 1) (by omega) hrel hsz (by
      rw [htpl, show 3 + lit0.length + lit1.length = (lit0.length + ((lit1.length + 0) + 2)) + 1 by omega]
      simp only [fmtTemplate2Bytes, List.cons_append, List.nil_append, List.append_assoc, List.drop]
      rw [drop_app]; dsimp only [List.drop]; simp)
  have hlit0_bnd : (pl.atomAddr atom.id + 1#64).toNat + lit0.length ≤ 2 ^ 64 := by
    simpa [BitVec.add_zero] using rodata_off_lit_bnd (off := 0) hb48 (by omega)
  have hlit1_bnd : ((pl.atomAddr atom.id + BitVec.ofNat 64 (2 + lit0.length)) + 1#64).toNat + lit1.length ≤ 2 ^ 64 :=
    rodata_off_lit_bnd hb48 (by omega)
  have hargs16_al : (argsPtr + 16#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add]; change (argsPtr.toNat + 16) % 2 ^ 64 % 8 = 0
    rw [Nat.mod_eq_of_lt (by omega : argsPtr.toNat + 16 < 2 ^ 64)]; omega
  let postRecv := vt.recv dataPtr (rem - (lit0.length + b0 + lit1.length + b1 + lit2.length))
  refine Reaches.mono_post (post' := DirectFmtPost rb cap invRes postRecv)
    (fun _ => Carbon.sepConj_mono_right _ (Carbon.sepExists_mono fun _ =>
      by dsimp only [cap, invRes, postRecv, args0Bs, args1Bs]; sep_perm)) ?_
  refine direct_fmt_entry vt.vtablePtr vt.writeStrFn rb cap invRes (vt.recv dataPtr rem) postRecv
    dataPtr (pl.atomAddr atom.id) argsPtr (BitVec.ofNat 8 lit0.length) hsp hcap112 hargs_al
    (bv8_ne0_of_pos hl0a hl0b) vt.slot_align vt.hvtable_slot hx0 hx1 hx2 hx3 hcode htag0
    fun rb1 hsp_b hx2_1 hx8_1 hregs1 => ?_
  refine direct_fmt_lit_at_74 vt.vtablePtr vt.writeStrFn rb rb1 cap vt.stackNeed invRes
    (vt.recv dataPtr rem) (vt.recv dataPtr (rem - lit0.length)) postRecv
    dataPtr argsPtr (pl.atomAddr atom.id) lit0 0 hsp hsp_b hcap112
    (by dsimp only [cap]; rw [Nat.add_sub_cancel_left]; exact Nat.le_max_right _ _)
    hl0b hlit0_bnd hcode hlit0
    (vt.hwrite_str dataPtr (pl.atomAddr atom.id + 1#64) .discarded lit0 rem (by omega))
    hx2_1 hx8_1 hregs1 fun rb2 hx22_2 hregs2 => ?_
  have hx22_2' : rb2.x22 = pl.atomAddr atom.id + BitVec.ofNat 64 (1 + lit0.length) := by
    rw [hx22_2, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine direct_fmt_step_68 vt.vtablePtr vt.writeStrFn rb rb2 cap invRes
    (vt.recv dataPtr (rem - lit0.length)) postRecv dataPtr argsPtr atom (1 + lit0.length) 0 0xc0#8
    (by decide) hcode htag_c0a hx22_2' hregs2 fun rb3 hx2_3 hx8_3 hregs3 => ?_
  refine direct_fmt_arg_at_74 vt.vtablePtr vt.writeStrFn rb rb3 cap argStack0 invRes argRes0
    (ptsTo argsPtr adq (args0Bs ++ args1Bs) ∗ argRes1)
    (ptsTo (argsPtr + 16#64) adq args1Bs ∗ argRes0 ∗ argRes1)
    (vt.recv dataPtr (rem - lit0.length)) (vt.recv dataPtr (rem - lit0.length - b0)) postRecv
    dataPtr argsPtr (pl.atomAddr atom.id + BitVec.ofNat 64 (1 + lit0.length))
    valPtr0 fmtFn0 adq 0 hsp hsp_b hcap112
    (by dsimp only [cap]; rw [Nat.add_sub_cancel_left]; exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
    (by decide) (by simpa using hargs_al)
    (by dsimp only [invRes]; rw [show BitVec.ofNat 64 (16 * 0) = 0#64 from rfl, BitVec.add_zero, hargs_split, Carbon.sepConj_assoc])
    (by dsimp only [invRes]; exact Carbon.sepConj_left_comm _ _ _) hcode hfn0 hx2_3 hx8_3 hregs3 fun rb4 hx22_4 hregs4 => ?_
  have hx22_4' : rb4.x22 = pl.atomAddr atom.id + BitVec.ofNat 64 (2 + lit0.length) := by
    rw [hx22_4, add_off_1, show (1 + lit0.length) + 1 = 2 + lit0.length by omega]
  refine direct_fmt_step_68 vt.vtablePtr vt.writeStrFn rb rb4 cap invRes
    (vt.recv dataPtr (rem - lit0.length - b0)) postRecv dataPtr argsPtr atom (2 + lit0.length) 1
    (BitVec.ofNat 8 lit1.length) (bv8_ne0_of_pos hl1a hl1b) hcode htag1 hx22_4' hregs4
    fun rb5 hx2_5 hx8_5 hregs5 => ?_
  refine direct_fmt_lit_at_74 vt.vtablePtr vt.writeStrFn rb rb5 cap vt.stackNeed invRes
    (vt.recv dataPtr (rem - lit0.length - b0))
    (vt.recv dataPtr (rem - lit0.length - b0 - lit1.length)) postRecv
    dataPtr argsPtr (pl.atomAddr atom.id + BitVec.ofNat 64 (2 + lit0.length)) lit1 1 hsp hsp_b hcap112
    (by dsimp only [cap]; rw [Nat.add_sub_cancel_left]; exact Nat.le_max_right _ _)
    hl1b hlit1_bnd hcode hlit1
    (vt.hwrite_str dataPtr ((pl.atomAddr atom.id + BitVec.ofNat 64 (2 + lit0.length)) + 1#64) .discarded lit1
      (rem - lit0.length - b0) (by omega))
    hx2_5 hx8_5 hregs5 fun rb6 hx22_6 hregs6 => ?_
  have hx22_6' : rb6.x22 = pl.atomAddr atom.id + BitVec.ofNat 64 (3 + lit0.length + lit1.length) := by
    rw [hx22_6, add_off_lit, show (2 + lit0.length) + 1 + lit1.length = 3 + lit0.length + lit1.length by omega]
  refine direct_fmt_step_68 vt.vtablePtr vt.writeStrFn rb rb6 cap invRes
    (vt.recv dataPtr (rem - lit0.length - b0 - lit1.length)) postRecv
    dataPtr argsPtr atom (3 + lit0.length + lit1.length) 1 0xc0#8 (by decide)
    hcode htag_c0b hx22_6' hregs6 fun rb7 hx2_7 hx8_7 hregs7 => ?_
  refine direct_fmt_arg_at_74 vt.vtablePtr vt.writeStrFn rb rb7 cap argStack1 invRes argRes1
    (ptsTo argsPtr adq (args0Bs ++ args1Bs) ∗ argRes0)
    (ptsTo argsPtr adq args0Bs ∗ argRes0 ∗ argRes1)
    (vt.recv dataPtr (rem - lit0.length - b0 - lit1.length))
    (vt.recv dataPtr (rem - lit0.length - b0 - lit1.length - b1)) postRecv
    dataPtr argsPtr (pl.atomAddr atom.id + BitVec.ofNat 64 (3 + lit0.length + lit1.length))
    valPtr1 fmtFn1 adq 1 hsp hsp_b hcap112
    (by dsimp only [cap]; rw [Nat.add_sub_cancel_left]; exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
    (by decide) hargs16_al
    (by dsimp only [invRes]; rw [hargs_split, Carbon.sepConj_assoc, Carbon.sepConj_left_comm])
    (by dsimp only [invRes]; rw [Carbon.sepConj_comm argRes0, Carbon.sepConj_left_comm]) hcode hfn1 hx2_7 hx8_7 hregs7 fun rb8 hx22_8 hregs8 => ?_
  have hx22_8' : rb8.x22 = pl.atomAddr atom.id + BitVec.ofNat 64 (4 + lit0.length + lit1.length) := by
    rw [hx22_8, add_off_1, show (3 + lit0.length + lit1.length) + 1 = 4 + lit0.length + lit1.length by omega]
  by_cases h2nil : lit2 = []
  · subst h2nil
    have htag_end : ctx ⊢ ptsTo (pl.atomAddr atom.id + BitVec.ofNat 64 (4 + lit0.length + lit1.length)) .discarded [0x00#8] :=
      ro_slice hro (off := 4 + lit0.length + lit1.length) (len := 1) (by simp [hsz_eq, hsz_ge]; omega) hrel hsz (by
        rw [htpl, show 4 + lit0.length + lit1.length = (lit0.length + ((lit1.length + 1) + 2)) + 1 by omega]
        simp only [fmtTemplate2Bytes, fmtTemplateSuffix, List.cons_append, List.nil_append, List.append_assoc, List.drop]
        rw [drop_app]; dsimp only [List.drop]; rw [drop_app]; rfl)
    rw [show rem - lit0.length - b0 - lit1.length - b1 =
        rem - (lit0.length + b0 + lit1.length + b1 + ([] : List (BitVec 8)).length) by simp; omega]
    exact direct_fmt_end_68 vt.vtablePtr vt.writeStrFn rb rb8 cap invRes postRecv dataPtr argsPtr
      atom (4 + lit0.length + lit1.length) 2 hsp hsp_b hcap112 hcode htag_end hx22_8' hregs8
  · have hl2_pos : 1 ≤ lit2.length := by cases lit2 with | nil => exact absurd rfl h2nil | cons _ _ => simp
    have htag2 : ctx ⊢ ptsTo (pl.atomAddr atom.id + BitVec.ofNat 64 (4 + lit0.length + lit1.length))
        .discarded [BitVec.ofNat 8 lit2.length] :=
      ro_slice hro (off := 4 + lit0.length + lit1.length) (len := 1) (by simp [hsz_eq, hsz_ge, h2nil]; omega) hrel hsz (by
        rw [htpl, show 4 + lit0.length + lit1.length = (lit0.length + ((lit1.length + 1) + 2)) + 1 by omega]
        simp only [fmtTemplate2Bytes, fmtTemplateSuffix, List.cons_append, List.nil_append, List.append_assoc, List.drop]
        rw [drop_app]; dsimp only [List.drop]; simp [h2nil])
    have hlit2 : ctx ⊢ ptsTo ((pl.atomAddr atom.id + BitVec.ofNat 64 (4 + lit0.length + lit1.length)) + 1#64)
        .discarded lit2 := by
      rw [add_off_1, show (4 + lit0.length + lit1.length) + 1 = 5 + lit0.length + lit1.length by omega]
      exact ro_slice hro (off := 5 + lit0.length + lit1.length) (len := lit2.length)
        (by simp [hsz_eq, hsz_ge, h2nil]; omega) hrel hsz (by
          rw [htpl, show 5 + lit0.length + lit1.length = (lit0.length + ((lit1.length + 2) + 2)) + 1 by omega]
          simp only [fmtTemplate2Bytes, fmtTemplateSuffix, List.cons_append, List.nil_append, List.append_assoc, List.drop]
          rw [drop_app]; dsimp only [List.drop]; rw [drop_app]; simp [h2nil])
    have htag_end : ctx ⊢ ptsTo (pl.atomAddr atom.id + BitVec.ofNat 64 (5 + lit0.length + lit1.length + lit2.length))
        .discarded [0x00#8] :=
      ro_slice hro (off := 5 + lit0.length + lit1.length + lit2.length) (len := 1)
        (by simp [hsz_eq, hsz_ge, h2nil]; omega) hrel hsz (by
          rw [htpl, show 5 + lit0.length + lit1.length + lit2.length =
            (lit0.length + ((lit1.length + ((lit2.length + 0) + 2)) + 2)) + 1 by omega]
          simp only [fmtTemplate2Bytes, fmtTemplateSuffix, List.cons_append, List.nil_append, List.append_assoc, List.drop]
          rw [drop_app]; dsimp only [List.drop]; rw [drop_app]; simp [h2nil])
    have hlit2_bnd : ((pl.atomAddr atom.id + BitVec.ofNat 64 (4 + lit0.length + lit1.length)) + 1#64).toNat + lit2.length ≤ 2 ^ 64 :=
      rodata_off_lit_bnd hb48 (by simp [hsz_eq, hsz_ge, h2nil]; omega)
    refine direct_fmt_step_68 vt.vtablePtr vt.writeStrFn rb rb8 cap invRes
      (vt.recv dataPtr (rem - lit0.length - b0 - lit1.length - b1)) postRecv
      dataPtr argsPtr atom (4 + lit0.length + lit1.length) 2
      (BitVec.ofNat 8 lit2.length) (bv8_ne0_of_pos hl2_pos hl2b) hcode htag2 hx22_8' hregs8
      fun rb9 hx2_9 hx8_9 hregs9 => ?_
    have hws2 := vt.hwrite_str dataPtr
      ((pl.atomAddr atom.id + BitVec.ofNat 64 (4 + lit0.length + lit1.length)) + 1#64) .discarded lit2
      (rem - lit0.length - b0 - lit1.length - b1) (by omega)
    dsimp only [LinkExtSpqrFmt2.bfmtWriteStrSpec] at hws2
    rw [show rem - lit0.length - b0 - lit1.length - b1 - lit2.length =
        rem - (lit0.length + b0 + lit1.length + b1 + lit2.length) by omega] at hws2
    refine direct_fmt_lit_at_74 vt.vtablePtr vt.writeStrFn rb rb9 cap vt.stackNeed invRes
      (vt.recv dataPtr (rem - lit0.length - b0 - lit1.length - b1)) postRecv postRecv
      dataPtr argsPtr (pl.atomAddr atom.id + BitVec.ofNat 64 (4 + lit0.length + lit1.length)) lit2 2
      hsp hsp_b hcap112 (by dsimp only [cap]; rw [Nat.add_sub_cancel_left]; exact Nat.le_max_right _ _)
      hl2b hlit2_bnd hcode hlit2 hws2 hx2_9 hx8_9 hregs9 fun rb10 hx22_10 hregs10 => ?_
    have hx22_10' : rb10.x22 = pl.atomAddr atom.id + BitVec.ofNat 64 (5 + lit0.length + lit1.length + lit2.length) := by
      rw [hx22_10, add_off_lit, show (4 + lit0.length + lit1.length) + 1 + lit2.length =
        5 + lit0.length + lit1.length + lit2.length by omega]
    exact direct_fmt_end_68 vt.vtablePtr vt.writeStrFn rb rb10 cap invRes postRecv dataPtr argsPtr
      atom (5 + lit0.length + lit1.length + lit2.length) 2 hsp hsp_b hcap112 hcode htag_end hx22_10' hregs10

end LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt4b
