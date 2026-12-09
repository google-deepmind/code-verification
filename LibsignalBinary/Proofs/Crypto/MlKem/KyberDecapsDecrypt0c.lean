/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DotCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMem
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge1
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDeserS0
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import Lean
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base

/-!
# Kyber-1024 Decaps IND-CPA Decrypt Straight-Line Segment Helpers (`KyberDecapsDecrypt0c`)

Provides persistent-context extraction helpers, 4x`512`-B demotion helpers, and the straight-line
setup/copy segment steppers across `kyberDecapsNeonAtom` `+0x1958 .. +0x3918` (`step_dot_stu_setup`,
`step_inv_l2_setup`, `step_inv_l4_setup`, `step_w_pre`, `step_w_copy0`, `step_w_copy1`, and
`step_ser1_setup`) for `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt0c

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Entails MachineRegs Reaches SepPersistent SepProp
  ptsTo ptsTo_append ptsToU128 ptsToUninit regsOwn sepConj_mono_left sepConj_mono_right
)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement RODataAtomLoaded)
open CryptoGames.MLKEM (Poly16)
open LibsignalBinary.Generated.Crypto (
  cst16_off2140Atom cst16_off2150Atom cst16_off2160Atom cst16_off2170Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
  uninitSlots ptsToUninit_eq_uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (
  zetaAtom KyberDecapsRodataCtx
  cst16_off2140_word128 cst16_off2150_word128
  cst16_off2160_word128 cst16_off2170_word128
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMem (slots16 reaches_restore_slots16)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DotCommon (HybridZeroRegs)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (Kyber1024LoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0 (bind_regs with_subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0 (
  uninit_split_at ptsTo_merge_at reaches_demote_ptsTo
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge1 (
  shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_atomAddr_ne
  checkSubCodeAtom codeAtomLoaded_subAtom roDataAtomLoaded_shiftAtomPl_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDeserS0 (sp_off_va)

/-! ## 1. Persistent-Context, Pure, & Memory Helpers -/

theorem polyBounded16_mono {B1 B2 : Int} {p : Poly16}
    (hle : B1 ≤ B2) (h : PolyBounded16 B1 p) : PolyBounded16 B2 p :=
  ⟨h.1, fun i hi => ⟨by have := (h.2 i hi).1; omega, by have := (h.2 i hi).2; omega⟩⟩

theorem dup_ctx1 {C A1 R : SepProp} [SepPersistent C] (h1 : C ⊢ A1) :
    (C ∗ R) ⊢ (A1 ∗ (C ∗ R)) := by
  have hp : C ⊢ A1 ∗ C :=
    Entails.trans (Entails.of_eq (AtomSep.pers_dup C)) (sepConj_mono_left C h1)
  refine Entails.trans (sepConj_mono_left R hp) ?_; sep_perm

theorem dup_ctx2 {C A1 A2 R : SepProp} [SepPersistent C]
    (h1 : C ⊢ A1) (h2 : C ⊢ A2) :
    (C ∗ R) ⊢ (A1 ∗ A2 ∗ (C ∗ R)) := by
  refine Entails.trans (dup_ctx1 h2) ?_
  refine Entails.trans (sepConj_mono_right A2 (dup_ctx1 h1)) ?_; sep_perm

theorem dup_ctx3 {C A1 A2 A3 R : SepProp} [SepPersistent C]
    (h1 : C ⊢ A1) (h2 : C ⊢ A2) (h3 : C ⊢ A3) :
    (C ∗ R) ⊢ (A1 ∗ A2 ∗ A3 ∗ (C ∗ R)) := by
  refine Entails.trans (dup_ctx2 h2 h3) ?_
  refine Entails.trans (sepConj_mono_right A2 (sepConj_mono_right A3 (dup_ctx1 h1))) ?_; sep_perm

theorem kyberCtx_decaps_code (pl : LinkPlacement) :
    Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl := by
  dsimp only [Kyber1024LoadedCtx]; sep_cancel

theorem kyberCtx_decaps_rodata (pl : LinkPlacement) :
    Kyber1024LoadedCtx pl ⊢ KyberDecapsRodataCtx pl := by
  dsimp only [Kyber1024LoadedCtx]; sep_cancel

theorem kyberCtx_zeta (pl : LinkPlacement) :
    Kyber1024LoadedCtx pl ⊢ RODataAtomLoaded zetaAtom pl :=
  Entails.trans (kyberCtx_decaps_rodata pl) (by dsimp only [KyberDecapsRodataCtx]; sep_cancel)

theorem kyberCtx_cst2140 (pl : LinkPlacement) :
    Kyber1024LoadedCtx pl ⊢ RODataAtomLoaded cst16_off2140Atom pl :=
  Entails.trans (kyberCtx_decaps_rodata pl) (by dsimp only [KyberDecapsRodataCtx]; sep_cancel)

theorem kyberCtx_cst2150 (pl : LinkPlacement) :
    Kyber1024LoadedCtx pl ⊢ RODataAtomLoaded cst16_off2150Atom pl :=
  Entails.trans (kyberCtx_decaps_rodata pl) (by dsimp only [KyberDecapsRodataCtx]; sep_cancel)

theorem kyberCtx_cst2160 (pl : LinkPlacement) :
    Kyber1024LoadedCtx pl ⊢ RODataAtomLoaded cst16_off2160Atom pl :=
  Entails.trans (kyberCtx_decaps_rodata pl) (by dsimp only [KyberDecapsRodataCtx]; sep_cancel)

theorem kyberCtx_cst2170 (pl : LinkPlacement) :
    Kyber1024LoadedCtx pl ⊢ RODataAtomLoaded cst16_off2170Atom pl :=
  Entails.trans (kyberCtx_decaps_rodata pl) (by dsimp only [KyberDecapsRodataCtx]; sep_cancel)

theorem sp_off_align16 {spF : BitVec 64} (hsp_al : spF.toNat % 16 = 0)
    (hsp_va : spF.toNat + 34800 ≤ 2 ^ 64) (off : Nat)
    (hoff16 : off % 16 = 0) (hoff : off < 34800) :
    (spF + BitVec.ofNat 64 off).toNat % 16 = 0 := by
  have hoff_val : (BitVec.ofNat 64 off).toNat = off := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : spF.toNat + (BitVec.ofNat 64 off).toNat < 2 ^ 64 := by
    rw [hoff_val]; omega
  rw [BitVec.toNat_add_of_lt hlt, hoff_val]
  omega

private theorem leBytes128_zero_eq_replicate :
    leBytes128 0#128 = List.replicate 16 0#8 := by decide

private theorem slots16_zero_eq_ptsTo_replicate (sp : BitVec 64) :
    ∀ (off n : Nat), off + 16 * n ≤ 2 ^ 64 →
      slots16 sp off (List.replicate n 0#128) =
        ptsTo (sp + BitVec.ofNat 64 off) .full (List.replicate (16 * n) 0#8)
  | off, 0, _ => by simp [slots16, AtomSep.ptsTo_nil]
  | off, n + 1, hbnd => by
    dsimp only [List.replicate, slots16]
    rw [slots16_zero_eq_ptsTo_replicate sp (off + 16) n (by omega), leBytes128_zero_eq_replicate,
        show 16 * (n + 1) = 16 + 16 * n by omega, List.replicate_add]
    symm
    rw [ptsTo_append (by simp only [List.length_replicate]; omega), List.length_replicate,
        BitVec.add_assoc, ← BitVec.ofNat_add]

theorem demote_four_512 {onExit : ProcessOutcome → Prop}
    {pc base : BitVec 64} {off : Nat} (_hbnd : off + 0x800 ≤ 2 ^ 64)
    {b0 b1 b2 b3 : List (BitVec 8)}
    (h0 : b0.length = 512) (h1 : b1.length = 512) (h2 : b2.length = 512) (h3 : b3.length = 512)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc (ptsToUninit (base + BitVec.ofNat 64 off) 0x800 ∗ R) post) :
    Reaches onExit pc
      (ptsTo (base + BitVec.ofNat 64 off) .full b0 ∗
       ptsTo (base + BitVec.ofNat 64 (off + 0x200)) .full b1 ∗
       ptsTo (base + BitVec.ofNat 64 (off + 0x400)) .full b2 ∗
       ptsTo (base + BitVec.ofNat 64 (off + 0x600)) .full b3 ∗ R) post := by
  have hm01 := ptsTo_merge_at (base := base) (off := off) (dq := .full)
    (bs1 := b0) (bs2 := b1) (by rw [h0, h1]; omega)
  have hm23 := ptsTo_merge_at (base := base) (off := off + 0x400) (dq := .full)
    (bs1 := b2) (bs2 := b3) (by rw [h2, h3]; omega)
  have hm03 := ptsTo_merge_at (base := base) (off := off) (dq := .full)
    (bs1 := b0 ++ b1) (bs2 := b2 ++ b3) (by simp only [List.length_append, h0, h1, h2, h3]; omega)
  rw [h0] at hm01; rw [h2] at hm23
  rw [show off + (b0 ++ b1).length = off + 0x400 by simp [h0, h1]] at hm03
  refine reaches_demote_ptsTo (addr := base + BitVec.ofNat 64 off)
    (bs := (b0 ++ b1) ++ (b2 ++ b3)) (n := 0x800)
    (by simp [h0, h1, h2, h3])
    (by rw [← hm03, ← hm01, ← hm23]; sep_frame) hcont

/-! ## 2. Sub-Atoms & Straight-Line Segment Steppers (`+0x1958 .. +0x3918`) -/

open Lean Meta in
elab "kyber_slice_relocs%" ppSpace atomId:ident ppSpace startStx:num ppSpace lenStx:num : term => do
  let start := startStx.getNat
  let stop := start + lenStx.getNat
  let mut nm ← resolveGlobalConstNoOverload atomId
  for _ in [0 : 8] do
    let some (.const nm' _) := (← getConstInfo nm).value? | break
    nm := nm'
  let some val := (← getConstInfo nm).value? | throwError "kyber_slice_relocs%: `{nm}` has no value"
  let args := val.cleanupAnnotations.getAppArgs
  let mut cur := args[args.size - 1]!
  let mut kept : Array Expr := #[]
  while true do
    unless cur.isAppOfArity ``List.cons 3 do
      cur ← whnf cur
    if cur.isAppOfArity ``List.nil 1 then break
    unless cur.isAppOfArity ``List.cons 3 do
      throwError "kyber_slice_relocs%: unexpected list expr"
    let r := (cur.getArg! 1).cleanupAnnotations
    cur := cur.getArg! 2
    let rArgs := r.getAppArgs
    let some off := (rArgs[0]!).rawNatLit? <|> (← whnf rArgs[0]!).rawNatLit?
      | throwError "kyber_slice_relocs%: non-literal offset"
    if start ≤ off && off < stop then
      let r' := mkApp4 (mkConst ``AtomSep.ObjLink.RelocSite.mk)
        (mkNatLit (off - start)) rArgs[1]! rArgs[2]! rArgs[3]!
      kept := kept.push r'
  let siteTy := mkConst ``AtomSep.ObjLink.RelocSite
  let mut res := mkApp (mkConst ``List.nil [0]) siteTy
  let consFn := mkApp (mkConst ``List.cons [0]) siteTy
  for i in [0 : kept.size] do
    res := mkApp2 consFn kept[kept.size - 1 - i]! res
  return res

@[expose] def segDecDotPre : CodeAtom :=
  { id := { unit := "mlkem_kyber1024_seg", idx := 5210 }, align := 4
    bytes := kyber_slice_bytes% kyberDecapsNeonAtom 0x1958 0x0020
    relocs := kyber_slice_relocs% kyberDecapsNeonAtom 0x1958 0x0020 }
@[expose] def segDecDotFill : CodeAtom := subAtom 5211 (kyber_slice_bytes% kyberDecapsNeonAtom 0x1978 0x0144)
@[expose] def segDecWPre    : CodeAtom := subAtom 5212 (kyber_slice_bytes% kyberDecapsNeonAtom 0x3800 0x0024)
@[expose] def segDecWCopy0  : CodeAtom := subAtom 5213 (kyber_slice_bytes% kyberDecapsNeonAtom 0x38a4 0x0024)
@[expose] def segDecWCopy1  : CodeAtom := subAtom 5214 (kyber_slice_bytes% kyberDecapsNeonAtom 0x38cc 0x0014)
@[expose] def segDecInvL2Pre : CodeAtom :=
  { id := { unit := "mlkem_kyber1024_seg", idx := 5215 }, align := 4
    bytes := kyber_slice_bytes% kyberDecapsNeonAtom 0x1e6c 0x0030
    relocs := kyber_slice_relocs% kyberDecapsNeonAtom 0x1e6c 0x0030 }
@[expose] def segDecInvL4Pre : CodeAtom :=
  { id := { unit := "mlkem_kyber1024_seg", idx := 5216 }, align := 4
    bytes := kyber_slice_bytes% kyberDecapsNeonAtom 0x1f0c 0x0034
    relocs := kyber_slice_relocs% kyberDecapsNeonAtom 0x1f0c 0x0034 }
@[expose] def segDecSer1Pre : CodeAtom :=
  { id := { unit := "mlkem_kyber1024_seg", idx := 5217 }, align := 4
    bytes := kyber_slice_bytes% kyberDecapsNeonAtom 0x38e4 0x0034
    relocs := kyber_slice_relocs% kyberDecapsNeonAtom 0x38e4 0x0034 }

private theorem segDecDotPre_ok : checkSubCodeAtom kyberDecapsNeonAtom segDecDotPre 0x1958 = true := by
  decide +kernel
private theorem segDecDotFill_len : segDecDotFill.bytes.length = 0x0144 := rfl
private theorem segDecDotFill_norel : segDecDotFill.relocs = [] := rfl
private theorem segDecDotFill_al : Nat.max segDecDotFill.align 4 % 4 = 0 := rfl
private theorem segDecWPre_len : segDecWPre.bytes.length = 0x0024 := rfl
private theorem segDecWPre_norel : segDecWPre.relocs = [] := rfl
private theorem segDecWPre_al : Nat.max segDecWPre.align 4 % 4 = 0 := rfl
private theorem segDecWCopy0_len : segDecWCopy0.bytes.length = 0x0024 := rfl
private theorem segDecWCopy0_norel : segDecWCopy0.relocs = [] := rfl
private theorem segDecWCopy0_al : Nat.max segDecWCopy0.align 4 % 4 = 0 := rfl
private theorem segDecWCopy1_len : segDecWCopy1.bytes.length = 0x0014 := rfl
private theorem segDecWCopy1_norel : segDecWCopy1.relocs = [] := rfl
private theorem segDecWCopy1_al : Nat.max segDecWCopy1.align 4 % 4 = 0 := rfl
private theorem segDecInvL2Pre_ok : checkSubCodeAtom kyberDecapsNeonAtom segDecInvL2Pre 0x1e6c = true := by
  decide +kernel
private theorem segDecInvL4Pre_ok : checkSubCodeAtom kyberDecapsNeonAtom segDecInvL4Pre 0x1f0c = true := by
  decide +kernel
private theorem segDecSer1Pre_ok : checkSubCodeAtom kyberDecapsNeonAtom segDecSer1Pre 0x38e4 = true := by
  decide +kernel

private theorem movi8h_1024_eq :
    (0x04000400040004000400040004000400#128 : BitVec 128) = dup8x16 1024#16 := by decide

private theorem mvni8h_f2ff_eq :
    (0xf2fff2fff2fff2fff2fff2fff2fff2ff#128 : BitVec 128) = dup8x16 0xf2ff#16 := by decide

private theorem dup8h_62209_eq :
    (Arm64.mapSimdLanes true 16 0#128 fun _ =>
      BitVec.zeroExtend 128 (BitVec.zeroExtend 64 (BitVec.truncate 32 62209#64)) &&& 65535#128) =
    dup8x16 62209#16 := by
  dsimp only [Arm64.mapSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; decide

private theorem dup8h_3329_eq :
    (Arm64.mapSimdLanes true 16 0#128 fun _ =>
      BitVec.zeroExtend 128 (BitVec.zeroExtend 64 (BitVec.truncate 32 3329#64)) &&& 65535#128) =
    dup8x16 3329#16 := by
  dsimp only [Arm64.mapSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; decide

private theorem dup8h_1664_eq :
    (Arm64.mapSimdLanes true 16 0#128 fun _ =>
      BitVec.zeroExtend 128 (BitVec.zeroExtend 64 (BitVec.truncate 32 1664#64)) &&& 65535#128) =
    dup8x16 1664#16 := by
  dsimp only [Arm64.mapSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; decide

private theorem dup8h_fcc0_eq :
    (Arm64.mapSimdLanes true 16 0#128 fun _ =>
      BitVec.zeroExtend 128 (BitVec.zeroExtend 64 (BitVec.truncate 32 64704#64)) &&& 65535#128) =
    dup8x16 0xfcc0#16 := by
  dsimp only [Arm64.mapSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; decide

private theorem shiftAtomPl_resolve_atom (pl : LinkPlacement) {id subId : AtomSep.ObjLink.AtomId}
    (startOff : Nat) (addend : Int) (hne : id ≠ subId := by decide) :
    (shiftAtomPl pl kyberDecapsNeonAtom.id subId startOff).resolveTarget
        (.atom id 0) addend =
      pl.atomAddr id + BitVec.ofInt 64 addend := by
  simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase,
    shiftAtomPl_atomAddr_ne pl kyberDecapsNeonAtom.id subId id startOff hne]

theorem step_dot_stu_setup {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {rb : MachineRegs} {spF : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = spF → rb'.x29 = rb.x29 →
      rb'.x8 = 0#64 → rb'.x9 = spF + 0x7770#64 →
      rb'.x10 = pl.atomAddr zetaAtom.id + 134#64 →
      rb'.x11 = spF + 0x10c0#64 → rb'.x12 = 0xf301#64 →
      rb'.x13 = 0x0d01#64 → rb'.x14 = spF + 0x38e0#64 →
      rb'.x20 = rb.x20 ∧ rb'.x23 = rb.x23 ∧ rb'.x26 = rb.x26 →
      rb'.simd.v0 = 0#128 → HybridZeroRegs rb' →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x1abc#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb' ∗
          ptsTo (spF + 0x930#64) .full (List.replicate 208 0#8) ∗
          ptsToUninit (spF + 0x6f50#64) 512 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x1958#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗
        ptsToUninit (spF + 0x930#64) 208 ∗
        ptsToUninit (spF + 0x6f50#64) 512 ∗ R) post := by
  have hcode := kyberCtx_decaps_code pl
  let plPre := shiftAtomPl pl kyberDecapsNeonAtom.id segDecDotPre.id 0x1958
  have hcPre : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded segDecDotPre plPre :=
    Entails.trans hcode (codeAtomLoaded_subAtom segDecDotPre_ok)
  have hzPre : Kyber1024LoadedCtx pl ⊢ RODataAtomLoaded zetaAtom plPre := by
    dsimp only [plPre]; rw [roDataAtomLoaded_shiftAtomPl_eq (datom := zetaAtom)]
    exact kyberCtx_zeta pl
  rw [show pl.atomAddr kyberDecapsNeonAtom.id + 0x1958#64 =
      plPre.atomAddr segDecDotPre.id + 0#64 by
    dsimp only [plPre]; rw [shiftAtomPl_atomAddr_self, BitVec.add_zero]]
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecDotPre plPre ∗ RODataAtomLoaded zetaAtom plPre ∗ regsOwn rb ∗
      (Kyber1024LoadedCtx pl ∗ ptsToUninit (spF + 0x930#64) 208 ∗
        ptsToUninit (spF + 0x6f50#64) 512 ∗ R))
    (by refine Entails.trans (dup_ctx2 hcPre hzPre) ?_; sep_perm) ?_
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30,
    sp, pstate, fpsr, simd⟩
  dsimp only at hsp; subst hsp; cases simd
  mlkem_chunk_steps (maxChunks := 2) to 0x0020
  apply bind_regs; intro rbA hrbA
  rw [show plPre.atomAddr segDecDotPre.id + 0x0020#64 =
      pl.atomAddr kyberDecapsNeonAtom.id + 0x1978#64 by
    dsimp only [plPre]; rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl]
  have hdrop : (CodeAtomLoaded segDecDotPre plPre ∗ regsOwn rbA ∗ RODataAtomLoaded zetaAtom plPre ∗
      (Kyber1024LoadedCtx pl ∗ ptsToUninit (sp + 0x930#64) 208 ∗
        ptsToUninit (sp + 0x6f50#64) 512 ∗ R)) ⊢
      (Kyber1024LoadedCtx pl ∗ (regsOwn rbA ∗ ptsToUninit (sp + 0x930#64) 208 ∗
        ptsToUninit (sp + 0x6f50#64) 512 ∗ R)) := by
    refine Entails.trans (by sep_perm : _ ⊢ CodeAtomLoaded segDecDotPre plPre ∗
      (RODataAtomLoaded zetaAtom plPre ∗
        (Kyber1024LoadedCtx pl ∗ (regsOwn rbA ∗ ptsToUninit (sp + 0x930#64) 208 ∗
          ptsToUninit (sp + 0x6f50#64) 512 ∗ R)))) ?_
    exact Entails.trans (AtomSep.sepConj_elim_right _ _) (AtomSep.sepConj_elim_right _ _)
  refine Reaches.mono_pre hdrop ?_
  have hsub : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecDotFill (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 0x1978)) :=
    codeAtomLoaded_subslice_noRelocs (start := 0x1978) (len := 0x0144)
      kyberDecapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)
  refine with_subAtom hcode hsub ?_
  generalize hplSub : shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 0x1978) = plSub
  have hs930 : ptsToUninit (sp + 0x930#64) 208 = uninitSlots sp 0x930 16 13 :=
    ptsToUninit_eq_uninitSlots sp 0x930 16 13 (by decide)
  have hs6f50 : ptsToUninit (sp + 0x6f50#64) 512 = uninitSlots sp 0x6f50 16 32 :=
    ptsToUninit_eq_uninitSlots sp 0x6f50 16 32 (by decide)
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecDotFill plSub ∗ regsOwn rbA ∗
      uninitSlots sp 0x6f50 16 32 ∗ uninitSlots sp 0x930 16 13 ∗ (Kyber1024LoadedCtx pl ∗ R))
    (by sep_rw [hs930]; sep_rw [hs6f50]; sep_frame) ?_
  subst hrbA
  dsimp only [uninitSlots]; simp only [Nat.reduceAdd, AtomSep.sepConj_emp]
  sym_kyber_seg segDecDotFill segDecDotFill_len segDecDotFill_norel segDecDotFill_al to 0x0144
  apply bind_regs; intro rb' hrb'
  subst hplSub
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 0x1978)).atomAddr
      segDecDotFill.id + 0x0144#64 = pl.atomAddr kyberDecapsNeonAtom.id + 0x1abc#64 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre
    (P' := slots16 sp 0x6f50 (List.replicate 32 0#128) ∗
      (slots16 sp 0x930 (List.replicate 13 0#128) ∗
        Kyber1024LoadedCtx pl ∗ regsOwn rb' ∗ R))
    (by dsimp only [List.replicate, slots16]; simp only [Nat.reduceAdd, AtomSep.sepConj_emp]; sep_frame) ?_
  refine reaches_restore_slots16 0x6f50 (List.replicate 32 0#128) (by decide) ?_
  rw [slots16_zero_eq_ptsTo_replicate sp 0x930 13 (by decide)]
  refine Reaches.mono_pre (by sep_frame)
    (hcont rb' (by subst hrb'; rfl) (by subst hrb'; rfl)
      (by subst hrb'; rfl) (by subst hrb'; rfl)
      (by subst hrb'; dsimp only [plPre]; rw [shiftAtomPl_resolve_atom]; rfl)
      (by subst hrb'; rfl)
      (by subst hrb'; rfl) (by subst hrb'; rfl)
      (by subst hrb'; rfl)
      (by subst hrb'; exact ⟨rfl, rfl, rfl⟩)
      (by subst hrb'; rfl)
      (by subst hrb'; unfold HybridZeroRegs; dsimp only;
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))

theorem step_inv_l2_setup {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {rb : MachineRegs} {spF : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = spF → rb'.x29 = rb.x29 →
      rb'.x8 = 0#64 → rb'.x9 = pl.atomAddr zetaAtom.id + 248#64 →
      rb'.x10 = spF + 0x6f50#64 →
      rb'.x11.truncate 16 = 20159#16 → rb'.x12.truncate 16 = 62209#16 →
      rb'.x13.truncate 16 = 3329#16 →
      rb'.x20 = rb.x20 ∧ rb'.x23 = rb.x23 ∧ rb'.x26 = rb.x26 →
      rb'.simd.v0 = dup8x16 1024#16 → rb'.simd.v1 = dup8x16 0xf2ff#16 →
      rb'.simd.v16 = 0x01000100050405040302030207060706#128 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x1e9c#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb' ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x1e6c#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ R) post := by
  let plSub := shiftAtomPl pl kyberDecapsNeonAtom.id segDecInvL2Pre.id 0x1e6c
  have hcSub : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded segDecInvL2Pre plSub :=
    Entails.trans (kyberCtx_decaps_code pl) (codeAtomLoaded_subAtom segDecInvL2Pre_ok)
  have hc2140 : Kyber1024LoadedCtx pl ⊢ RODataAtomLoaded cst16_off2140Atom plSub := by
    dsimp only [plSub]; rw [roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off2140Atom)]
    exact kyberCtx_cst2140 pl
  have hzSub : Kyber1024LoadedCtx pl ⊢ RODataAtomLoaded zetaAtom plSub := by
    dsimp only [plSub]; rw [roDataAtomLoaded_shiftAtomPl_eq (datom := zetaAtom)]
    exact kyberCtx_zeta pl
  rw [show pl.atomAddr kyberDecapsNeonAtom.id + 0x1e6c#64 =
      plSub.atomAddr segDecInvL2Pre.id + 0#64 by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_zero]]
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecInvL2Pre plSub ∗
      RODataAtomLoaded cst16_off2140Atom plSub ∗ RODataAtomLoaded zetaAtom plSub ∗
      regsOwn rb ∗ (Kyber1024LoadedCtx pl ∗ R))
    (by refine Entails.trans (dup_ctx3 hcSub hc2140 hzSub) ?_; sep_perm) ?_
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30,
    sp, pstate, fpsr, simd⟩
  dsimp only at hsp; subst hsp; cases simd
  mlkem_chunk_steps (maxChunks := 2) to 0x0030
  simp only [cst16_off2140_word128]
  apply bind_regs; intro rb' hrb'
  rw [show plSub.atomAddr segDecInvL2Pre.id + 0x0030#64 =
      pl.atomAddr kyberDecapsNeonAtom.id + 0x1e9c#64 by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb' ∗ R)
    (by
      refine Entails.trans (by sep_perm : _ ⊢ CodeAtomLoaded segDecInvL2Pre plSub ∗
        (RODataAtomLoaded cst16_off2140Atom plSub ∗
          (RODataAtomLoaded zetaAtom plSub ∗ (Kyber1024LoadedCtx pl ∗ regsOwn rb' ∗ R)))) ?_
      refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
      exact Entails.trans (AtomSep.sepConj_elim_right _ _) (AtomSep.sepConj_elim_right _ _)) ?_
  exact hcont rb' (by subst hrb'; rfl) (by subst hrb'; rfl)
    (by subst hrb'; rfl)
    (by subst hrb'; dsimp only [plSub]; rw [shiftAtomPl_resolve_atom]; rfl)
    (by subst hrb'; rfl)
    (by subst hrb'; dsimp only; decide) (by subst hrb'; dsimp only; decide) (by subst hrb'; dsimp only; decide)
    (by subst hrb'; exact ⟨rfl, rfl, rfl⟩)
    (by subst hrb'; exact movi8h_1024_eq) (by subst hrb'; exact mvni8h_f2ff_eq)
    (by subst hrb'; rfl)

theorem step_inv_l4_setup {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {rb : MachineRegs} {spF x880Val : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0) (hsp_va : spF.toNat + 34800 ≤ 2 ^ 64)
    (hv16 : rb.simd.v16 = 0x01000100050405040302030207060706#128)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = spF → rb'.x29 = rb.x29 →
      rb'.x8 = 0#64 → rb'.x9 = pl.atomAddr zetaAtom.id + 124#64 →
      rb'.x10 = spF + 0x6f50#64 → rb'.x24 = x880Val →
      rb'.x20 = rb.x20 ∧ rb'.x23 = rb.x23 ∧ rb'.x26 = rb.x26 →
      rb'.simd.v0 = dup8x16 62209#16 → rb'.simd.v1 = dup8x16 3329#16 →
      rb'.simd.v7 = 0x01000100010001000302030203020302#128 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x1f40#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb' ∗
          ptsTo (spF + 0xa0#64) .full (leBytes128 0x01000100050405040302030207060706#128) ∗
          ptsToUninit (spF + 0x880#64) 8 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x1f0c#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗
        ptsToUninit (spF + 0xa0#64) 16 ∗
        ptsTo (spF + 0x880#64) .full (leBytes64 x880Val) ∗ R) post := by
  have _ha0_al := sp_off_align16 hsp_al hsp_va 0xa0 (by decide) (by decide)
  have _ha0_va := sp_off_va hsp_va 0xa0 16 (by decide)
  let plSub := shiftAtomPl pl kyberDecapsNeonAtom.id segDecInvL4Pre.id 0x1f0c
  have hcSub : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded segDecInvL4Pre plSub :=
    Entails.trans (kyberCtx_decaps_code pl) (codeAtomLoaded_subAtom segDecInvL4Pre_ok)
  have hc2150 : Kyber1024LoadedCtx pl ⊢ RODataAtomLoaded cst16_off2150Atom plSub := by
    dsimp only [plSub]; rw [roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off2150Atom)]
    exact kyberCtx_cst2150 pl
  have hzSub : Kyber1024LoadedCtx pl ⊢ RODataAtomLoaded zetaAtom plSub := by
    dsimp only [plSub]; rw [roDataAtomLoaded_shiftAtomPl_eq (datom := zetaAtom)]
    exact kyberCtx_zeta pl
  rw [show pl.atomAddr kyberDecapsNeonAtom.id + 0x1f0c#64 =
      plSub.atomAddr segDecInvL4Pre.id + 0#64 by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_zero]]
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecInvL4Pre plSub ∗
      RODataAtomLoaded cst16_off2150Atom plSub ∗ RODataAtomLoaded zetaAtom plSub ∗
      regsOwn rb ∗ ptsToUninit (spF + 0xa0#64) 16 ∗
      ptsTo (spF + 0x880#64) .full (leBytes64 x880Val) ∗ (Kyber1024LoadedCtx pl ∗ R))
    (by refine Entails.trans (dup_ctx3 hcSub hc2150 hzSub) ?_; sep_perm) ?_
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30,
    sp, pstate, fpsr, simd⟩
  dsimp only at hsp hv16; subst hsp; cases simd; dsimp only at hv16; subst hv16
  mlkem_chunk_steps (maxChunks := 2) to 0x0034
  simp only [cst16_off2150_word128]
  apply bind_regs; intro rb' hrb'
  rw [show plSub.atomAddr segDecInvL4Pre.id + 0x0034#64 =
      pl.atomAddr kyberDecapsNeonAtom.id + 0x1f40#64 by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl]
  refine reaches_demote_ptsTo (addr := sp + 0x880#64) (bs := leBytes64 x880Val) (n := 8)
    (AtomSep.Pure.leBytes64_length x880Val) (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb' ∗
      (ptsTo (sp + 0xa0#64) .full (leBytes128 0x01000100050405040302030207060706#128) ∗
        ptsToUninit (sp + 0x880#64) 8 ∗ R))
    (by
      refine Entails.trans (by sep_perm : _ ⊢ CodeAtomLoaded segDecInvL4Pre plSub ∗
        (RODataAtomLoaded cst16_off2150Atom plSub ∗
          (RODataAtomLoaded zetaAtom plSub ∗
            (Kyber1024LoadedCtx pl ∗ regsOwn rb' ∗
              (ptsTo (sp + 0xa0#64) .full (leBytes128 0x01000100050405040302030207060706#128) ∗
                ptsToUninit (sp + 0x880#64) 8 ∗ R))))) ?_
      refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
      exact Entails.trans (AtomSep.sepConj_elim_right _ _) (AtomSep.sepConj_elim_right _ _)) ?_
  refine Reaches.mono_pre (by sep_frame)
    (hcont rb' (by subst hrb'; rfl) (by subst hrb'; rfl)
      (by subst hrb'; rfl)
      (by subst hrb'; dsimp only [plSub]; rw [shiftAtomPl_resolve_atom]; rfl)
      (by subst hrb'; rfl)
      (by subst hrb'; rfl)
      (by subst hrb'; exact ⟨rfl, rfl, rfl⟩)
      (by subst hrb'; exact dup8h_62209_eq) (by subst hrb'; exact dup8h_3329_eq)
      (by subst hrb'; rfl))

theorem step_w_pre {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {rb : MachineRegs} {spF : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = spF → rb'.x29 = rb.x29 →
      rb'.x8 = 0#64 → rb'.x9.truncate 16 = 1441#16 → rb'.x10.truncate 16 = 55457#16 →
      rb'.x11 = spF + 0x6750#64 → rb'.x19 = rb.x19 →
      rb'.x20 = rb.x20 ∧ rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧ rb'.x26 = rb.x26 →
      rb'.simd.v5 = dup8x16 3329#16 → rb'.simd.v6 = dup8x16 20159#16 →
      rb'.simd.v7 = dup8x16 1024#16 → rb'.simd.v16 = dup8x16 0xf2ff#16 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x3824#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb' ∗
          ptsToUninit (spF + 0x990#64) 16 ∗
          ptsToUninit (spF + 0x9e0#64) 16 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x3800#64)
      (Kyber1024LoadedCtx pl ∗ (regsOwn rb ∗
        ptsToU128 (spF + 0x990#64) .full (dup8x16 20159#16) ∗
        ptsToU128 (spF + 0x9e0#64) .full (dup8x16 3329#16) ∗ R)) post := by
  have hcode := kyberCtx_decaps_code pl
  have hsub : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecWPre (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 0x3800)) :=
    codeAtomLoaded_subslice_noRelocs (start := 0x3800) (len := 0x0024)
      kyberDecapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)
  refine with_subAtom hcode hsub ?_
  generalize hplSub : shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 0x3800) = plSub
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30,
    sp, pstate, fpsr, simd⟩
  dsimp only at hsp; subst hsp; cases simd
  dsimp only [ptsToU128]
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecWPre plSub ∗ regsOwn _ ∗
      ptsTo (sp + 0x990#64) .full (leBytes128 (dup8x16 20159#16)) ∗
      ptsTo (sp + 0x9e0#64) .full (leBytes128 (dup8x16 3329#16)) ∗ (Kyber1024LoadedCtx pl ∗ R))
    (by sep_frame) ?_
  sym_kyber_seg segDecWPre segDecWPre_len segDecWPre_norel segDecWPre_al to 0x0024
  subst hplSub
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 0x3800)).atomAddr
      segDecWPre.id + 0x0024#64 = pl.atomAddr kyberDecapsNeonAtom.id + 0x3824#64 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine reaches_demote_ptsTo (addr := sp + 0x990#64) (bs := leBytes128 (dup8x16 20159#16)) (n := 16)
    (AtomSep.Pure.leBytes128_length _) (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine reaches_demote_ptsTo (addr := sp + 0x9e0#64) (bs := leBytes128 (dup8x16 3329#16)) (n := 16)
    (AtomSep.Pure.leBytes128_length _) (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn _ ∗
      (ptsToUninit (sp + 0x990#64) 16 ∗ ptsToUninit (sp + 0x9e0#64) 16 ∗ R))
    (by sep_frame) ?_
  apply bind_regs; intro rb' hrb'
  refine Reaches.mono_pre (by sep_frame)
    (hcont rb' (by subst hrb'; rfl) (by subst hrb'; rfl)
      (by subst hrb'; rfl) (by subst hrb'; dsimp only; decide) (by subst hrb'; dsimp only; decide)
      (by subst hrb'; rfl) (by subst hrb'; rfl)
      (by subst hrb'; exact ⟨rfl, rfl, rfl, rfl⟩)
      (by subst hrb'; rfl) (by subst hrb'; rfl)
      (by subst hrb'; exact movi8h_1024_eq) (by subst hrb'; exact mvni8h_f2ff_eq))

theorem step_w_copy0 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {rb : MachineRegs} {spF : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = spF → rb'.x29 = rb.x29 →
      rb'.x0 = spF + 0x6f50#64 → rb'.x1 = spF + 0x38e0#64 → rb'.x2 = 0x200#64 →
      rb'.x19 = spF + 0x6f50#64 → rb'.x21 = spF + 0x38e0#64 →
      rb'.x20 = rb.x20 ∧ rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧ rb'.x26 = rb.x26 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x38c8#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb' ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x38a4#64)
      (Kyber1024LoadedCtx pl ∗ (regsOwn rb ∗ R)) post := by
  have hcode := kyberCtx_decaps_code pl
  have hsub : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecWCopy0 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 0x38a4)) :=
    codeAtomLoaded_subslice_noRelocs (start := 0x38a4) (len := 0x0024)
      kyberDecapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)
  refine with_subAtom hcode hsub ?_
  generalize hplSub : shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 0x38a4) = plSub
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30,
    sp, pstate, fpsr, simd⟩
  dsimp only at hsp; subst hsp; cases simd
  refine Reaches.mono_pre (P' := CodeAtomLoaded segDecWCopy0 plSub ∗ regsOwn _ ∗ (Kyber1024LoadedCtx pl ∗ R))
    (by sep_frame) ?_
  sym_kyber_seg segDecWCopy0 segDecWCopy0_len segDecWCopy0_norel segDecWCopy0_al to 0x0024
  subst hplSub
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 0x38a4)).atomAddr
      segDecWCopy0.id + 0x0024#64 = pl.atomAddr kyberDecapsNeonAtom.id + 0x38c8#64 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre (P' := Kyber1024LoadedCtx pl ∗ regsOwn _ ∗ R) (by sep_frame) ?_
  apply bind_regs; intro rb' hrb'
  exact hcont rb' (by subst hrb'; rfl) (by subst hrb'; rfl)
    (by subst hrb'; rfl) (by subst hrb'; rfl)
    (by subst hrb'; rfl) (by subst hrb'; rfl)
    (by subst hrb'; rfl)
    (by subst hrb'; exact ⟨rfl, rfl, rfl, rfl⟩)

theorem step_w_copy1 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {rb : MachineRegs} {spF : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = spF → rb'.x29 = rb.x29 →
      rb'.x0 = spF + 0x38e0#64 → rb'.x1 = spF + 0x6f50#64 → rb'.x2 = 0x200#64 →
      rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧
      rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧ rb'.x26 = rb.x26 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x38e0#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb' ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x38cc#64)
      (Kyber1024LoadedCtx pl ∗ (regsOwn rb ∗ R)) post := by
  have hcode := kyberCtx_decaps_code pl
  have hsub : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecWCopy1 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 0x38cc)) :=
    codeAtomLoaded_subslice_noRelocs (start := 0x38cc) (len := 0x0014)
      kyberDecapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)
  refine with_subAtom hcode hsub ?_
  generalize hplSub : shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 0x38cc) = plSub
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30,
    sp, pstate, fpsr, simd⟩
  dsimp only at hsp; subst hsp; cases simd
  refine Reaches.mono_pre (P' := CodeAtomLoaded segDecWCopy1 plSub ∗ regsOwn _ ∗ (Kyber1024LoadedCtx pl ∗ R))
    (by sep_frame) ?_
  sym_kyber_seg segDecWCopy1 segDecWCopy1_len segDecWCopy1_norel segDecWCopy1_al to 0x0014
  subst hplSub
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 0x38cc)).atomAddr
      segDecWCopy1.id + 0x0014#64 = pl.atomAddr kyberDecapsNeonAtom.id + 0x38e0#64 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre (P' := Kyber1024LoadedCtx pl ∗ regsOwn _ ∗ R) (by sep_frame) ?_
  apply bind_regs; intro rb' hrb'
  exact hcont rb' (by subst hrb'; rfl) (by subst hrb'; rfl)
    (by subst hrb'; rfl) (by subst hrb'; rfl)
    (by subst hrb'; rfl) (by subst hrb'; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem step_ser1_setup {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {rb : MachineRegs} {spF : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0) (hsp_va : spF.toNat + 34800 ≤ 2 ^ 64)
    (hx19 : rb.x19 = spF + 0x6f50#64) (hx21 : rb.x21 = spF + 0x38e0#64)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = spF → rb'.x29 = rb.x29 →
      rb'.x8 = 0#64 → rb'.x9 = (spF + 0x38e0#64) + 16#64 → rb'.x19 = spF + 0x6f50#64 →
      rb'.x20 = rb.x20 ∧ rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧ rb'.x26 = rb.x26 →
      rb'.simd.v0 = dup8x16 1664#16 → rb'.simd.v1 = dup8x16 0xfcc0#16 →
      rb'.simd.v2 = 0xfff8fff7fff6fff5fff4fff3fff2fff1#128 →
      rb'.simd.v3 = 0x00800040002000100008000400020001#128 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x3918#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb' ∗
          ptsToUninit (spF + 0x6f50#64) 32 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x38e4#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗
        ptsToUninit (spF + 0x6f50#64) 32 ∗ R) post := by
  have _h6f50_al := sp_off_align16 hsp_al hsp_va 0x6f50 (by decide) (by decide)
  have _h6f60_al := sp_off_align16 hsp_al hsp_va 0x6f60 (by decide) (by decide)
  have _h6f50_va := sp_off_va hsp_va 0x6f50 16 (by decide)
  have _h6f60_va := sp_off_va hsp_va 0x6f60 16 (by decide)
  have hs6f50 := uninit_split_at spF 0x6f50 16 16
  let plSub := shiftAtomPl pl kyberDecapsNeonAtom.id segDecSer1Pre.id 0x38e4
  have hcSub : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded segDecSer1Pre plSub :=
    Entails.trans (kyberCtx_decaps_code pl) (codeAtomLoaded_subAtom segDecSer1Pre_ok)
  have hc2160 : Kyber1024LoadedCtx pl ⊢ RODataAtomLoaded cst16_off2160Atom plSub := by
    dsimp only [plSub]; rw [roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off2160Atom)]
    exact kyberCtx_cst2160 pl
  have hc2170 : Kyber1024LoadedCtx pl ⊢ RODataAtomLoaded cst16_off2170Atom plSub := by
    dsimp only [plSub]; rw [roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off2170Atom)]
    exact kyberCtx_cst2170 pl
  rw [show pl.atomAddr kyberDecapsNeonAtom.id + 0x38e4#64 =
      plSub.atomAddr segDecSer1Pre.id + 0#64 by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_zero]]
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecSer1Pre plSub ∗
      RODataAtomLoaded cst16_off2160Atom plSub ∗ RODataAtomLoaded cst16_off2170Atom plSub ∗
      regsOwn rb ∗ ptsToUninit (spF + 0x6f50#64) 16 ∗ ptsToUninit (spF + 0x6f60#64) 16 ∗
      (Kyber1024LoadedCtx pl ∗ R))
    (by
      rw [hs6f50]
      refine Entails.trans (dup_ctx3 hcSub hc2160 hc2170) ?_
      sep_perm) ?_
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30,
    sp, pstate, fpsr, simd⟩
  dsimp only at hsp hx19 hx21; subst hsp hx19 hx21; cases simd
  mlkem_chunk_steps (maxChunks := 2) to 0x0034
  simp only [cst16_off2160_word128, cst16_off2170_word128]
  apply bind_regs; intro rb' hrb'
  rw [show plSub.atomAddr segDecSer1Pre.id + 0x0034#64 =
      pl.atomAddr kyberDecapsNeonAtom.id + 0x3918#64 by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl]
  refine reaches_demote_ptsTo (addr := sp + 0x6f50#64) (bs := leBytes128 0#128) (n := 16)
    (AtomSep.Pure.leBytes128_length _) (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine reaches_demote_ptsTo (addr := sp + 0x6f60#64) (bs := leBytes128 0#128) (n := 16)
    (AtomSep.Pure.leBytes128_length _) (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb' ∗ (ptsToUninit (sp + 0x6f50#64) 32 ∗ R))
    (by
      sep_rw [← hs6f50]
      refine Entails.trans (by sep_perm : _ ⊢ CodeAtomLoaded segDecSer1Pre plSub ∗
        (RODataAtomLoaded cst16_off2160Atom plSub ∗
          (RODataAtomLoaded cst16_off2170Atom plSub ∗
            (Kyber1024LoadedCtx pl ∗ regsOwn rb' ∗ (ptsToUninit (sp + 0x6f50#64) 32 ∗ R))))) ?_
      refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
      exact Entails.trans (AtomSep.sepConj_elim_right _ _) (AtomSep.sepConj_elim_right _ _)) ?_
  refine Reaches.mono_pre (by sep_frame)
    (hcont rb' (by subst hrb'; rfl) (by subst hrb'; rfl)
      (by subst hrb'; rfl) (by subst hrb'; dsimp only; rw [BitVec.add_assoc]; rfl) (by subst hrb'; rfl)
      (by subst hrb'; exact ⟨rfl, rfl, rfl, rfl⟩)
      (by subst hrb'; exact dup8h_1664_eq) (by subst hrb'; exact dup8h_fcc0_eq)
      (by subst hrb'; rfl) (by subst hrb'; rfl))

end LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt0c
