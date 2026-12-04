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
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPanicHookFmt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPanicHookFmt3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol2a1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol2b1 -- proof-setup: allow-public-import
public import GeneratedLean.RuntimeAtoms -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms

/-!
# Direct `pad_integral`, `<u8>`, `NonZero<u8>`, & `DeviceId` `Display::fmt` (`Cli.LinkExtProtocol2b`)

Verifies `Formatter::pad_integral`, `Runtime`'s `<u8 as Display>::fmt`, `Protocol`'s
`NonZero<u8>::fmt`, and `DeviceId::fmt` under `directWriteStrSpec` / `directFmtArgSpec` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtProtocol2b

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk Reaches Entails
  regsOwn StackBelow ptsTo ptsToUninit ptsToU8 emp
  ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
  sepConj_assoc sepConj_comm sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_elim_left
  pure_sepConj_elim_left pure_sepConj_intro_left sepExists_elim pers_dup
  bupd_intro bupd_frame_l bupd_frame_r roDataAtomLoaded_extract_slice
)
open Carbon.ObjLink (
  CodeAtom ObjDataAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_bounds
)
open VerifiedLibraries.RustStd (
  defaultFmtFlags formatterBytes writePrefixSpec write_prefix_atom_ok
  rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom
  rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom
  lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom
)
open VerifiedLibraries.RustStd.Pure (
  decDigitsLut decDigitsLut_pair twoDigitsAscii digitAscii
  formatDecimalNat_10_to_99 formatDecimalNat_100_to_999
)
open LibsignalBinary.Generated.Protocol (str1_1_off62Atom)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (
  PanicHookPlacement PanicHookLoadedCtx PanicHookChunk4 PanicHookChunk5
)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore)
open LibsignalBinary.Proofs.Protocol.Placement2 (
  ProtocolPlacement2 ProtocolFmtAndErrRoCtx displayU8Sym
  nonZeroU8FmtAtom deviceIdFmtAtom deviceIdFmtSym protocolFmtRo_to_str_off62
)
open LibsignalBinary.Proofs.Cli.LinkPanicHookFmt1 (intro_pure_in_tail_pre step_atom_jump_br)
open LibsignalBinary.Proofs.Cli.LinkPanicHookFmt3 (fmtWriteOneCbSpec fmt_write_one_cb_sym_ok)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol2a1 (reaches_pure_4th)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol2b1 (
  directWriteStrSpec directFmtArgSpec directFmtArg_to_oneCb
)

abbrev runtimeU8DisplayAtom : CodeAtom :=
  LibsignalBinary.Generated.Runtime.rNvXNtNtNtCs2kXltWtc1W_4core3fmt3num3imphNtB6_7Display3fmtAtom

/-! ## 1. Direct `Formatter::pad_integral` (`defaultFmtFlags`, `0#16`, `0#16`) -/

@[expose] def directPadIntegralSpec (wsStackNeed : Nat) (preRecv postRecv : SepProp)
    (fmtPtr dataPtr vtablePtr digitsPtr : BitVec 64) (ddq : Dfrac) (digits : List (BitVec 8)) :
    AbiSpec where
  stackNeed := Nat.max 160 wsStackNeed
  pre := fun rb =>
    ⌜rb.x0 = fmtPtr ∧ rb.x1.truncate 32 = 1#32 ∧ rb.x3 = 0#64 ∧
      rb.x4 = digitsPtr ∧ rb.x5 = BitVec.ofNat 64 digits.length ∧
      fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      digitsPtr.toNat + digits.length ≤ 2 ^ 64⌝ ∗
    ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
    ptsTo digitsPtr ddq digits ∗ preRecv
  post := fun _ rb' =>
    ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
    ptsTo digitsPtr ddq digits ∗ ⌜rb'.x0.truncate 32 = 0#32⌝ ∗ postRecv

@[simp] theorem directPadIntegralSpec_frameX16 (n : Nat) (pr qr : SepProp)
    (fp dp vtp dgp : BitVec 64) (ddq : Dfrac) (ds : List (BitVec 8)) :
    (directPadIntegralSpec n pr qr fp dp vtp dgp ddq ds).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem directPadIntegralSpec_frameX30 (n : Nat) (pr qr : SepProp)
    (fp dp vtp dgp : BitVec 64) (ddq : Dfrac) (ds : List (BitVec 8)) :
    (directPadIntegralSpec n pr qr fp dp vtp dgp ddq ds).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem stack_off_48 (s : BitVec 64) : s + 32#64 + 16#64 = s + 48#64 := by rw [BitVec.add_assoc]; rfl
private theorem stack_off_64 (s : BitVec 64) : s + 48#64 + 16#64 = s + 64#64 := by rw [BitVec.add_assoc]; rfl
private theorem stack_off_80 (s : BitVec 64) : s + 64#64 + 16#64 = s + 80#64 := by rw [BitVec.add_assoc]; rfl
private theorem stack_off_96 (s : BitVec 64) : s + 80#64 + 16#64 = s + 96#64 := by rw [BitVec.add_assoc]; rfl
@[local simp] private theorem formatterBytes_read0 (d v : BitVec 64) (fl : BitVec 32) (w p : BitVec 16) :
    word64OfBytesLE (Carbon.Pure.readSlice (formatterBytes d v fl w p) 0 16) 0 = d := by
  change word64OfBytesLE (leBytes64 d ++ leBytes64 v) 0 = d; simp
@[local simp] private theorem formatterBytes_read8 (d v : BitVec 64) (fl : BitVec 32) (w p : BitVec 16) :
    word64OfBytesLE (Carbon.Pure.readSlice (formatterBytes d v fl w p) 0 16) 8 = v := by
  change word64OfBytesLE (leBytes64 d ++ leBytes64 v) 8 = v; simp
set_option maxRecDepth 4000 in
private theorem direct_pad_integral_post_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (wsStackNeed : Nat) (preRecv postRecv : SepProp)
    (fmtPtr dataPtr vtablePtr writeStrFn digitsPtr : BitVec 64) (ddq : Dfrac)
    (digits : List (BitVec 8)) (rb rb_mid : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (_hsp_bound : 112 ≤ rb.sp.toNat)
    (hdig_bnd : digitsPtr.toNat + digits.length ≤ 2 ^ 64) (hsp_mid : rb_mid.sp = rb.sp - 112#64)
    (hx19_mid : rb_mid.x19 = BitVec.ofNat 64 digits.length) (hx21_mid : rb_mid.x21 = vtablePtr)
    (hx25_mid : rb_mid.x25 = dataPtr) (hx28_mid : rb_mid.x28 = digitsPtr)
    (hd8 : rb_mid.simd.v8.truncate 64 = rb.simd.v8.truncate 64)
    (hd9 : rb_mid.simd.v9.truncate 64 = rb.simd.v9.truncate 64)
    (hd10 : rb_mid.simd.v10.truncate 64 = rb.simd.v10.truncate 64)
    (hd11 : rb_mid.simd.v11.truncate 64 = rb.simd.v11.truncate 64)
    (hd12 : rb_mid.simd.v12.truncate 64 = rb.simd.v12.truncate 64)
    (hd13 : rb_mid.simd.v13.truncate 64 = rb.simd.v13.truncate 64)
    (hd14 : rb_mid.simd.v14.truncate 64 = rb.simd.v14.truncate 64)
    (hd15 : rb_mid.simd.v15.truncate 64 = rb.simd.v15.truncate 64)
    (hcode_pad : ctx ⊢ CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (_hvt_align : (vtablePtr + 24#64).toNat % 8 = 0)
    (hvt_slot : ctx ⊢ ptsTo (vtablePtr + 24#64) .discarded (leBytes64 writeStrFn))
    (hws : AbiCallOk onExit writeStrFn ctx
      (directWriteStrSpec wsStackNeed preRecv postRecv dataPtr digitsPtr ddq digits)) :
    Reaches onExit
      (pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id + 144#64)
      (regsOwn rb_mid ∗ (ctx ∗ StackBelow (rb.sp - 112#64) (Nat.max 160 wsStackNeed - 112) ∗
          ptsToUninit (rb.sp - 112#64) 16 ∗
          ptsTo (rb.sp - 112#64 + 16#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
          ptsTo (rb.sp - 112#64 + 32#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
          ptsTo (rb.sp - 112#64 + 48#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
          ptsTo (rb.sp - 112#64 + 64#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
          ptsTo (rb.sp - 112#64 + 80#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
          ptsTo (rb.sp - 112#64 + 96#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
          ptsTo fmtPtr .full (leBytes64 dataPtr ++ (leBytes64 vtablePtr ++
            (leBytes32 defaultFmtFlags ++ (leBytes16 0#16 ++ leBytes16 0#16)))) ∗
          ptsTo digitsPtr ddq digits ∗ preRecv))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp (Nat.max 160 wsStackNeed) ∗
          (ptsTo fmtPtr .full (leBytes64 dataPtr ++ (leBytes64 vtablePtr ++
            (leBytes32 defaultFmtFlags ++ (leBytes16 0#16 ++ leBytes16 0#16)))) ∗
           ptsTo digitsPtr ddq digits ∗ ⌜rb'.x0.truncate 32 = 0#32⌝ ∗ postRecv)) := by
  rcases rb_mid with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17,
    x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pstate, fpsr, ⟨v0, v1, v2, v3,
    v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24,
    v25, v26, v27, v28, v29, v30, v31⟩⟩
  dsimp only at hsp_mid hx19_mid hx21_mid hx25_mid hx28_mid hd8 hd9 hd10 hd11 hd12 hd13 hd14 hd15
  subst hsp_mid hx19_mid; subst x21 x25 x28
  have _hcap112 : 112 ≤ Nat.max 160 wsStackNeed :=
    Nat.le_trans (by decide : 112 ≤ 160) (Nat.le_max_left 160 wsStackNeed)
  have hcap_ws : wsStackNeed ≤ Nat.max 160 wsStackNeed := Nat.le_max_right 160 wsStackNeed
  rw [← sepConj_assoc, sepConj_comm (regsOwn _) ctx, sepConj_assoc]
  apply Reaches.with_ctx_ptsTo_discarded hvt_slot
  sym_steps 11; norm_regs; sym_stack_free
  have hfront : ∀ (SB C Regs Tail : SepProp), (SB ∗ C ∗ Regs ∗ Tail) = (C ∗ Regs ∗ SB ∗ Tail) :=
    fun SB C Regs Tail => by
      rw [← sepConj_assoc, sepConj_comm SB C, sepConj_assoc,
        ← sepConj_assoc (P := SB), sepConj_comm SB Regs, sepConj_assoc]
  rw [hfront]
  refine step_atom_jump_br
    (atom := rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom)
    (pl := pl) (off := 0xbc) (rn := .gpr 3#5) (entry := writeStrFn)
    (R := ptsTo fmtPtr .full (leBytes64 dataPtr ++ (leBytes64 vtablePtr ++
        (leBytes32 defaultFmtFlags ++ (leBytes16 0#16 ++ leBytes16 0#16)))) ∗
      ptsTo (vtablePtr + 24#64) .discarded (leBytes64 writeStrFn))
    (rb0 := rb) (cap := Nat.max 160 wsStackNeed)
    ?_ ?_ hcode_pad (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl hsp hcap_ws hws rfl rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  · dsimp only [directWriteStrSpec]
    exact intro_pure_in_tail_pre ⟨rfl, rfl, rfl, hdig_bnd⟩ (by sep_cancel)
  · intro _ _; dsimp only [directWriteStrSpec]; sep_cancel

set_option maxHeartbeats 400000 in
theorem direct_pad_integral_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (wsStackNeed : Nat) (preRecv postRecv : SepProp)
    (fmtPtr dataPtr vtablePtr writeStrFn digitsPtr : BitVec 64)
    (ddq : Dfrac) (digits : List (BitVec 8))
    (hplPh : PanicHookPlacement pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl)
    (hvt_align : (vtablePtr + 24#64).toNat % 8 = 0)
    (hvt_slot : ctx ⊢ ptsTo (vtablePtr + 24#64) .discarded (leBytes64 writeStrFn))
    (hws : AbiCallOk onExit writeStrFn ctx
      (directWriteStrSpec wsStackNeed preRecv postRecv dataPtr digitsPtr ddq digits)) :
    AbiCallOk onExit
      (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
      (directPadIntegralSpec wsStackNeed preRecv postRecv fmtPtr dataPtr vtablePtr
        digitsPtr ddq digits) := by
  let cap := Nat.max 160 wsStackNeed
  have hcode_pad : ctx ⊢ CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl :=
    Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk4; sep_cancel)
  have hcode_wp : ctx ⊢ CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl :=
    Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk4; sep_cancel)
  have _hven_wp := hplPh.no_veneers rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88
  rw [hplPh.sym_pad_integral]; apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [directPadIntegralSpec, formatterBytes]
  change Reaches onExit _ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ _) _
  apply Reaches.mono_pre (P' :=
    ⌜rb.x0 = fmtPtr ∧ rb.x1.truncate 32 = 1#32 ∧ rb.x3 = 0#64 ∧
      rb.x4 = digitsPtr ∧ rb.x5 = BitVec.ofNat 64 digits.length ∧
      fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ digitsPtr.toNat + digits.length ≤ 2 ^ 64⌝ ∗
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      ptsTo fmtPtr .full (leBytes64 dataPtr ++ (leBytes64 vtablePtr ++
        (leBytes32 defaultFmtFlags ++ (leBytes16 0#16 ++ leBytes16 0#16)))) ∗
      ptsTo digitsPtr ddq digits ∗ preRecv)) (by sep_perm)
  apply Reaches.pure_left; rintro ⟨hx0, hw1, hx3, hx4, hx5, hfmt_align, hfmt_bnd, hdig_bnd⟩
  have _hfmt10_align : (fmtPtr + 16#64).toNat % 4 = 0 := by
    have hadd : (fmtPtr + 16#64).toNat = fmtPtr.toNat + 16 := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change fmtPtr.toNat + 16 < 2 ^ 64; omega)]; rfl
    omega
  have _hfmt14_align : (fmtPtr + 20#64).toNat % 2 = 0 := by
    have hadd : (fmtPtr + 20#64).toNat = fmtPtr.toNat + 20 := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change fmtPtr.toNat + 20 < 2 ^ 64; omega)]; rfl
    omega
  have _hcap112 : 112 ≤ cap := Nat.le_trans (by decide : 112 ≤ 160) (Nat.le_max_left 160 wsStackNeed)
  sym_stack_alloc 112; sym_steps 23
  sym_branch _htbnz23
  sym_steps 3
  sym_branch hblo_w
  · exfalso; have hlt := BitVec.lt_def.mp (of_decide_eq_true hblo_w); simp at hlt
  · sym_steps 6
    have hldp_vt : word64OfBytesLE (Carbon.Pure.readSlice (leBytes64 dataPtr ++ (leBytes64 vtablePtr ++
        (leBytes32 defaultFmtFlags ++ (leBytes16 0#16 ++ leBytes16 0#16)))) 0 16) 8 = vtablePtr := by
      change word64OfBytesLE (leBytes64 dataPtr ++ leBytes64 vtablePtr) 8 = vtablePtr; simp
    have hldp_dp : word64OfBytesLE (Carbon.Pure.readSlice (leBytes64 dataPtr ++ (leBytes64 vtablePtr ++
        (leBytes32 defaultFmtFlags ++ (leBytes16 0#16 ++ leBytes16 0#16)))) 0 16) 0 = dataPtr := by
      change word64OfBytesLE (leBytes64 dataPtr ++ leBytes64 vtablePtr) 0 = dataPtr; simp
    rw [hldp_vt, hldp_dp]
    have hwp_ok : AbiCallOk onExit
        (pl.atomAddr rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom.id)
        ctx writePrefixSpec := write_prefix_atom_ok onExit pl ctx hcode_wp
    have _hcap48 : 48 ≤ cap - 112 := by have h160 : 160 ≤ cap := Nat.le_max_left 160 wsStackNeed; omega
    have _hw2_wp :
        BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
          BitVec.zeroExtend 64 (BitVec.truncate 32
            (if (BitVec.truncate 32 rb.x1 != BitVec.truncate 32 0#64) = true then
              BitVec.zeroExtend 64 (BitVec.truncate 32
                (if (BitVec.truncate 32 (BitVec.zeroExtend 64 defaultFmtFlags &&& 2097152#64) !=
                    BitVec.truncate 32 0#64) = true then
                  BitVec.zeroExtend 64 (BitVec.truncate 32 43#64)
                else ~~~BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)))
            else BitVec.zeroExtend 64 (BitVec.truncate 32 45#64)))) = 0xffffffff#32 := by rw [hw1]; decide
    sym_call hwp_ok
    apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame)
    intro hx0_wp; rw [hx0_wp]; sym_branch _htbnz_wp
    simp only [stack_off_48, stack_off_64, stack_off_80, stack_off_96]
    rw [← sepConj_assoc, sepConj_comm ctx (regsOwn _), sepConj_assoc]
    refine Reaches.mono_pre (sepConj_mono_right _ (by sep_frame))
      (direct_pad_integral_post_wp wsStackNeed preRecv postRecv fmtPtr dataPtr vtablePtr
        writeStrFn digitsPtr ddq digits rb _ hsp hsp_bound hdig_bnd rfl hx5 rfl rfl hx4
        hcs.d8_eq hcs.d9_eq hcs.d10_eq hcs.d11_eq hcs.d12_eq hcs.d13_eq hcs.d14_eq hcs.d15_eq
        hcode_pad hvt_align hvt_slot hws)

/-! ## 2. `Runtime` `<u8 as Display>::fmt` (`runtimeU8DisplayAtom`, `41i`) -/

theorem formatDecimalNat_u8_len (v : BitVec 8) :
    1 ≤ (formatDecimalNat v.toNat).length ∧ (formatDecimalNat v.toNat).length ≤ 3 := by
  by_cases h10 : v.toNat < 10
  · have h : formatDecimalNat v.toNat = [digitAscii (v.toNat % 10)] := by revert v h10; decide
    rw [h]; simp
  · by_cases h100 : v.toNat < 100
    · rw [formatDecimalNat_10_to_99 (by omega) h100]; simp [twoDigitsAscii]
    · rw [formatDecimalNat_100_to_999 (by omega) (by have := v.isLt; omega)]; simp [twoDigitsAscii]

private theorem lut_atom_bytes_eq :
    lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.bytes = decDigitsLut := by decide

private theorem decDigitsLut_take1_odd {k : Nat} (hk : k < 100) :
    (decDigitsLut.drop (2 * k + 1)).take 1 = [digitAscii (k % 10)] := by
  revert hk
  suffices ∀ j : Fin 100, (decDigitsLut.drop (2 * j.val + 1)).take 1 = [digitAscii (j.val % 10)] by
    intro hk; exact this ⟨k, hk⟩
  decide

set_option maxRecDepth 8000 in
private theorem lut_extract_pair {pl : LinkPlacement} {k : Nat} (hk : k < 100) :
    RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl ⊢
      ptsTo (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id + BitVec.ofNat 64 (2 * k))
        .discarded (twoDigitsAscii k) := by
  have hex := roDataAtomLoaded_extract_slice
    (atom := lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom)
    (pl := pl) (off := 2 * k) (len := 2) (by change 2 * k + 2 ≤ 200; omega) rfl (by decide)
  rwa [lut_atom_bytes_eq, decDigitsLut_pair hk] at hex

set_option maxRecDepth 8000 in
private theorem lut_extract_odd {pl : LinkPlacement} {k : Nat} (hk : k < 100) :
    RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl ⊢
      ptsTo (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id + BitVec.ofNat 64 (2 * k + 1))
        .discarded [digitAscii (k % 10)] := by
  have hex := roDataAtomLoaded_extract_slice
    (atom := lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom)
    (pl := pl) (off := 2 * k + 1) (len := 1) (by change (2 * k + 1) + 1 ≤ 200; omega) rfl (by decide)
  rwa [lut_atom_bytes_eq, decDigitsLut_take1_odd hk] at hex

private theorem leBytes16_word16_twoDigits {k : Nat} (hk : k < 100) :
    leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 64
      (word16OfBytesLE (Carbon.Pure.readSlice (twoDigitsAscii k) 0 2) 0))) =
      twoDigitsAscii k := by
  revert hk
  suffices ∀ j : Fin 100,
      leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 64
        (word16OfBytesLE (Carbon.Pure.readSlice (twoDigitsAscii j.val) 0 2) 0))) =
        twoDigitsAscii j.val by
    intro hk; exact this ⟨k, hk⟩
  decide

private theorem shl1_ofNat64 {k : Nat} (hk : k < 100) :
    (BitVec.ofNat 64 k) <<< 1 = BitVec.ofNat 64 (2 * k) := by
  revert hk
  suffices ∀ j : Fin 100, (BitVec.ofNat 64 j.val) <<< 1 = BitVec.ofNat 64 (2 * j.val) by
    intro hk; exact this ⟨k, hk⟩
  decide

private theorem replace_x8_x11 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C Rest : SepProp} {post : BitVec 64 → SepProp} {r : MachineRegs} {x8' x11' : BitVec 64}
    (h8 : r.x8 = x8') (h11 : r.x11 = x11')
    (hk : Reaches onExit pc (C ∗ regsOwn { r with x8 := x8', x11 := x11' } ∗ Rest) post) :
    Reaches onExit pc (C ∗ regsOwn r ∗ Rest) post := by
  have hr : { r with x8 := x8', x11 := x11' } = r := by
    cases r; dsimp only at h8 h11; subst h8 h11; rfl
  rwa [hr] at hk

private theorem replace_x10 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C Rest : SepProp} {post : BitVec 64 → SepProp} {r : MachineRegs} {x10' : BitVec 64}
    (h10 : r.x10 = x10')
    (hk : Reaches onExit pc (C ∗ regsOwn { r with x10 := x10' } ∗ Rest) post) :
    Reaches onExit pc (C ∗ regsOwn r ∗ Rest) post := by
  have hr : { r with x10 := x10' } = r := by
    cases r; dsimp only at h10; subst h10; rfl
  rwa [hr] at hk

private theorem reaches_forget_ptsTo_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C Regs Tail Rest : SepProp} {post : BitVec 64 → SepProp}
    (addr : BitVec 64) (len : Nat) {bs : List (BitVec 8)}
    (hperm : Tail ⊢ ptsTo addr .full bs ∗ Rest) (hlen : bs.length = len)
    (hk : Reaches onExit pc (C ∗ Regs ∗ (ptsToUninit addr len ∗ Rest)) post) :
    Reaches onExit pc (C ∗ Regs ∗ Tail) post := by
  subst hlen
  refine Reaches.bupd_left ?_ hk
  refine Entails.trans (sepConj_mono_right C (sepConj_mono_right Regs
    (Entails.trans hperm (Entails.trans
      (sepConj_mono_left Rest (ptsTo_uninit_of_full addr bs)) (bupd_frame_r _ _))))) ?_
  exact Entails.trans (sepConj_mono_right C (bupd_frame_l Regs _)) (bupd_frame_l C _)

private theorem stack_off_toNat {sp : BitVec 64} {frame off : Nat}
    (hsp : frame ≤ sp.toNat) (hoff : off ≤ frame) (hf : frame < 2 ^ 64 := by decide) :
    (sp - BitVec.ofNat 64 frame + BitVec.ofNat 64 off).toNat = sp.toNat - frame + off := by
  have hle : BitVec.ofNat 64 frame ≤ sp := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf]; exact hsp
  rw [BitVec.toNat_add, BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hf, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by have := sp.isLt; omega)]

private theorem s32_addr_facts (s : BitVec 64) :
    (s + 16#64) - 3#64 = s + 13#64 ∧ (s + 16#64) - 2#64 = s + 14#64 ∧
    (s + 13#64) + 1#64 = s + 14#64 ∧ (s + 13#64) + 2#64 = s + 15#64 ∧
    (s + 13#64) + 0#64 = s + 13#64 ∧ (s + 14#64) + 1#64 = s + 15#64 := by
  refine ⟨?_, ?_, ?_, ?_, BitVec.add_zero _, ?_⟩ <;> (simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl)

set_option maxHeartbeats 400000 in
private theorem stack_base_align16 {sp : BitVec 64} {frame : Nat}
    (hal : sp.toNat % 16 = 0) (hsp : frame ≤ sp.toNat)
    (hf16 : frame % 16 = 0 := by decide) (hf : frame < 2 ^ 64 := by decide) :
    (sp - BitVec.ofNat 64 frame).toNat % 16 = 0 := by
  have hle : BitVec.ofNat 64 frame ≤ sp := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf]; exact hsp
  rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf]; omega

theorem direct_u8_display_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (wsStackNeed : Nat) (preRecv postRecv : SepProp)
    (valPtr fmtPtr dataPtr vtablePtr writeStrFn : BitVec 64) (vdq : Dfrac) (v : BitVec 8)
    (hval_bnd : valPtr.toNat + 1 ≤ 2 ^ 64)
    (hfmt_align : fmtPtr.toNat % 8 = 0) (hfmt_bnd : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hplPh : PanicHookPlacement pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl)
    (hsym_u8 : pl.symAddr displayU8Sym = pl.atomAddr runtimeU8DisplayAtom.id)
    (halias_203 :
      pl.atomAddr LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id =
      pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id)
    (hcode_u8 : ctx ⊢ CodeAtomLoaded runtimeU8DisplayAtom pl)
    (hvt_align : (vtablePtr + 24#64).toNat % 8 = 0)
    (hvt_slot : ctx ⊢ ptsTo (vtablePtr + 24#64) .discarded (leBytes64 writeStrFn))
    (hws : ∀ digitsPtr, AbiCallOk onExit writeStrFn ctx
      (directWriteStrSpec wsStackNeed preRecv postRecv dataPtr digitsPtr .full
        (formatDecimalNat v.toNat))) :
    AbiCallOk onExit (pl.symAddr displayU8Sym) ctx
      (directFmtArgSpec (32 + Nat.max 160 wsStackNeed)
        (ptsToU8 valPtr vdq v) preRecv postRecv valPtr fmtPtr dataPtr vtablePtr) := by
  have hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl :=
    Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk5; sep_cancel)
  have _hven_pad := hplPh.no_veneers runtimeU8DisplayAtom.id 0x94
  have hpad : ∀ digitsPtr, AbiCallOk onExit
      (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
      (directPadIntegralSpec wsStackNeed preRecv postRecv fmtPtr dataPtr vtablePtr
        digitsPtr .full (formatDecimalNat v.toNat)) := fun digitsPtr =>
    direct_pad_integral_ok wsStackNeed preRecv postRecv fmtPtr dataPtr vtablePtr writeStrFn
      digitsPtr .full (formatDecimalNat v.toNat) hplPh hctxPh hvt_align hvt_slot (hws digitsPtr)
  rw [hsym_u8]; apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [directFmtArgSpec, ptsToU8]
  refine reaches_pure_4th fun ⟨hx0, hx1⟩ => ?_
  subst hx0 hx1
  sym_stack_alloc 32
  sym_steps 3
  set s : BitVec 64 := rb.sp - 32#64 with hs_def
  have _hs_al16 : s.toNat % 16 = 0 := by rw [hs_def]; exact stack_base_align16 hsp hsp_bound
  obtain ⟨hs_m3, hs_m2, hs_13_1, hs_13_2, hs_13_0, hs_14_1⟩ := s32_addr_facts s
  have hsp_lt : rb.sp.toNat < 2 ^ 64 := rb.sp.isLt
  have hs14_al : (s + 14#64).toNat % 2 = 0 := by
    have := stack_off_toNat hsp_bound (off := 14) (by decide); rw [hs_def]; omega
  have hsplit16 : ptsToUninit s 16 =
      (ptsToUninit s 13 ∗ ptsToUninit (s + 13#64) 1 ∗ ptsToUninit (s + 14#64) 2) := by
    have h1 := ptsToUninit_add (addr := s) (m := 13) (n := 3) (by decide)
    have h2 := ptsToUninit_add (addr := s + 13#64) (m := 1) (n := 2) (by decide)
    rw [hs_13_1] at h2; rw [h1, h2]
  sep_rw [Entails.of_eq hsplit16]
  sym_steps 4
  dsimp only [LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom] at halias_203
  rw [halias_203]
  sym_branch hblo
  · -- `v.toNat < 10`: 1 decimal digit at `s + 15`
    have hv10 : v.toNat < 10 := by clear * - hblo; revert v hblo; decide
    have hfmt1 : [digitAscii (v.toNat % 10)] = formatDecimalNat v.toNat := by
      clear * - hv10; revert v hv10; decide
    have hsp14 : ptsToUninit (s + 14#64) 2 =
        (ptsToUninit (s + 14#64) 1 ∗ ptsToUninit (s + 15#64) 1) := by
      have h := ptsToUninit_add (addr := s + 14#64) (m := 1) (n := 1) (by decide)
      rwa [hs_14_1] at h
    apply Reaches.with_ctx_ptsTo_discarded
      (Entails.trans hlut (lut_extract_odd (k := v.toNat) (by omega)))
    sep_rw [Entails.of_eq hsp14]
    have hstep_1digit : ∀ (r_5c : MachineRegs),
        r_5c.sp = s → r_5c.x1 = rb.x1 →
        r_5c.x8 = BitVec.zeroExtend 64 (BitVec.truncate 32 3#64) →
        r_5c.x9 = pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id →
        r_5c.x11 = BitVec.zeroExtend 64
          (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 v)) →
        r_5c.x29 = s + 16#64 → r_5c.x30 = rb.x30 →
        CalleeSavedPreserved rb { r_5c with sp := rb.sp, x29 := rb.x29 } →
        Reaches onExit (pl.atomAddr runtimeU8DisplayAtom.id + 0x5c#64)
          (ctx ∗ regsOwn r_5c ∗
            (StackBelow s (32 + Nat.max 160 wsStackNeed - 32) ∗
              ptsToUninit s 13 ∗ ptsToUninit (s + 13#64) 1 ∗
              ptsToUninit (s + 14#64) 1 ∗ ptsToUninit (s + 15#64) 1 ∗
              ptsTo (s + 16#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
              ptsTo rb.x0 vdq [v] ∗
              ptsTo rb.x1 .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
              preRecv ∗
              ptsTo (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id +
                BitVec.ofNat 64 (2 * v.toNat + 1)) .discarded [digitAscii (v.toNat % 10)]))
          (fun pc' => ⌜pc' = rb.x30⌝ ∗ Carbon.sepExists fun rb' => ⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb.sp (32 + Nat.max 160 wsStackNeed) ∗ ptsTo rb.x0 vdq [v] ∗
            ptsTo rb.x1 .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
            ⌜rb'.x0.truncate 32 = 0#32⌝ ∗ postRecv) := by
      intro r_5c hsp_r hx1_r hx8_r hx9_r hx11_r hx29_r hx30_r hcs_r
      sym_steps 1
      refine replace_x10 (x10' := BitVec.ofNat 64 (2 * v.toNat))
        (by dsimp only; rw [hx11_r]; clear * - hv10; revert v hv10; decide) ?_
      dsimp only []
      rw [hx1_r, hx8_r, hx9_r, hx29_r, hx30_r, hsp_r]
      sym_steps 3; rw [hs_m3]; sym_steps 2
      have htr_d : [BitVec.truncate 8 (BitVec.zeroExtend 64 (digitAscii (v.toNat % 10)))] =
          formatDecimalNat v.toNat := by
        rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 (digitAscii (v.toNat % 10))) =
          digitAscii (v.toNat % 10) by clear * -; revert v; decide]
        exact hfmt1
      rw [htr_d]
      refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (Carbon.sepConj_elim_right _ _)))) ?_
      sym_steps 8; try rw [show rb.sp - 32#64 = s from hs_def.symm]
      rw [hs_m3, show BitVec.zeroExtend 64 (BitVec.truncate 32 3#64) - 1#64 = 2#64 from rfl, hs_13_2]
      have hlen1 : (formatDecimalNat v.toNat).length = 1 := by rw [← hfmt1]; rfl
      have _hp1 : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).truncate 32 = 1#32 := rfl
      have _hp2 : BitVec.zeroExtend 64 (BitVec.truncate 32 3#64) - 2#64 =
          BitVec.ofNat 64 (formatDecimalNat v.toNat).length := by rw [hlen1]; rfl
      have _hp3 : (s + 15#64).toNat + (formatDecimalNat v.toNat).length ≤ 2 ^ 64 := by
        rw [hlen1, hs_def]; have := stack_off_toNat hsp_bound (off := 15) (by decide); omega
      have hcall_pad := hpad (s + 15#64)
      sym_call hcall_pad
      sym_open_inv as ⟨hw0_ret⟩
      refine reaches_forget_ptsTo_at (s + 15#64) 1 (by sep_cancel; exact Entails.rfl) hlen1 ?_
      have hjoin16 : (ptsToUninit s 13 ∗ ptsToUninit (s + 13#64) 1 ∗
          ptsToUninit (s + 14#64) 1 ∗ ptsToUninit (s + 15#64) 1) = ptsToUninit s 16 := by
        have m1 : (ptsToUninit (s + 14#64) 1 ∗ ptsToUninit (s + 15#64) 1) = ptsToUninit (s + 14#64) 2 :=
          hsp14.symm
        rw [m1, ← hsplit16]
      sep_rw [Entails.of_eq hjoin16]
      rw [hs_def] at *
      sym_steps 2
      sym_stack_free
      have hcs_fin : CalleeSavedPreserved rb { rb_ret with sp := rb.sp, x29 := rb.x29, x30 := rb.x30 } :=
        { x19_eq := hcs.x19_eq.trans hcs_r.x19_eq, x20_eq := hcs.x20_eq.trans hcs_r.x20_eq
          x21_eq := hcs.x21_eq.trans hcs_r.x21_eq, x22_eq := hcs.x22_eq.trans hcs_r.x22_eq
          x23_eq := hcs.x23_eq.trans hcs_r.x23_eq, x24_eq := hcs.x24_eq.trans hcs_r.x24_eq
          x25_eq := hcs.x25_eq.trans hcs_r.x25_eq, x26_eq := hcs.x26_eq.trans hcs_r.x26_eq
          x27_eq := hcs.x27_eq.trans hcs_r.x27_eq, x28_eq := hcs.x28_eq.trans hcs_r.x28_eq
          x29_eq := rfl, sp_eq := rfl
          d8_eq := hcs.d8_eq.trans hcs_r.d8_eq, d9_eq := hcs.d9_eq.trans hcs_r.d9_eq
          d10_eq := hcs.d10_eq.trans hcs_r.d10_eq, d11_eq := hcs.d11_eq.trans hcs_r.d11_eq
          d12_eq := hcs.d12_eq.trans hcs_r.d12_eq, d13_eq := hcs.d13_eq.trans hcs_r.d13_eq
          d14_eq := hcs.d14_eq.trans hcs_r.d14_eq, d15_eq := hcs.d15_eq.trans hcs_r.d15_eq }
      sym_ret; try simpa [BitVec.truncate_eq_setWidth] using hw0_ret
    sym_steps 2
    sym_branch hcbz10
    · refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (by sep_perm)))
        (hstep_1digit _ rfl rfl rfl rfl rfl rfl rfl
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    · sym_branch hcbz11
      · exfalso; clear * - hcbz10 hcbz11; revert v hcbz10 hcbz11; decide
      · refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (by sep_perm)))
          (hstep_1digit _ rfl rfl rfl rfl rfl rfl rfl
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · -- `10 ≤ v.toNat`: 2 or 3 decimal digits
    have hv_ge10 : 10 ≤ v.toNat := by clear * - hblo; revert v hblo; decide
    have hv_lt256 : v.toNat < 256 := v.isLt
    sym_steps 6
    refine replace_x8_x11 (x8' := BitVec.ofNat 64 (v.toNat % 100))
      (x11' := BitVec.ofNat 64 (v.toNat / 100))
      (by dsimp only; clear * -; revert v; decide) (by dsimp only; clear * -; revert v; decide) ?_
    dsimp only []
    have hlut_pair : ctx ⊢
        ptsTo (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id +
          (BitVec.ofNat 64 (v.toNat % 100) <<< 1)) .discarded (twoDigitsAscii (v.toNat % 100)) := by
      rw [shl1_ofNat64 (by omega)]; exact Entails.trans hlut (lut_extract_pair (by omega))
    apply Reaches.with_ctx_ptsTo_discarded hlut_pair
    sym_steps 1; rw [← hs_m2] at hs14_al ⊢; sym_steps 2
    try rw [show rb.sp - 32#64 = s from hs_def.symm]
    rw [hs_m2] at hs14_al ⊢; rw [leBytes16_word16_twoDigits (k := v.toNat % 100) (by omega)]
    refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (Carbon.sepConj_elim_right _ _)))) ?_
    sym_branch hcbnz10
    · -- Taken (`w10 != 0`, always true since `10 ≤ v.toNat`): at `+0x58` (`cbz w11, +0x74`)
      sym_branch hcbz11
      · -- `v.toNat < 100`: 2 decimal digits at `s + 14`
        have hv100 : v.toNat < 100 := by
          have hdiv0 : v.toNat / 100 = 0 := by
            simp only [beq_iff_eq] at hcbz11
            have ht := congrArg BitVec.toNat hcbz11; simp at ht; omega
          omega
        have hfmt2 : twoDigitsAscii (v.toNat % 100) = formatDecimalNat v.toNat := by
          rw [Nat.mod_eq_of_lt hv100, ← formatDecimalNat_10_to_99 hv_ge10 hv100]
        rw [hfmt2]
        sym_steps 8
        try rw [show rb.sp - 32#64 = s from hs_def.symm]
        rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl, hs_m3, hs_13_1]
        have hlen2 : (formatDecimalNat v.toNat).length = 2 := by
          rw [← hfmt2]; simp [twoDigitsAscii]
        have _hp1 : (1#64 : BitVec 64).truncate 32 = 1#32 := rfl
        have _hp2 : BitVec.zeroExtend 64 (BitVec.truncate 32 3#64) - 1#64 =
            BitVec.ofNat 64 (formatDecimalNat v.toNat).length := by rw [hlen2]; rfl
        have _hp3 : (s + 14#64).toNat + (formatDecimalNat v.toNat).length ≤ 2 ^ 64 := by
          rw [hlen2, hs_def]; have := stack_off_toNat hsp_bound (off := 14) (by decide); omega
        have hcall_pad := hpad (s + 14#64)
        sym_call hcall_pad
        sym_open_inv as ⟨hw0_ret⟩
        refine reaches_forget_ptsTo_at (s + 14#64) 2 (by sep_cancel; exact Entails.rfl) hlen2 ?_
        sep_rw [Entails.of_eq hsplit16.symm]
        rw [hs_def] at *
        sym_steps 2
        sym_stack_free
        sym_ret; try simpa [BitVec.truncate_eq_setWidth] using hw0_ret
      · -- `100 ≤ v.toNat < 256`: 3 decimal digits at `s + 13`
        have hv_ge100 : 100 ≤ v.toNat := by
          by_contra hlt
          have hdiv0 : v.toNat / 100 = 0 := Nat.div_eq_of_lt (by omega)
          rw [hdiv0] at hcbz11; simp at hcbz11
        have hq_lt10 : v.toNat / 100 < 10 := by omega
        apply Reaches.with_ctx_ptsTo_discarded
          (Entails.trans hlut (lut_extract_odd (k := v.toNat / 100) (by omega)))
        sym_steps 1
        refine replace_x10 (x10' := BitVec.ofNat 64 (2 * (v.toNat / 100)))
          (by dsimp only; clear * -; revert v; decide) ?_
        dsimp only []
        sym_steps 3; try rw [show rb.sp - 32#64 = s from hs_def.symm]
        rw [hs_m3]; sym_steps 2
        have htr_q : BitVec.truncate 8 (BitVec.zeroExtend 64 (digitAscii ((v.toNat / 100) % 10))) =
            digitAscii (v.toNat / 100) := by
          rw [Nat.mod_eq_of_lt hq_lt10]
          exact (show ∀ j : Fin 10, BitVec.truncate 8 (BitVec.zeroExtend 64 (digitAscii j.val)) =
            digitAscii j.val by decide) ⟨v.toNat / 100, hq_lt10⟩
        rw [htr_q]
        refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (Carbon.sepConj_elim_right _ _)))) ?_
        have hmerge3 : (ptsTo (s + 13#64) .full [digitAscii (v.toNat / 100)] ∗
            ptsTo (s + 14#64) .full (twoDigitsAscii (v.toNat % 100))) =
            ptsTo (s + 13#64) .full (formatDecimalNat v.toNat) := by
          have hm := (ptsTo_append (addr := s + 13#64) (dq := .full)
            (bs1 := [digitAscii (v.toNat / 100)]) (bs2 := twoDigitsAscii (v.toNat % 100))
            (by simp [twoDigitsAscii])).symm
          simp only [List.length_singleton, hs_13_1, List.singleton_append] at hm
          rwa [formatDecimalNat_100_to_999 hv_ge100 (by omega)]
        sep_rw [Entails.of_eq hmerge3]
        sym_steps 8; try rw [show rb.sp - 32#64 = s from hs_def.symm]
        rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) - 1#64 = 0#64 from rfl, hs_m3, hs_13_0]
        have hlen3 : (formatDecimalNat v.toNat).length = 3 := by
          rw [formatDecimalNat_100_to_999 hv_ge100 (by omega)]; simp [twoDigitsAscii]
        have _hp1 : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).truncate 32 = 1#32 := rfl
        have _hp2 : BitVec.zeroExtend 64 (BitVec.truncate 32 3#64) - 0#64 =
            BitVec.ofNat 64 (formatDecimalNat v.toNat).length := by rw [hlen3]; rfl
        have _hp3 : (s + 13#64).toNat + (formatDecimalNat v.toNat).length ≤ 2 ^ 64 := by
          rw [hlen3, hs_def]; have := stack_off_toNat hsp_bound (off := 13) (by decide); omega
        have hcall_pad := hpad (s + 13#64); sym_call hcall_pad; sym_open_inv as ⟨hw0_ret⟩
        refine reaches_forget_ptsTo_at (s + 13#64) 3 (by sep_cancel; exact Entails.rfl) hlen3 ?_
        have hjoin16_3 : (ptsToUninit s 13 ∗ ptsToUninit (s + 13#64) 3) = ptsToUninit s 16 :=
          (ptsToUninit_add (addr := s) (m := 13) (n := 3) (by decide)).symm
        sep_rw [Entails.of_eq hjoin16_3]
        rw [hs_def] at *; sym_steps 2; sym_stack_free; sym_ret; try simpa [BitVec.truncate_eq_setWidth] using hw0_ret
    · exfalso; clear * - hv_ge10 hcbnz10; revert v hv_ge10 hcbnz10; decide

/-! ## 3. `Protocol` `NonZero<u8>::fmt` & `DeviceId::fmt` -/

theorem direct_nonzero_u8_display_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (wsStackNeed : Nat) (preRecv postRecv : SepProp)
    (selfPtr fmtPtr dataPtr vtablePtr writeStrFn : BitVec 64) (vdq : Dfrac) (v : BitVec 8)
    (hself_bnd : selfPtr.toNat + 1 ≤ 2 ^ 64)
    (hfmt_align : fmtPtr.toNat % 8 = 0) (hfmt_bnd : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hpl : ProtocolPlacementCore pl) (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hplPh : PanicHookPlacement pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl)
    (hsym_u8 : pl.symAddr displayU8Sym = pl.atomAddr runtimeU8DisplayAtom.id)
    (halias_203 :
      pl.atomAddr LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id =
      pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id)
    (hcode_u8 : ctx ⊢ CodeAtomLoaded runtimeU8DisplayAtom pl)
    (hvt_align : (vtablePtr + 24#64).toNat % 8 = 0)
    (hvt_slot : ctx ⊢ ptsTo (vtablePtr + 24#64) .discarded (leBytes64 writeStrFn))
    (hws : ∀ digitsPtr, AbiCallOk onExit writeStrFn ctx
      (directWriteStrSpec wsStackNeed preRecv postRecv dataPtr digitsPtr .full
        (formatDecimalNat v.toNat))) :
    AbiCallOk onExit (pl.atomAddr nonZeroU8FmtAtom.id) ctx
      (directFmtArgSpec (64 + Nat.max 160 wsStackNeed)
        (ptsToU8 selfPtr vdq v) preRecv postRecv selfPtr fmtPtr dataPtr vtablePtr) := by
  have hcode : ctx ⊢ CodeAtomLoaded nonZeroU8FmtAtom pl :=
    Entails.trans hfmt (by unfold ProtocolFmtAndErrRoCtx; sep_cancel)
  have _hven := hpl.no_veneers nonZeroU8FmtAtom.id 0x18
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [directFmtArgSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1⟩ => ?_
  subst hx0 hx1
  have hstack_eq : 64 + Nat.max 160 wsStackNeed - 32 = 32 + Nat.max 160 wsStackNeed := by omega
  sym_stack_alloc 32
  have hslot_eq : (rb.sp - 32#64 + 16#64) - 4#64 = rb.sp - 32#64 + 12#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have hslot_bd : (rb.sp - 32#64 + 12#64).toNat + 1 ≤ 2 ^ 64 := by
    have := stack_off_toNat hsp_bound (off := 12) (by decide)
    have := rb.sp.isLt; omega
  have _hsp32_al : (rb.sp - 32#64).toNat % 16 = 0 := stack_base_align16 hsp hsp_bound
  stack_frame split (rb.sp - 32#64) [12, 1, 3, 16]
  dsimp only [ptsToU8]
  sym_steps
  have htrunc_v : BitVec.truncate 8 (BitVec.zeroExtend 64 v) = v := by clear * -; revert v; decide
  simp only [hslot_eq, htrunc_v]
  have hcall := direct_u8_display_ok wsStackNeed preRecv postRecv
    (rb.sp - 32#64 + 12#64) rb.x1 dataPtr vtablePtr writeStrFn .full v
    hslot_bd hfmt_align hfmt_bnd hplPh hctxPh hsym_u8 halias_203 hcode_u8 hvt_align hvt_slot hws
  dsimp only [displayU8Sym, directFmtArgSpec, ptsToU8] at hcall
  sym_call hcall
  sym_open_inv as ⟨hw0_ret⟩
  sym_steps
  refine reaches_forget_ptsTo_at (rb.sp - 32#64 + 12#64) 1 (by sep_cancel; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo_at (rb.sp - 32#64 + 16#64) 16 (by sep_cancel; exact Entails.rfl) (by simp) ?_
  stack_frame join (rb.sp - 32#64)
  sym_stack_free
  sym_ret

private theorem roData_ptsTo_full {atom : ObjDataAtom} {pl : LinkPlacement}
    (hrel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by rfl) :
    RODataAtomLoaded atom pl ⊢ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes := by
  simpa [List.take_of_length_le (Nat.le_of_eq hlen)] using
    roDataAtomLoaded_extract_slice (atom := atom) (pl := pl) (off := 0) (len := atom.size)
      (by omega) hrel hlen

private theorem reaches_with_roData {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {callerAtom : CodeAtom} {atom : ObjDataAtom} {pl : LinkPlacement}
    {ctx state : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded callerAtom pl) (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hk : let ctx' := ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes
      (ctx' ⊢ ctx) → (ctx' ⊢ CodeAtomLoaded callerAtom pl) →
      (pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 64 →
      Reaches onExit pc (state ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) post)
    (hsplit : state ⊢ state ∗ ctx := by sep_rw [Entails.of_eq (pers_dup ctx)]; sep_perm)
    (hrel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by rfl) :
    Reaches onExit pc state post := by
  have hout : ctx ⊢ (⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
      (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono (Entails.trans hro (roDataAtomLoaded_bounds atom pl))
        (Entails.trans hro (roData_ptsTo_full hrel hlen)))
  have hpre : state ⊢ (⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
      (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗
      (state ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes)) :=
    Entails.trans hsplit (Entails.trans (sepConj_mono_right state hout) (by sep_perm))
  refine Reaches.mono_pre hpre (Reaches.pure_left fun ⟨_, h48⟩ => ?_)
  have hsub : (ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) ⊢ ctx := sepConj_elim_left _ _
  exact hk hsub (Entails.trans hsub hcode) (by rw [hlen]; omega)

/-- Direct `DeviceId::fmt` (`deviceIdFmtSym`) verification via `fmt_write_one_cb_sym_ok`. -/
theorem direct_device_id_display_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (wsStackNeed : Nat) (preRecv postRecv : SepProp)
    (selfPtr fmtPtr dataPtr vtablePtr writeStrFn : BitVec 64) (vdq : Dfrac) (v : BitVec 8)
    (hself_bnd : selfPtr.toNat + 1 ≤ 2 ^ 64)
    (_hfmt_align : fmtPtr.toNat % 8 = 0) (hfmt_bnd : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hpl : ProtocolPlacementCore pl) (hpl2 : ProtocolPlacement2 pl)
    (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hplPh : PanicHookPlacement pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl)
    (hsym_u8 : pl.symAddr displayU8Sym = pl.atomAddr runtimeU8DisplayAtom.id)
    (halias_203 :
      pl.atomAddr LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id =
      pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id)
    (hcode_u8 : ctx ⊢ CodeAtomLoaded runtimeU8DisplayAtom pl)
    (hvt_align : (vtablePtr + 24#64).toNat % 8 = 0)
    (hvt_slot : ctx ⊢ ptsTo (vtablePtr + 24#64) .discarded (leBytes64 writeStrFn))
    (hws : ∀ digitsPtr, AbiCallOk onExit writeStrFn ctx
      (directWriteStrSpec wsStackNeed preRecv postRecv dataPtr digitsPtr .full
        (formatDecimalNat v.toNat))) :
    AbiCallOk onExit (pl.symAddr deviceIdFmtSym) ctx
      (directFmtArgSpec (208 + Nat.max 160 wsStackNeed)
        (ptsToU8 selfPtr vdq v) preRecv postRecv selfPtr fmtPtr dataPtr vtablePtr) := by
  rw [hpl2.sym_device_id_fmt]
  have hcode : ctx ⊢ CodeAtomLoaded deviceIdFmtAtom pl :=
    Entails.trans hfmt (by unfold ProtocolFmtAndErrRoCtx; sep_cancel)
  have hro62 : ctx ⊢ RODataAtomLoaded str1_1_off62Atom pl :=
    Entails.trans hfmt (protocolFmtRo_to_str_off62 hpl2)
  have _hven := hpl.no_veneers deviceIdFmtAtom.id 0x2c
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [directFmtArgSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1⟩ => ?_
  subst hx0 hx1
  sym_stack_alloc 32
  have hsp32_al : (rb.sp - 32#64).toNat % 16 = 0 := stack_base_align16 hsp hsp_bound
  have _hargs_al : (rb.sp - 32#64).toNat % 8 = 0 := by omega
  have _hargs_bd : (rb.sp - 32#64).toNat + 16 ≤ 2 ^ 64 := by
    have := stack_off_toNat hsp_bound (off := 0) (by decide); simp at this; have := rb.sp.isLt; omega
  refine reaches_with_roData hcode hro62 fun hsub hcode' hroBd => ?_
  have _hroBd2 : (pl.atomAddr str1_1_off62Atom.id).toNat + 2 ≤ 2 ^ 64 := hroBd
  have htpl_eq : str1_1_off62Atom.bytes = [0xc0#8, 0x00#8] := rfl
  rw [htpl_eq] at hsub hcode' ⊢
  sym_steps
  have hcb : ∀ (fmtPtr0 : BitVec 64), fmtPtr0.toNat % 8 = 0 → fmtPtr0.toNat + 24 ≤ 2 ^ 64 →
      AbiCallOk onExit (pl.atomAddr nonZeroU8FmtAtom.id)
        (ctx ∗ ptsTo (pl.atomAddr str1_1_off62Atom.id) .discarded [0xc0#8, 0x00#8])
        (LinkPanicHookFmt3.fmtOneCbArgSpec (64 + Nat.max 160 wsStackNeed)
          (ptsToU8 rb.x0 vdq v) preRecv (fun failed => ⌜failed = false⌝ ∗ postRecv)
          rb.x0 fmtPtr0 dataPtr vtablePtr) := fun fmtPtr0 hfal hfbd =>
    AbiCallOk.mono_ctx hsub (directFmtArg_to_oneCb
      (direct_nonzero_u8_display_ok wsStackNeed preRecv postRecv rb.x0 fmtPtr0 dataPtr
        vtablePtr writeStrFn vdq v hself_bnd hfal hfbd hpl hfmt hplPh hctxPh hsym_u8
        halias_203 hcode_u8 hvt_align hvt_slot hws))
  have hfw := fmt_write_one_cb_sym_ok (64 + Nat.max 160 wsStackNeed) (ptsToU8 rb.x0 vdq v)
    preRecv (fun failed => ⌜failed = false⌝ ∗ postRecv) dataPtr vtablePtr writeStrFn
    (pl.atomAddr str1_1_off62Atom.id) .discarded (rb.sp - 32#64) rb.x0
    (pl.atomAddr nonZeroU8FmtAtom.id) .full hvt_align (Entails.trans hsub hvt_slot)
    hplPh (Entails.trans hsub hctxPh) hcb
  have _hstack_fw : 112 + (64 + Nat.max 160 wsStackNeed) ≤ 208 + Nat.max 160 wsStackNeed - 32 := by
    omega
  sym_call hfw
  sym_open_inv as ⟨failed⟩
  subst_vars
  sym_steps
  refine reaches_forget_ptsTo_at (rb.sp - 32#64) 16 (by sep_cancel; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo_at (rb.sp - 32#64 + 16#64) 16 (by sep_cancel; exact Entails.rfl) (by simp) ?_
  have hun32 : (ptsToUninit (rb.sp - 32#64) 16 ∗ ptsToUninit (rb.sp - 32#64 + 16#64) 16) =
      ptsToUninit (rb.sp - 32#64) 32 :=
    (ptsToUninit_add (addr := rb.sp - 32#64) (m := 16) (n := 16) (by decide)).symm
  sep_rw [Entails.of_eq hun32]
  sym_stack_free
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn _ ∗
    (StackBelow rb.sp (208 + Nat.max 160 wsStackNeed) ∗
      ptsTo rb.x0 vdq [v] ∗
      ptsTo rb.x1 .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
      ⌜rb_ret.x0.truncate 32 = 0#32⌝ ∗ postRecv))
    (by sep_cancel) ?_
  sym_ret

end LibsignalBinary.Proofs.Cli.LinkExtProtocol2b
