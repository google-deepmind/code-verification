/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDropSpe -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Cli.StoresDrop1

/-!
# `libsignal_cli_handshake` `drop_glue<SignalProtocolError>` Contracts (`Cli.HandshakeDrops1`)

Proves `0-sorry` `AbiCallOk` contracts for `handshakeDropGlueSpeAtom` (`0x258384`, `46i`)
parameterized directly over `CliHrmPlacement` and `CliHrmLoadedCtx` (reusing `StoresDropSpe`
specifications `dropGlueSpeValSpec`, `dropGlueSpeAnySpec`, and `dropGlueSpeSpec`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDrops1

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches ReachesAt
  pers_dup sepConj_assoc sepConj_elim_right sepConj_mono_left sepConj_mono_right
)
open Carbon.ObjLink (
  LinkPlacement CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_extract_slice
)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (SignalProtocolError)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own SpeRuntimeVal SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn
  SignalProtocolErrorOwn speTagBaseWord vecNoneNicheWord isSpeCopyTag isSpeStringTag
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  CliStoresDropPlacement reaches_bind_framed reaches_finish_tail_dealloc
  reaches_forget_ptsTo reaches_merge_uninit reaches_forget_vecHdr24
  reaches_forget_vec_data reaches_forget_niche_tail ofNat64_eq_zero_iff CsAboveX19
)
open LibsignalBinary.Proofs.Cli.StoresDropSpe (
  dropGlueSpeValSpec dropGlueSpeAnySpec dropGlueSpeSpec
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  handshakeDropGlueSpeAtom handshakeDropGlueSpeJtAtom
  hrm_ctx_drop_spe hrm_ctx_spe_jt getLsbD_63_false_of_toNat_lt reaches_pure_4th
)
open LibsignalBinary.Generated.Cli (
  libsignal_cli_handshake_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId
)

local macro "prove_cs" : tactic => `(tactic|
  (try dsimp only [CsAboveX19] at *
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
  (dsimp only [CsAboveX19] at $h:ident;
   rcases $h:ident with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩))

private theorem spe_tag_facts {tag : Nat} (hle : tag ≤ 34) :
    (speTagBaseWord + BitVec.ofNat 64 tag) ^^^ 0x8000000000000000#64 = BitVec.ofNat 64 tag ∧
    decide (BitVec.ofNat 64 tag < 35#64) = true ∧
    decide (27#64 < BitVec.ofNat 64 tag) = decide (27 < tag) := by
  have hdec : ∀ t : Nat, t ≤ 34 →
      (speTagBaseWord + BitVec.ofNat 64 t) ^^^ 0x8000000000000000#64 = BitVec.ofNat 64 t ∧
      decide (BitVec.ofNat 64 t < 35#64) = true ∧
      decide (27#64 < BitVec.ofNat 64 t) = decide (27 < t) := by decide
  exact hdec tag hle

private theorem hs_spe_jt_copy_byte {tag : Nat} (hle : tag ≤ 27) (hcopy : isSpeCopyTag tag = true) :
    handshakeDropGlueSpeJtAtom.bytes.getD tag 0#8 = 27#8 := by
  have hdec : ∀ t : Nat, t ≤ 27 → isSpeCopyTag t = true →
      handshakeDropGlueSpeJtAtom.bytes.getD t 0#8 = 27#8 := by decide
  exact hdec tag hle hcopy

private theorem hs_spe_jt_string_byte {tag : Nat} (hstr : isSpeStringTag tag = true) :
    tag ≤ 27 ∧ handshakeDropGlueSpeJtAtom.bytes.getD tag 0#8 = 0#8 := by
  have hlt : tag < 28 := by
    by_contra hge
    have hgt : 27 < tag := by omega
    simp [isSpeStringTag, show tag ≠ 0 by omega, show tag ≠ 1 by omega,
      show tag ≠ 12 by omega, show tag ≠ 18 by omega, show tag ≠ 22 by omega,
      show tag ≠ 24 by omega, show tag ≠ 25 by omega, show tag ≠ 27 by omega] at hstr
  have hdec : ∀ t : Nat, t < 28 → isSpeStringTag t = true →
      t ≤ 27 ∧ handshakeDropGlueSpeJtAtom.bytes.getD t 0#8 = 0#8 := by decide
  exact hdec tag hlt hstr

private theorem hs_spe_jt_19_byte :
    handshakeDropGlueSpeJtAtom.bytes.getD 19 0#8 = 19#8 := by decide

private theorem hs_spe_jt_slice_eq {idx : Nat} (hle : idx ≤ 27) :
    idx + 1 ≤ handshakeDropGlueSpeJtAtom.size ∧
    (handshakeDropGlueSpeJtAtom.bytes.drop idx).take 1 =
      [handshakeDropGlueSpeJtAtom.bytes.getD idx 0#8] := by
  have hdec : ∀ i : Nat, i ≤ 27 →
      i + 1 ≤ handshakeDropGlueSpeJtAtom.size ∧
      (handshakeDropGlueSpeJtAtom.bytes.drop i).take 1 =
        [handshakeDropGlueSpeJtAtom.bytes.getD i 0#8] := by decide
  exact hdec idx hle

private theorem spe_snf_some_flags {cap : Nat} (h1 : 1 ≤ cap) (h63 : cap < 2 ^ 63) :
    ¬ ((BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64) < 35#64) ∧
    ConditionHolds .HI (Carbon.addPState (BitVec.ofNat 64 cap - 1#64) 3#64) = false := by
  have hcap_toNat : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmsb_f : (BitVec.ofNat 64 cap).getLsbD 63 = false :=
    getLsbD_63_false_of_toNat_lt (by rw [hcap_toNat]; exact h63)
  constructor
  · intro hlt
    rw [BitVec.lt_def] at hlt
    have hbit63 : (BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64).getLsbD 63 = true := by
      rw [BitVec.getLsbD_xor, hmsb_f]; decide
    have hge : 2 ^ 63 ≤ (BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64).toNat :=
      Nat.ge_two_pow_of_testBit hbit63
    change (BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64).toNat < 35 at hlt
    omega
  · have hsub : (BitVec.ofNat 64 cap - 1#64).toNat = cap - 1 := by
      rw [BitVec.toNat_sub_of_le]
      · rw [hcap_toNat]; rfl
      · rw [BitVec.le_def, hcap_toNat]; change 1 ≤ cap; exact h1
    dsimp [ConditionHolds, Carbon.addPState, Carbon.AddWithCarry]
    simp only [Bool.and_eq_false_iff]
    left
    rw [BitVec.msb_eq_toNat]
    simp only [BitVec.toNat_add, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : (BitVec.ofNat 64 cap - 1#64).toNat < 2 ^ 65)]
    rw [hsub, decide_eq_false_iff_not]
    change ¬ (2 ^ 64 ≤ (0 + (3 + (cap - 1)) % 2 ^ 65) % 2 ^ 65)
    omega

private theorem reaches_drop_3rd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D : SepProp} {post : BitVec 64 → SepProp} (hk : Reaches onExit pc (A ∗ B ∗ D) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D) post :=
  Reaches.mono_pre (sepConj_mono_right A (sepConj_mono_right B (sepConj_elim_right C D))) hk

private theorem reaches_with_hs_jt_byte {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc1 pc2 : BitVec 64} {ctx P Q : SepProp} [SepPersistent ctx]
    (hro : ctx ⊢ RODataAtomLoaded handshakeDropGlueSpeJtAtom pl) (idx : Nat) (hle : idx ≤ 27)
    (hk : ReachesAt onExit pc1 pc2
      (ctx ∗ ptsTo (pl.atomAddr libsignal_cli_handshake_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId +
        BitVec.ofNat 64 idx) .discarded [handshakeDropGlueSpeJtAtom.bytes.getD idx 0#8] ∗ P) Q) :
    ReachesAt onExit pc1 pc2 (ctx ∗ P) Q := by
  unfold ReachesAt at hk ⊢; obtain ⟨hsub, htake⟩ := hs_spe_jt_slice_eq hle
  have hslice : RODataAtomLoaded handshakeDropGlueSpeJtAtom pl ⊢
      ptsTo (pl.atomAddr libsignal_cli_handshake_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId +
        BitVec.ofNat 64 idx) .discarded [handshakeDropGlueSpeJtAtom.bytes.getD idx 0#8] := by
    change RODataAtomLoaded handshakeDropGlueSpeJtAtom pl ⊢
      ptsTo (pl.atomAddr handshakeDropGlueSpeJtAtom.id + BitVec.ofNat 64 idx) .discarded
        [handshakeDropGlueSpeJtAtom.bytes.getD idx 0#8]
    rw [← htake]; exact roDataAtomLoaded_extract_slice hsub
  have hdup := Entails.trans (Entails.of_eq (pers_dup ctx))
    (sepConj_mono_right ctx (Entails.trans hro hslice))
  exact Reaches.mono_pre
    (Entails.trans (sepConj_mono_left P hdup) (by rw [sepConj_assoc]; exact Entails.rfl)) hk

private theorem jt_pc_0 (jtStart : BitVec 64) :
    jtStart + 64#64 + BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) <<< 2 = jtStart + 0x40#64 := by bv_omega
private theorem jt_pc_19 (jtStart : BitVec 64) :
    jtStart + 64#64 + BitVec.zeroExtend 64 (BitVec.truncate 32 19#64) <<< 2 = jtStart + 0x8c#64 := by bv_omega
private theorem jt_pc_27 (jtStart : BitVec 64) :
    jtStart + 64#64 + BitVec.zeroExtend 64 (BitVec.truncate 32 27#64) <<< 2 = jtStart + 0xac#64 := by bv_omega

private theorem hs_spe_jt_19_const {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hcode : ctx ⊢ CodeAtomLoaded handshakeDropGlueSpeAtom pl)
    (hro : ctx ⊢ RODataAtomLoaded handshakeDropGlueSpeJtAtom pl) (rb0 rbInit : MachineRegs)
    (w : BitVec 64) (hsp : rbInit.sp = rb0.sp - 32#64) (hcs0 : CsAboveX19 rb0 rbInit)
    (hlt_f : ¬ ((w ^^^ 0x8000000000000000#64) < 35#64))
    (hhi_t : ConditionHolds .HI (Carbon.addPState (w - 1#64) 3#64) = true) :
    ReachesAt onExit (pl.atomAddr handshakeDropGlueSpeAtom.id + 0x0c#64)
      (pl.atomAddr handshakeDropGlueSpeAtom.id + 0xac#64)
      (ctx ∗ (regsOwn rbInit ∗ ptsToU64 rbInit.x0 .full w))
      (∃ₛ rb1, ⌜rb1.sp = rb0.sp - 32#64 ∧ CsAboveX19 rb0 rb1⌝ ∗
        regsOwn rb1 ∗ ptsToU64 rbInit.x0 .full w) := by
  refine reaches_with_hs_jt_byte hro 19 (by decide) ?_; unfold ReachesAt; rw [hs_spe_jt_19_byte]
  sym_steps to 0x20; simp only [hlt_f, decide_false, Bool.false_eq_true, ↓reduceIte]
  sym_steps to 0x3c; sym_step; rw [jt_pc_19]; sym_steps to 0x94; sym_branch _hbhi
  sym_bind_regs rb1; refine reaches_drop_3rd ?_; sym_pack_post [rb1]; prove_cs

theorem handshake_drop_glue_spe_val_hrm_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (rv : SpeRuntimeVal)
    (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr handshakeDropGlueSpeAtom.id) ctx
      (dropGlueSpeValSpec m.Heap m.Block selfPtr rv physAvail slotsAvail m.freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded handshakeDropGlueSpeAtom pl := hrm_ctx_drop_spe hctx
  have hro : ctx ⊢ RODataAtomLoaded handshakeDropGlueSpeJtAtom pl := hrm_ctx_spe_jt hctx
  have hsd_pl : CliStoresDropPlacement pl := ⟨hpl.runtime, hpl.no_veneers⟩
  have hven58 := hpl.no_veneers handshakeDropGlueSpeAtom.id 0x58
  have hvenA8 := hpl.no_veneers handshakeDropGlueSpeAtom.id 0xa8
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueSpeValSpec]
  cases rv with
  | copy tag payload40 =>
    dsimp only [SignalProtocolErrorValOwn]; sym_open_inv as ⟨hx0, _, hcopy, hpl40⟩; subst hx0
    have htag34 : tag ≤ 34 := by
      simp only [isSpeCopyTag, Bool.and_eq_true, decide_eq_true_eq] at hcopy; exact hcopy.1.1.1
    obtain ⟨hxor, hlt35, hgt27⟩ := spe_tag_facts htag34
    sym_stack_alloc 32; by_cases hle27 : tag ≤ 27
    · have hbyte := hs_spe_jt_copy_byte hle27 hcopy
      have hgt_f : decide (27 < tag) = false := decide_eq_false (by omega)
      sym_steps to 0x0c; sym_bind_regs rbInit
      have hs_jt : ReachesAt onExit (pl.atomAddr handshakeDropGlueSpeAtom.id + 0x0c#64)
          (pl.atomAddr handshakeDropGlueSpeAtom.id + 0xac#64)
          (ctx ∗ (regsOwn rbInit ∗ ptsToU64 rb0.x0 .full (speTagBaseWord + BitVec.ofNat 64 tag)))
          (∃ₛ rb1, ⌜rb1.sp = rb0.sp - 32#64 ∧ CsAboveX19 rb0 rb1⌝ ∗
            regsOwn rb1 ∗ ptsToU64 rb0.x0 .full (speTagBaseWord + BitVec.ofNat 64 tag)) := by
        refine reaches_with_hs_jt_byte hro tag hle27 ?_; unfold ReachesAt; rw [hbyte]
        sym_steps to 0x24; sym_branch hbhi
        · simp only [hxor, hlt35, ↓reduceIte, hgt27, hgt_f] at hbhi; cases hbhi
        · simp only [hxor, hlt35, ↓reduceIte]; sym_steps to 0x3c; sym_step; rw [jt_pc_27]
          sym_bind_regs rb1; refine reaches_drop_3rd ?_; sym_pack_post [rb1]; prove_cs
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs_jt ?_
      sym_open_inv as ⟨rb1, hsp1, hcs1⟩
      have hr1 : rb1 = { rb1 with sp := rb0.sp - 32#64 } := by cases rb1; subst hsp1; rfl
      rw [hr1]; sym_steps; sym_stack_free
      refine reaches_forget_niche_tail rb0.x0 _ 48 (by sep_frame; exact Entails.rfl) (by omega) ?_
      unpack_cs hcs1; sym_ret
    · have hgt_t : decide (27 < tag) = true := decide_eq_true (by omega)
      sym_steps to 0x24; sym_branch hbhi
      · sym_steps; sym_stack_free
        refine reaches_forget_niche_tail rb0.x0 _ 48 (by sep_frame; exact Entails.rfl) (by omega) ?_
        sym_ret
      · simp only [hxor, hlt35, ↓reduceIte, hgt27, hgt_t] at hbhi; cases hbhi
  | withString tag strBytes tail16 =>
    dsimp only [SignalProtocolErrorValOwn]; sym_open_inv as ⟨hx0, _, hstr, htail16⟩; subst hx0
    obtain ⟨hle27, hbyte⟩ := hs_spe_jt_string_byte hstr
    obtain ⟨hxor, hlt35, hgt27⟩ := spe_tag_facts (tag := tag) (by omega)
    have hgt_f : decide (27 < tag) = false := decide_eq_false (by omega)
    sym_stack_alloc 32; sym_steps to 0x0c; sym_bind_regs rbInit
    have hs_jt : ReachesAt onExit (pl.atomAddr handshakeDropGlueSpeAtom.id + 0x0c#64)
        (pl.atomAddr handshakeDropGlueSpeAtom.id + 0x40#64)
        (ctx ∗ (regsOwn rbInit ∗ ptsToU64 rb0.x0 .full (speTagBaseWord + BitVec.ofNat 64 tag)))
        (∃ₛ rb1, ⌜rb1.sp = rb0.sp - 32#64 ∧ rb1.x0 = rb0.x0 ∧ CsAboveX19 rb0 rb1⌝ ∗
          regsOwn rb1 ∗ ptsToU64 rb0.x0 .full (speTagBaseWord + BitVec.ofNat 64 tag)) := by
      refine reaches_with_hs_jt_byte hro tag hle27 ?_; unfold ReachesAt; rw [hbyte]
      sym_steps to 0x24; sym_branch hbhi
      · simp only [hxor, hlt35, ↓reduceIte, hgt27, hgt_f] at hbhi; cases hbhi
      · simp only [hxor, hlt35, ↓reduceIte]; sym_steps to 0x3c; sym_step; rw [jt_pc_0]
        sym_bind_regs rb1; refine reaches_drop_3rd ?_; sym_pack_post [rb1]; prove_cs
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs_jt ?_
    sym_open_inv as ⟨rb1, hsp1, hx0_1, hcs1⟩; sym_open_inv [RustVecU8Own]
    have hr1 : rb1 = { rb1 with sp := rb0.sp - 32#64, x0 := rb0.x0 } := by
      cases rb1; subst hsp1 hx0_1; rfl
    rw [hr1]; sym_steps to 0x44; sym_branch hcap0
    · have hc0 : cap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcap0; subst hc0; simp only [↓reduceIte]
      sym_steps; sym_stack_free
      refine reaches_forget_vecHdr24 (rb0.x0 + 8#64) _ _ _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo rb0.x0 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
      refine reaches_forget_ptsTo (rb0.x0 + 32#64) 16 (by sep_frame; exact Entails.rfl) htail16 ?_
      refine reaches_merge_uninit rb0.x0 8 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit rb0.x0 32 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
      unpack_cs hcs1; sym_ret
    · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcap0
      simp only [hc_ne, ↓reduceIte]
      refine reaches_forget_vec_data bufPtr cap strBytes (by omega) (by omega)
        (by sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x58; sym_stack_free
      refine reaches_forget_vecHdr24 (rb0.x0 + 8#64) _ _ _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo rb0.x0 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
      refine reaches_forget_ptsTo (rb0.x0 + 32#64) 16 (by sep_frame; exact Entails.rfl) htail16 ?_
      refine reaches_merge_uninit rb0.x0 8 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit rb0.x0 32 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
      sym_step; sym_bind_regs rbTail
      exact reaches_finish_tail_dealloc m rb0 rbTail bufPtr cap physAvail slotsAvail
        (32 + m.freeStackNeed) hsd_pl hrt_ctx hm hsp0 (by omega) rfl (by prove_cs)
        ⟨‹bufPtr ≠ 0#64›, rfl⟩ (by sep_frame)
  | sessionNotFound addrName tail =>
    cases addrName with
    | none =>
      dsimp only [SignalProtocolErrorValOwn]; sym_open_inv as ⟨hx0, _, htail40⟩; subst hx0
      sym_stack_alloc 32; sym_steps to 0x0c; sym_bind_regs rbInit
      have hs_jt := hs_spe_jt_19_const (onExit := onExit) hcode hro rb0 rbInit vecNoneNicheWord
        rfl (by prove_cs) (by decide) (by decide)
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs_jt ?_
      sym_open_inv as ⟨rb1, hsp1, hcs1⟩
      have hr1 : rb1 = { rb1 with sp := rb0.sp - 32#64 } := by cases rb1; subst hsp1; rfl
      rw [hr1]; sym_steps; sym_stack_free
      refine reaches_forget_niche_tail rb0.x0 _ 48 (by sep_frame; exact Entails.rfl) (by omega) ?_
      unpack_cs hcs1; sym_ret
    | some nameBytes =>
      dsimp only [SignalProtocolErrorValOwn]; sym_open_inv as ⟨hx0, _, htail24⟩; subst hx0
      sym_open_inv [RustVecU8Own]; sym_stack_alloc 32; sym_steps to 0x0c; sym_bind_regs rbInit
      by_cases hc0 : cap = 0
      · subst hc0; simp only [↓reduceIte]
        have hs_jt := hs_spe_jt_19_const (onExit := onExit) hcode hro rb0 rbInit 0#64
          rfl (by prove_cs) (by decide) (by decide)
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs_jt ?_
        sym_open_inv as ⟨rb1, hsp1, hcs1⟩
        have hr1 : rb1 = { rb1 with sp := rb0.sp - 32#64 } := by cases rb1; subst hsp1; rfl
        rw [hr1]; sym_steps; sym_stack_free
        refine reaches_forget_vecHdr24 rb0.x0 _ _ _ (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo (rb0.x0 + 24#64) 24 (by sep_frame; exact Entails.rfl) htail24 ?_
        refine reaches_merge_uninit rb0.x0 24 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
        unpack_cs hcs1; sym_ret
      · simp only [hc0, ↓reduceIte]
        obtain ⟨hlt35_f, hhi_f⟩ := spe_snf_some_flags (by omega) ‹cap < 2 ^ 63›
        have hs_jt : ReachesAt onExit (pl.atomAddr handshakeDropGlueSpeAtom.id + 0x0c#64)
            (pl.atomAddr handshakeDropGlueSpeAtom.id + 0x98#64)
            (ctx ∗ (regsOwn rbInit ∗ ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap)))
            (∃ₛ rb1, ⌜rb1.sp = rb0.sp - 32#64 ∧ rb1.x0 = rb0.x0 ∧
              rb1.x1 = BitVec.ofNat 64 cap ∧ CsAboveX19 rb0 rb1⌝ ∗
              regsOwn rb1 ∗ ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap)) := by
          refine reaches_with_hs_jt_byte hro 19 (by decide) ?_; unfold ReachesAt
          rw [hs_spe_jt_19_byte]
          sym_steps to 0x20; simp only [hlt35_f, decide_false, Bool.false_eq_true, ↓reduceIte]
          sym_steps to 0x3c; sym_step; rw [jt_pc_19]; sym_steps to 0x94; sym_branch _hbhi
          sym_bind_regs rb1; refine reaches_drop_3rd ?_; sym_pack_post [rb1]; prove_cs
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs_jt ?_
        sym_open_inv as ⟨rb1, hsp1, hx0_1, hx1_1, hcs1⟩
        refine reaches_forget_vec_data bufPtr cap nameBytes (by omega) (by omega)
          (by sep_frame; exact Entails.rfl) ?_
        have hr1 : rb1 = { rb1 with sp := rb0.sp - 32#64, x0 := rb0.x0, x1 := BitVec.ofNat 64 cap } := by
          cases rb1; subst hsp1 hx0_1 hx1_1; rfl
        rw [hr1]; sym_steps to 0xa8; sym_stack_free
        refine reaches_forget_vecHdr24 rb0.x0 _ _ _ (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo (rb0.x0 + 24#64) 24 (by sep_frame; exact Entails.rfl) htail24 ?_
        refine reaches_merge_uninit rb0.x0 24 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
        sym_step; sym_bind_regs rbTail
        exact reaches_finish_tail_dealloc m rb0 rbTail bufPtr cap physAvail slotsAvail
          (32 + m.freeStackNeed) hsd_pl hrt_ctx hm hsp0 (by omega) rfl (by prove_cs)
          ⟨‹bufPtr ≠ 0#64›, rfl⟩ (by sep_frame)

theorem handshake_drop_glue_spe_any_hrm_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr handshakeDropGlueSpeAtom.id) ctx
      (dropGlueSpeAnySpec m.Heap m.Block selfPtr physAvail slotsAvail m.freeStackNeed) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [dropGlueSpeAnySpec, SignalProtocolErrorAnyOwn]
  refine reaches_pure_4th fun hx0 => ?_
  rw [Carbon.sepExists_sepConj_left, Carbon.sepExists_sepConj_right, Carbon.sepExists_sepConj_right,
    Carbon.sepExists_sepConj_right]
  refine Reaches.exists_left fun rv => ?_
  have hval := handshake_drop_glue_spe_val_hrm_ok m selfPtr rv physAvail slotsAvail
    hpl hctx hrt_ctx hm rb (32 + m.freeStackNeed) hsp (Nat.le_refl _)
  dsimp only [dropGlueSpeValSpec] at hval
  refine Reaches.mono_pre ?_ hval
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  exact Carbon.pure_sepConj_intro_left hx0 Entails.rfl

theorem handshake_drop_glue_spe_hrm_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (err : SignalProtocolError)
    (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr handshakeDropGlueSpeAtom.id) ctx
      (dropGlueSpeSpec m.Heap m.Block selfPtr err physAvail slotsAvail m.freeStackNeed) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [dropGlueSpeSpec, SignalProtocolErrorOwn]
  refine reaches_pure_4th fun hx0 => ?_
  rw [Carbon.sepExists_sepConj_left, Carbon.sepExists_sepConj_right, Carbon.sepExists_sepConj_right,
    Carbon.sepExists_sepConj_right]
  refine Reaches.exists_left fun rv => ?_
  simp only [sepConj_assoc]
  refine reaches_pure_4th fun _ => ?_
  have hval := handshake_drop_glue_spe_val_hrm_ok m selfPtr rv physAvail slotsAvail
    hpl hctx hrt_ctx hm rb (32 + m.freeStackNeed) hsp (Nat.le_refl _)
  dsimp only [dropGlueSpeValSpec] at hval
  refine Reaches.mono_pre ?_ hval
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  exact Carbon.pure_sepConj_intro_left hx0 Entails.rfl

end LibsignalBinary.Proofs.Cli.HandshakeDrops1
