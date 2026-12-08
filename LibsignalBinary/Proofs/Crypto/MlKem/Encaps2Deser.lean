/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Prologue -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2DeserA
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Simd
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Step

/-!
# Combined Prologue & Phases `P0..P3` (`+0x0000 .. +0x0710`) (`LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Deser`)

Combines `step_prologue_p0` (`Encaps2Prologue`) with the three 12-bit deserialization loops
(`Encaps2DeserA`) and three `memcpy` calls (`+0x051c`, `+0x0610`, `+0x070c`) to establish the
state at `+0x0710` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Deser

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep.Pure (leBytes128_length)
open AtomSep (AbiCallOk Dfrac SepProp SepPersistent Entails MachineRegs Reaches
  ptsTo ptsTo_append ptsTo_uninit_of_full ptsToUninit ptsToUninit_add
  regsOwn StackBelow sepConj_mono sepConj_mono_left sepConj_mono_right)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.MuslRust (memcpyAtom
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 memcpy_uninit_sym_ok)
open CryptoGames.MLKEM (Poly16 byteDecodeRaw)
open LibsignalBinary.Generated.Crypto (cst16_off3b70Atom)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (shiftPl)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs (
  cst3b70Vec poly16ToBytes poly16ToBytes_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Prologue (
  encaps2Atom bind_regs2 drop_pers calleeSaveFrame with_subAtom
  uninitSlots ptsToUninit_eq_uninitSlots zeroSlots16 zeroSlots16_eq_ptsTo
  uninitSlots32 pairSlots32 ptsToUninit_eq_uninitSlots32 step_prologue_p0
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2DeserA (
  segP1 segP2 segP3
  segP1_len segP1_norel segP1_al segP2_len segP2_norel segP2_al segP3_len segP3_norel segP3_al
  subslice_p1 subslice_p2 subslice_p3
  ekSlots24 ptsTo_eq_ekSlots24 tHatPairFn pairSlots32_tHat_eq_ptsTo
  step_p1_loop step_p2_loop step_p3_loop
)

attribute [local simp] memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30

private theorem drop_code {a : AtomSep.ObjLink.CodeAtom} {pl : LinkPlacement} {Q : SepProp} :
    CodeAtomLoaded a pl ∗ Q ⊢ Q := drop_pers

private theorem with_codeAtom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P : SepProp} [SepPersistent ctx] {pc : BitVec 64} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded encaps2Atom pl)
    (hhas_ctx : P ⊢ ctx ∗ P := by sep_cancel)
    (hk : Reaches onExit pc (CodeAtomLoaded encaps2Atom pl ∗ P) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hhas_ctx (sepConj_mono_left P hcode)) hk

private theorem eq_set_sp (rb : MachineRegs) {s : BitVec 64} (h : rb.sp = s) :
    rb = { rb with sp := s } := by
  cases rb; subst h; rfl

private theorem eq_set_sp_v3 (rb : MachineRegs) {s : BitVec 64} {v : BitVec 128}
    (hsp : rb.sp = s) (hv3 : rb.simd.v3 = v) :
    rb = { rb with sp := s, simd := { rb.simd with v3 := v } } := by
  cases rb with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ simd =>
  cases simd; dsimp only at hsp hv3; subst hsp hv3; rfl

private theorem eq_set_sp_x21 (rb : MachineRegs) {s x : BitVec 64}
    (hsp : rb.sp = s) (hx21 : rb.x21 = x) :
    rb = { rb with sp := s, x21 := x } := by
  cases rb; dsimp only at hsp hx21; subst hsp hx21; rfl

/-! ## 3. Combined Prologue + `P0..P3` (`+0x0000 .. +0x0710`) -/

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
theorem step_encaps2_p0_p3 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx R : SepProp} [SepPersistent ctx]
    {dqEs dqEk : Dfrac} {es ek : List (BitVec 8)}
    {rb0 : MachineRegs} {cap : Nat} {sretPtr esPtr ekPtr : BitVec 64}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded encaps2Atom pl)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hro_3b70 : ctx ⊢ RODataAtomLoaded cst16_off3b70Atom pl)
    (hsym_mc : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hven0 : pl.veneerAt encaps2Atom.id 0x051c = none)
    (hven1 : pl.veneerAt encaps2Atom.id 0x0610 = none)
    (hven2 : pl.veneerAt encaps2Atom.id 0x070c = none)
    (hsp0_al : rb0.sp.toNat % 16 = 0)
    (hcap : 6128 ≤ cap)
    (hesLen : es.length = 2080) (hekLen : ek.length = 1152)
    (hx8 : rb0.x8 = sretPtr) (hx0 : rb0.x0 = esPtr) (hx1 : rb0.x1 = ekPtr)
    (hcont : ∀ rb : MachineRegs,
      let spCS := rb0.sp - 128#64
      let sp := (spCS - 4096#64) - 0x770#64
      let tHat0 : Poly16 := (byteDecodeRaw 12 ((ek.drop 0).take 384)).map (BitVec.ofNat 16 ·)
      let tHat1 : Poly16 := (byteDecodeRaw 12 ((ek.drop 384).take 384)).map (BitVec.ofNat 16 ·)
      let tHat2 : Poly16 := (byteDecodeRaw 12 ((ek.drop 768).take 384)).map (BitVec.ofNat 16 ·)
      sp.toNat + 6128 ≤ 2 ^ 64 →
      sp.toNat % 16 = 0 →
      rb.sp = sp → rb.x19 = sretPtr →
      rb.x20 = sp + 0xf70#64 → rb.x21 = sp + 0x1570#64 →
      rb.x24 = rb0.x24 ∧ rb.x25 = rb0.x25 ∧ rb.x26 = rb0.x26 ∧ rb.x27 = rb0.x27 →
      Reaches onExit (pl.atomAddr encaps2Atom.id + 0x0710#64)
        (ctx ∗ regsOwn rb ∗ StackBelow sp (cap - 6128) ∗
          calleeSaveFrame spCS rb0 ∗
          ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek ∗
          ptsToUninit sp 0xd0 ∗
          ptsTo (sp + 0xd0#64) .full es ∗
          ptsTo (sp + 0x8f0#64) .full (List.replicate 128 0#8) ∗
          ptsToUninit (sp + 0x970#64) 512 ∗
          ptsToUninit (sp + 0xb70#64) 512 ∗
          ptsToUninit (sp + 0xd70#64) 512 ∗
          ptsTo (sp + 0xf70#64) .full (poly16ToBytes tHat0) ∗
          ptsTo (sp + 0x1170#64) .full (poly16ToBytes tHat1) ∗
          ptsTo (sp + 0x1370#64) .full (poly16ToBytes tHat2) ∗
          ptsToUninit (sp + 0x1570#64) 512 ∗ R) post) :
    Reaches onExit (pl.atomAddr encaps2Atom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗
        ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek ∗ R) post := by
  refine Reaches.mono_pre (by sep_perm)
    (step_prologue_p0 (dqEs := dqEs) (R := ptsTo ekPtr dqEk ek ∗ R)
      hcode hro_3b70 hsp0_al hcap hesLen hx8 hx0 hx1
      fun rbP0 hsp_va hsp_al hspP0 hx1P0 hx8P0 hx9P0 hx19P0 hx20P0 hx21P0 hx22P0 hx24P0 hv1P0 hv3P0 => ?_)
  set spCS := rb0.sp - 128#64
  set sp := (spCS - 4096#64) - 0x770#64
  have hsp_va' : sp.toNat + 6128 ≤ 2 ^ 64 := hsp_va
  have hsp_off (off : Nat) (hoff : off < 6128) : (sp + BitVec.ofNat 64 off).toNat = sp.toNat + off := by
    have ho : (BitVec.ofNat 64 off).toNat = off := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_add_of_lt (by rw [ho]; omega), ho]
  -- Split `ek` into `ek0`, `ek1`, `ek2` (384 B each) and `sp + 0x00..0xd0` into `0xc0 + 16`
  let ek0 := (ek.drop 0).take 384
  let ek1 := (ek.drop 384).take 384
  let ek2 := (ek.drop 768).take 384
  have hek0_len : ek0.length = 384 := by simp [ek0, hekLen]
  have hek1_len : ek1.length = 384 := by simp [ek1, hekLen]
  have hek2_len : ek2.length = 384 := by simp [ek2, hekLen]
  have hek_split :
      ptsTo ekPtr dqEk ek =
        (ptsTo ekPtr dqEk ek0 ∗ ptsTo (ekPtr + 0x180#64) dqEk ek1 ∗ ptsTo (ekPtr + 0x300#64) dqEk ek2) := by
    have heq_ek : ek = ek0 ++ (ek1 ++ ek2) := by
      dsimp only [ek0, ek1, ek2]
      rw [List.drop_zero,
          show (ek.drop 768).take 384 = ek.drop 768 by apply List.take_of_length_le; simp [hekLen],
          show (ek.drop 384).take 384 ++ ek.drop 768 = ek.drop 384 by
            have := List.take_append_drop 384 (ek.drop 384)
            rw [List.drop_drop] at this; exact this,
          List.take_append_drop]
    conv_lhs => rw [heq_ek]
    rw [ptsTo_append (by rw [hek0_len, List.length_append, hek1_len, hek2_len]; decide),
        hek0_len, show BitVec.ofNat 64 384 = 0x180#64 from rfl,
        ptsTo_append (by rw [hek1_len, hek2_len]; decide),
        hek1_len, show (ekPtr + 0x180#64) + 0x180#64 = ekPtr + 0x300#64 by rw [BitVec.add_assoc]; rfl]
  have hd0_split : ptsToUninit sp 0xd0 = (ptsToUninit sp 0xc0 ∗ ptsToUninit (sp + 0xc0#64) 16) :=
    ptsToUninit_add (m := 0xc0) (n := 16) (by decide)
  sep_rw [hek_split]
  sep_rw [hd0_split]
  -- P1: +0x04b8 .. +0x051c + bl memcpy
  have hp1_slots :
      (ptsTo ekPtr dqEk ek0 ∗ ptsToUninit (sp + 0x1570#64) 512) =
      (ekSlots24 dqEk ek0 16 ekPtr (24 * 0) ∗
       uninitSlots32 16 ((sp + 0x1570#64) + BitVec.ofNat 64 (32 * 0))) := by
    rw [ptsTo_eq_ekSlots24 dqEk ek0 ekPtr hek0_len,
        show (512 : Nat) = 32 * 16 from rfl,
        ptsToUninit_eq_uninitSlots32 16 (sp + 0x1570#64) (by decide),
        Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  sep_rw [hp1_slots]
  refine with_subAtom hcode (subslice_p1 pl) (hstep := ?_)
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
    (step_p1_loop (dqEk := dqEk) (rb := rbP0) hek0_len 16 0 rfl (by decide) hx1P0 hx8P0 hx9P0 hv1P0 hv3P0
      fun rb1a hsp1a _ hx19_1a hx20_1a hx21_1a hx22_1a hx24_1a _ hv3_1a => ?_)
  -- Post-loop setup [0x0048..0x0064) inside segP1 (+0x0500..+0x051c)
  have hsp1a_sp : rb1a.sp = sp := hsp1a.trans hspP0
  have hsp1a_al : rb1a.sp.toNat % 16 = 0 := by rw [hsp1a_sp]; exact hsp_al
  rw [eq_set_sp_v3 rb1a hsp1a_sp hv3_1a]
  sym_encaps2_seg segP1 segP1_len segP1_norel segP1_al to 0x0064
  rw [show (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x4b8#64)).atomAddr segP1.id + 0x64#64 =
      pl.atomAddr encaps2Atom.id + 0x051c#64 by dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  have hp1_done :
      (ekSlots24 dqEk ek0 16 ekPtr (24 * 0) ∗
       pairSlots32 16 ((sp + 0x1570#64) + BitVec.ofNat 64 (32 * 0)) (fun i => tHatPairFn ek0 (0 + i))) =
      (ptsTo ekPtr dqEk ek0 ∗
       ptsTo (sp + 0x1570#64) .full (poly16ToBytes ((byteDecodeRaw 12 ek0).map (BitVec.ofNat 16 ·)))) := by
    simp only [Nat.mul_zero, Nat.zero_add, BitVec.add_zero]
    rw [← ptsTo_eq_ekSlots24 dqEk ek0 ekPtr hek0_len,
        pairSlots32_tHat_eq_ptsTo (sp + 0x1570#64) ek0 (by rw [hsp_off 0x1570 (by decide)]; omega)]
  sep_rw [hp1_done]
  refine with_codeAtom hcode (hk := ?_)
  have hmc0 := AbiCallOk.mono_ctx hmc_code
    (memcpy_uninit_sym_ok (onExit := onExit) .full
      (poly16ToBytes ((byteDecodeRaw 12 ek0).map (BitVec.ofNat 16 ·))) hsym_mc)
  have hlen_t0 : (poly16ToBytes ((byteDecodeRaw 12 ek0).map (BitVec.ofNat 16 ·))).length = 512 :=
    poly16ToBytes_length _
  have hva_f70 : (sp + 0xf70#64).toNat + 512 ≤ 2 ^ 64 := by rw [hsp_off 0xf70 (by decide)]; omega
  have hva_1570 : (sp + 0x1570#64).toNat + 512 ≤ 2 ^ 64 := by rw [hsp_off 0x1570 (by decide)]; omega
  sym_call hmc0
  repeat refine Reaches.mono_pre drop_code ?_
  -- Now at +0x0520! Demote sp+0x1570 to `uninitSlots sp 0x1570 16 32` for P2 zeroing
  apply bind_regs2; intro rbP1 hrbP1
  have hbupd_t0 :
      ptsTo (sp + 0x1570#64) .full (poly16ToBytes ((byteDecodeRaw 12 ek0).map (BitVec.ofNat 16 ·))) ⊢
      AtomSep.bupd (uninitSlots sp 0x1570 16 32) := by
    refine Entails.trans (ptsTo_uninit_of_full _ _) ?_
    rw [hlen_t0, show (512 : Nat) = 16 * 32 from rfl, ptsToUninit_eq_uninitSlots sp 0x1570 16 32 (by decide)]
    exact Entails.rfl
  refine AtomSep.Reaches.bupd_left (Q :=
    uninitSlots sp 0x1570 16 32 ∗
      (ctx ∗ regsOwn rbP1 ∗ StackBelow sp (cap - 6128) ∗
       calleeSaveFrame spCS rb0 ∗
       ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek0 ∗
       ptsTo (ekPtr + 0x180#64) dqEk ek1 ∗ ptsTo (ekPtr + 0x300#64) dqEk ek2 ∗
       ptsToUninit sp 0xc0 ∗ ptsTo (sp + 0xc0#64) .full (leBytes128 cst3b70Vec) ∗
       ptsTo (sp + 0xd0#64) .full es ∗
       ptsTo (sp + 0x8f0#64) .full (List.replicate 128 0#8) ∗
       ptsToUninit (sp + 0x970#64) 512 ∗ ptsToUninit (sp + 0xb70#64) 512 ∗
       ptsToUninit (sp + 0xd70#64) 512 ∗
       ptsTo (sp + 0xf70#64) .full (poly16ToBytes ((byteDecodeRaw 12 ek0).map (BitVec.ofNat 16 ·))) ∗
       ptsToUninit (sp + 0x1170#64) 512 ∗ ptsToUninit (sp + 0x1370#64) 512 ∗ R)) ?_ ?_
  · refine Entails.trans ?_
      (Entails.trans (sepConj_mono_left _ hbupd_t0) (AtomSep.bupd_frame_r _ _))
    sep_cancel
  -- P2: +0x0520 .. +0x0610 + bl memcpy
  refine with_subAtom hcode (subslice_p2 pl) (hstep := ?_)
  have hspP1 : rbP1.sp = sp := by subst hrbP1; rfl
  have hx19P1 : rbP1.x19 = sretPtr := by subst hrbP1; exact hx19_1a.trans hx19P0
  have hx20P1 : rbP1.x20 = ekPtr + 0x180#64 := by subst hrbP1; exact hx20_1a.trans hx20P0
  have hx21P1 : rbP1.x21 = sp + 0xf70#64 := by subst hrbP1; exact hx21_1a.trans hx21P0
  have hx22P1 : rbP1.x22 = ekPtr + 0x180#64 := by subst hrbP1; exact hx22_1a.trans hx22P0
  have hx23P1 : rbP1.x23 = sp + 0x1570#64 := by subst hrbP1; rfl
  have hx24P1 : rbP1.x24 = rb0.x24 ∧ rbP1.x25 = rb0.x25 ∧ rbP1.x26 = rb0.x26 ∧ rbP1.x27 = rb0.x27 := by
    subst hrbP1
    exact ⟨hx24_1a.1.trans hx24P0.1, hx24_1a.2.1.trans hx24P0.2.1,
           hx24_1a.2.2.1.trans hx24P0.2.2.1, hx24_1a.2.2.2.trans hx24P0.2.2.2⟩
  have hspP1_al : rbP1.sp.toNat % 16 = 0 := by rw [hspP1]; exact hsp_al
  have hlen_c0 : (leBytes128 cst3b70Vec).length = 16 := leBytes128_length _
  simp only [uninitSlots, Nat.reduceAdd, AtomSep.sepConj_emp]
  sym_encaps2_seg segP2 segP2_len segP2_norel segP2_al to 0x0090
  apply bind_regs2; intro rb2z hrb2z
  have h3b70_rd : Arm64.word128OfBytesLE (AtomSep.Pure.readSlice (leBytes128 cst3b70Vec) 0 16) 0 = cst3b70Vec := by
    have : AtomSep.Pure.readSlice (leBytes128 cst3b70Vec) 0 16 = leBytes128 cst3b70Vec := by
      unfold AtomSep.Pure.readSlice; rw [List.drop_zero]; exact List.take_of_length_le (by simp)
    rw [this]; exact AtomSep.Pure.word128OfBytesLE_leBytes128 cst3b70Vec
  -- Fold zeroed 32 x 16B slots into `uninitSlots32 16 (sp + 0x1570#64)` and split `ek1`
  have hz2_fold :
      zeroSlots16 sp 0x1570 32 ⊢ AtomSep.bupd (uninitSlots32 16 ((sp + 0x1570#64) + BitVec.ofNat 64 (32 * 0))) := by
    rw [zeroSlots16_eq_ptsTo sp 0x1570 32]
    refine Entails.trans (ptsTo_uninit_of_full _ _) ?_
    rw [List.length_replicate, ptsToUninit_eq_uninitSlots32 16 (sp + 0x1570#64) (by decide),
        Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact Entails.rfl
  refine Reaches.mono_pre (P' :=
    zeroSlots16 sp 0x1570 32 ∗
      (CodeAtomLoaded segP2 (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x520#64)) ∗
       ctx ∗ regsOwn rb2z ∗ StackBelow sp (cap - 6128) ∗
       calleeSaveFrame spCS rb0 ∗
       ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek0 ∗
       ekSlots24 dqEk ek1 16 (ekPtr + 0x180#64) (24 * 0) ∗
       ptsTo (ekPtr + 0x300#64) dqEk ek2 ∗
       ptsToUninit sp 0xc0 ∗ ptsTo (sp + 0xc0#64) .full (leBytes128 cst3b70Vec) ∗
       ptsTo (sp + 0xd0#64) .full es ∗
       ptsTo (sp + 0x8f0#64) .full (List.replicate 128 0#8) ∗
       ptsToUninit (sp + 0x970#64) 512 ∗ ptsToUninit (sp + 0xb70#64) 512 ∗
       ptsToUninit (sp + 0xd70#64) 512 ∗
       ptsTo (sp + 0xf70#64) .full (poly16ToBytes ((byteDecodeRaw 12 ek0).map (BitVec.ofNat 16 ·))) ∗
       ptsToUninit (sp + 0x1170#64) 512 ∗ ptsToUninit (sp + 0x1370#64) 512 ∗ R))
    (by
      rw [← ptsTo_eq_ekSlots24 dqEk ek1 (ekPtr + 0x180#64) hek1_len]
      simp only [zeroSlots16, Nat.reduceAdd, AtomSep.sepConj_emp]
      sep_frame) ?_
  refine AtomSep.Reaches.bupd_left
    (Entails.trans (sepConj_mono_left _ hz2_fold) (AtomSep.bupd_frame_r _ _)) ?_
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
    (step_p2_loop (dqEk := dqEk) (rb := rb2z) hek1_len 16 0 rfl (by decide)
      (by subst hrb2z; exact hx22P1) (by subst hrb2z; rfl) (by subst hrb2z; exact hx23P1)
      (by subst hrb2z; rfl) (by subst hrb2z; exact h3b70_rd)
      fun rb2a hsp2a _ hx19_2a hx20_2a hx21_2a hx24_2a _ => ?_)
  have hsp2a : rb2a.sp = sp := hsp2a.trans (by subst hrb2z; exact hspP1)
  have hsp2a_al : rb2a.sp.toNat % 16 = 0 := by rw [hsp2a]; exact hsp_al
  have hx21_2a' : rb2a.x21 = sp + 0xf70#64 := hx21_2a.trans (by subst hrb2z; exact hx21P1)
  rw [eq_set_sp_x21 rb2a hsp2a hx21_2a']
  sym_encaps2_seg segP2 segP2_len segP2_norel segP2_al to 0x00f0
  rw [show (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x520#64)).atomAddr segP2.id + 0xf0#64 =
      pl.atomAddr encaps2Atom.id + 0x0610#64 by dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  have hp2_done :
      (ekSlots24 dqEk ek1 16 (ekPtr + 0x180#64) (24 * 0) ∗
       pairSlots32 16 ((sp + 0x1570#64) + BitVec.ofNat 64 (32 * 0)) (fun i => tHatPairFn ek1 (0 + i))) =
      (ptsTo (ekPtr + 0x180#64) dqEk ek1 ∗
       ptsTo (sp + 0x1570#64) .full (poly16ToBytes ((byteDecodeRaw 12 ek1).map (BitVec.ofNat 16 ·)))) := by
    simp only [Nat.mul_zero, Nat.zero_add, BitVec.add_zero]
    rw [← ptsTo_eq_ekSlots24 dqEk ek1 (ekPtr + 0x180#64) hek1_len,
        pairSlots32_tHat_eq_ptsTo (sp + 0x1570#64) ek1 hva_1570]
  sep_rw [hp2_done]
  refine with_codeAtom hcode (hk := ?_)
  have hmc1 := AbiCallOk.mono_ctx hmc_code
    (memcpy_uninit_sym_ok (onExit := onExit) .full
      (poly16ToBytes ((byteDecodeRaw 12 ek1).map (BitVec.ofNat 16 ·))) hsym_mc)
  have hlen_t1 : (poly16ToBytes ((byteDecodeRaw 12 ek1).map (BitVec.ofNat 16 ·))).length = 512 :=
    poly16ToBytes_length _
  have hva_1170 : (sp + 0x1170#64).toNat + 512 ≤ 2 ^ 64 := by rw [hsp_off 0x1170 (by decide)]; omega
  sym_call hmc1
  repeat refine Reaches.mono_pre drop_code ?_
  -- Now at +0x0614! Demote sp+0x1570 to `uninitSlots sp 0x1570 16 32` for P3 zeroing
  apply bind_regs2; intro rbP2 hrbP2
  have hbupd_t1 :
      ptsTo (sp + 0x1570#64) .full (poly16ToBytes ((byteDecodeRaw 12 ek1).map (BitVec.ofNat 16 ·))) ⊢
      AtomSep.bupd (uninitSlots sp 0x1570 16 32) := by
    refine Entails.trans (ptsTo_uninit_of_full _ _) ?_
    rw [hlen_t1, show (512 : Nat) = 16 * 32 from rfl, ptsToUninit_eq_uninitSlots sp 0x1570 16 32 (by decide)]
    exact Entails.rfl
  refine AtomSep.Reaches.bupd_left (Q :=
    uninitSlots sp 0x1570 16 32 ∗
      (ctx ∗ regsOwn rbP2 ∗ StackBelow sp (cap - 6128) ∗
       calleeSaveFrame spCS rb0 ∗
       ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek0 ∗
       ptsTo (ekPtr + 0x180#64) dqEk ek1 ∗ ptsTo (ekPtr + 0x300#64) dqEk ek2 ∗
       ptsToUninit sp 0xc0 ∗ ptsTo (sp + 0xc0#64) .full (leBytes128 cst3b70Vec) ∗
       ptsTo (sp + 0xd0#64) .full es ∗
       ptsTo (sp + 0x8f0#64) .full (List.replicate 128 0#8) ∗
       ptsToUninit (sp + 0x970#64) 512 ∗ ptsToUninit (sp + 0xb70#64) 512 ∗
       ptsToUninit (sp + 0xd70#64) 512 ∗
       ptsTo (sp + 0xf70#64) .full (poly16ToBytes ((byteDecodeRaw 12 ek0).map (BitVec.ofNat 16 ·))) ∗
       ptsTo (sp + 0x1170#64) .full (poly16ToBytes ((byteDecodeRaw 12 ek1).map (BitVec.ofNat 16 ·))) ∗
       ptsToUninit (sp + 0x1370#64) 512 ∗ R)) ?_ ?_
  · refine Entails.trans ?_
      (Entails.trans (sepConj_mono_left _ hbupd_t1) (AtomSep.bupd_frame_r _ _))
    sep_cancel
  -- P3: +0x0614 .. +0x070c + bl memcpy
  refine with_subAtom hcode (subslice_p3 pl) (hstep := ?_)
  have hspP2 : rbP2.sp = sp := by subst hrbP2; rfl
  have hx19P2 : rbP2.x19 = sretPtr := by subst hrbP2; exact hx19_2a.trans (by subst hrb2z; exact hx19P1)
  have hx20P2 : rbP2.x20 = ekPtr + 0x180#64 := by subst hrbP2; exact hx20_2a.trans (by subst hrb2z; exact hx20P1)
  have hx21P2 : rbP2.x21 = sp + 0x1570#64 := by subst hrbP2; rfl
  have hx24P2 : rbP2.x24 = rb0.x24 ∧ rbP2.x25 = rb0.x25 ∧ rbP2.x26 = rb0.x26 ∧ rbP2.x27 = rb0.x27 := by
    subst hrbP2
    exact ⟨hx24_2a.1.trans (by subst hrb2z; exact hx24P1.1),
           hx24_2a.2.1.trans (by subst hrb2z; exact hx24P1.2.1),
           hx24_2a.2.2.1.trans (by subst hrb2z; exact hx24P1.2.2.1),
           hx24_2a.2.2.2.trans (by subst hrb2z; exact hx24P1.2.2.2)⟩
  have hspP2_al : rbP2.sp.toNat % 16 = 0 := by rw [hspP2]; exact hsp_al
  simp only [uninitSlots, Nat.reduceAdd, AtomSep.sepConj_emp]
  sym_encaps2_seg segP3 segP3_len segP3_norel segP3_al to 0x0094
  apply bind_regs2; intro rb3z hrb3z
  refine Reaches.mono_pre (P' :=
    zeroSlots16 sp 0x1570 32 ∗
      (CodeAtomLoaded segP3 (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x614#64)) ∗
       ctx ∗ regsOwn rb3z ∗ StackBelow sp (cap - 6128) ∗
       calleeSaveFrame spCS rb0 ∗
       ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek0 ∗
       ptsTo (ekPtr + 0x180#64) dqEk ek1 ∗
       ekSlots24 dqEk ek2 16 (ekPtr + 0x300#64) (24 * 0) ∗
       ptsToUninit sp 0xc0 ∗ ptsTo (sp + 0xc0#64) .full (leBytes128 cst3b70Vec) ∗
       ptsTo (sp + 0xd0#64) .full es ∗
       ptsTo (sp + 0x8f0#64) .full (List.replicate 128 0#8) ∗
       ptsToUninit (sp + 0x970#64) 512 ∗ ptsToUninit (sp + 0xb70#64) 512 ∗
       ptsToUninit (sp + 0xd70#64) 512 ∗
       ptsTo (sp + 0xf70#64) .full (poly16ToBytes ((byteDecodeRaw 12 ek0).map (BitVec.ofNat 16 ·))) ∗
       ptsTo (sp + 0x1170#64) .full (poly16ToBytes ((byteDecodeRaw 12 ek1).map (BitVec.ofNat 16 ·))) ∗
       ptsToUninit (sp + 0x1370#64) 512 ∗ R))
    (by
      rw [← ptsTo_eq_ekSlots24 dqEk ek2 (ekPtr + 0x300#64) hek2_len]
      simp only [zeroSlots16, Nat.reduceAdd, AtomSep.sepConj_emp]
      sep_frame) ?_
  refine AtomSep.Reaches.bupd_left
    (Entails.trans (sepConj_mono_left _ hz2_fold) (AtomSep.bupd_frame_r _ _)) ?_
  have hx9_3z : rb3z.x9 = ekPtr + 0x300#64 := by
    subst hrb3z; change rbP2.x20 + 0x180#64 = ekPtr + 0x300#64
    rw [hx20P2, BitVec.add_assoc]; rfl
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
    (step_p3_loop (dqEk := dqEk) (rb := rb3z) hek2_len 16 0 rfl (by decide)
      hx9_3z (by subst hrb3z; rfl) (by subst hrb3z; exact hx21P2)
      (by subst hrb3z; rfl) (by subst hrb3z; exact h3b70_rd)
      fun rb3a hsp3a _ hx19_3a _ hx24_3a _ => ?_)
  have hsp3a : rb3a.sp = sp := hsp3a.trans (by subst hrb3z; exact hspP2)
  have hsp3a_al : rb3a.sp.toNat % 16 = 0 := by rw [hsp3a]; exact hsp_al
  rw [eq_set_sp rb3a hsp3a]
  sym_encaps2_seg segP3 segP3_len segP3_norel segP3_al to 0x00f8
  rw [show (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x614#64)).atomAddr segP3.id + 0xf8#64 =
      pl.atomAddr encaps2Atom.id + 0x070c#64 by dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  have hp3_done :
      (ekSlots24 dqEk ek2 16 (ekPtr + 0x300#64) (24 * 0) ∗
       pairSlots32 16 ((sp + 0x1570#64) + BitVec.ofNat 64 (32 * 0)) (fun i => tHatPairFn ek2 (0 + i))) =
      (ptsTo (ekPtr + 0x300#64) dqEk ek2 ∗
       ptsTo (sp + 0x1570#64) .full (poly16ToBytes ((byteDecodeRaw 12 ek2).map (BitVec.ofNat 16 ·)))) := by
    simp only [Nat.mul_zero, Nat.zero_add, BitVec.add_zero]
    rw [← ptsTo_eq_ekSlots24 dqEk ek2 (ekPtr + 0x300#64) hek2_len,
        pairSlots32_tHat_eq_ptsTo (sp + 0x1570#64) ek2 hva_1570]
  sep_rw [hp3_done]
  refine with_codeAtom hcode (hk := ?_)
  have hmc2 := AbiCallOk.mono_ctx hmc_code
    (memcpy_uninit_sym_ok (onExit := onExit) .full
      (poly16ToBytes ((byteDecodeRaw 12 ek2).map (BitVec.ofNat 16 ·))) hsym_mc)
  have hlen_t2 : (poly16ToBytes ((byteDecodeRaw 12 ek2).map (BitVec.ofNat 16 ·))).length = 512 :=
    poly16ToBytes_length _
  have hva_1370 : (sp + 0x1370#64).toNat + 512 ≤ 2 ^ 64 := by rw [hsp_off 0x1370 (by decide)]; omega
  sym_call hmc2
  repeat refine Reaches.mono_pre drop_code ?_
  -- Now at +0x0710! Re-join `ek` and demote `sp+0xc0` + `sp+0x1570` back to `ptsToUninit`
  apply bind_regs2; intro rbP3 hrbP3
  have hbupd_p3_end :
      (ptsToUninit sp 0xc0 ∗ ptsTo (sp + 0xc0#64) .full (leBytes128 cst3b70Vec) ∗
       ptsTo (sp + 0x1570#64) .full (poly16ToBytes ((byteDecodeRaw 12 ek2).map (BitVec.ofNat 16 ·)))) ⊢
      AtomSep.bupd (ptsToUninit sp 0xd0 ∗ ptsToUninit (sp + 0x1570#64) 512) := by
    have hdem_c0 : (ptsToUninit sp 0xc0 ∗ ptsTo (sp + 0xc0#64) .full (leBytes128 cst3b70Vec)) ⊢
        AtomSep.bupd (ptsToUninit sp 0xd0) := by
      rw [hd0_split]
      refine Entails.trans (sepConj_mono_right _ (ptsTo_uninit_of_full _ _)) ?_
      rw [hlen_c0]; exact AtomSep.bupd_frame_l _ _
    have hdem_1570 : ptsTo (sp + 0x1570#64) .full
        (poly16ToBytes ((byteDecodeRaw 12 ek2).map (BitVec.ofNat 16 ·))) ⊢
        AtomSep.bupd (ptsToUninit (sp + 0x1570#64) 512) := by
      refine Entails.trans (ptsTo_uninit_of_full _ _) ?_; rw [hlen_t2]; exact Entails.rfl
    exact Entails.trans
      (Entails.of_eq (AtomSep.sepConj_assoc _ _ _).symm)
      (Entails.trans (sepConj_mono hdem_c0 hdem_1570) (AtomSep.bupd_sepConj _ _))
  refine AtomSep.Reaches.bupd_left (Q :=
    (ptsToUninit sp 0xd0 ∗ ptsToUninit (sp + 0x1570#64) 512) ∗
      (ctx ∗ regsOwn rbP3 ∗ StackBelow sp (cap - 6128) ∗
       calleeSaveFrame spCS rb0 ∗
       ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek ∗
       ptsTo (sp + 0xd0#64) .full es ∗
       ptsTo (sp + 0x8f0#64) .full (List.replicate 128 0#8) ∗
       ptsToUninit (sp + 0x970#64) 512 ∗ ptsToUninit (sp + 0xb70#64) 512 ∗
       ptsToUninit (sp + 0xd70#64) 512 ∗
       ptsTo (sp + 0xf70#64) .full (poly16ToBytes ((byteDecodeRaw 12 ek0).map (BitVec.ofNat 16 ·))) ∗
       ptsTo (sp + 0x1170#64) .full (poly16ToBytes ((byteDecodeRaw 12 ek1).map (BitVec.ofNat 16 ·))) ∗
       ptsTo (sp + 0x1370#64) .full (poly16ToBytes ((byteDecodeRaw 12 ek2).map (BitVec.ofNat 16 ·))) ∗ R)) ?_ ?_
  · rw [hek_split]
    refine Entails.trans ?_
      (Entails.trans (sepConj_mono_left _ hbupd_p3_end) (AtomSep.bupd_frame_r _ _))
    sep_cancel
  refine Reaches.mono_pre (by sep_cancel)
    (hcont rbP3 hsp_va hsp_al
      (by subst hrbP3; rfl)
      (by subst hrbP3; exact hx19_3a.trans (by subst hrb3z; exact hx19P2))
      (by subst hrbP3; rfl)
      (by subst hrbP3; rfl)
      (by subst hrbP3
          exact ⟨hx24_3a.1.trans (by subst hrb3z; exact hx24P2.1),
                 hx24_3a.2.1.trans (by subst hrb3z; exact hx24P2.2.1),
                 hx24_3a.2.2.1.trans (by subst hrb3z; exact hx24P2.2.2.1),
                 hx24_3a.2.2.2.trans (by subst hrb3z; exact hx24P2.2.2.2)⟩))

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Deser
