/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Layer0.EncapsStateToBytes -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.PolyNeon
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1CompressBase
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul

/-!
# `encapsulate1` Phase 5: `ct1` Compression, `EncapsState::to_bytes`, & Return Writeback (`Encaps1Compress`)

Part of the ML-KEM-768
`encapsulate1` proof (`+0x7744 .. +0x7b74` of `encapsulate1SerializedAtom`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Compress

open Arm64 (leBytes128 word32OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp MachineRegs Dfrac CalleeSavedPreserved AbiSpec
  Reaches regsOwn StackBelow ptsTo ptsToUninit CalleeSavedAt AbiCallOk)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded relocSiteAt
  step_atom_call26_frameX30)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom)
open CryptoGames.MLKEM (Poly16 Poly zeroPoly compressAndEncode)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Layer0.EncapsStateToBytes (
  encapsStateBytes encapsStateBytes_eq_append encapsStateBytes_length)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128 dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.Crypto.MlKem.PolyNeon (EncapsStateToBytesCtx
  encapsStateToBytesSpec encapsStateToBytesSpec_frameX30 encapsState_to_bytes_atom_ok
  encapsStateToBytesShortSpec encapsStateToBytesShortSpec_frameX30
  encapsState_to_bytes_short_atom_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (encapsulate1SerializedAtom
  encapsStateToBytesAtom Encaps1Placement Encaps1LoadedCtx ctx_ser ctx_toBytes
  polySlots128 poly16VecBytes uninitSlots16 ptsToUninit_eq_uninitSlots16 vecSlotsFrom
  polyBounded16_mono poly16VecBytes_eq_centered
  e2SpillSlots e2RevSlotsFrom e2RevBytesFrom e2RevSlotsFrom_eq_ptsTo)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom dup4x32)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1CompressBase (let_regs let_regs0
  bupd_slot rw_slot ser_word32_eq add_off_bv64 sp_off_bnd p5Pl p5Pl_atomAddr
  step_seg end_seg rw_pc step_ser_memcpy_uninit ser10PolyBytes ser10PolyBytes_length
  ser10PolyBytes_eq_compressAndEncode step_ser_7870
  uninitSizes ptsToUninit_at_eq_uninitSizes ptsToUninit_sp_eq_uninitSizes
  leBytes128_pair_eq_32 ptsTo_split32_128
  calleeSavedAt_five_eq merge_three_polys_rest merge_e2_eb0)

/-! ## 1. `EncapsState::to_bytes` Call Wrapper & Shared Phase-5 Preparation (`+0x7744 .. +0x7b28`) -/

local macro "bind_regs " x:ident : tactic =>
  `(tactic| ((first | apply let_regs0 | apply let_regs); intro $x:ident))

local macro "unpack_cs " rb:ident hcs:ident : tactic => do
  let rbT ← `(Lean.Parser.Tactic.elimTarget| $rb:ident)
  `(tactic| (
    have hsp_t := ($hcs).sp_eq; have hx19_t := ($hcs).x19_eq; have hx20_t := ($hcs).x20_eq
    have hx21_t := ($hcs).x21_eq; have hx22_t := ($hcs).x22_eq; have hx23_t := ($hcs).x23_eq
    have hx24_t := ($hcs).x24_eq; have hx25_t := ($hcs).x25_eq; have hx26_t := ($hcs).x26_eq
    cases $rbT
    dsimp only at hsp_t hx19_t hx20_t hx21_t hx22_t hx23_t hx24_t hx25_t hx26_t
    cases hsp_t.symm; cases hx19_t.symm; cases hx20_t.symm; cases hx21_t.symm
    cases hx22_t.symm; cases hx23_t.symm; cases hx24_t.symm; cases hx25_t.symm; cases hx26_t.symm))

set_option maxRecDepth 2048 in
private theorem step_ser_to_bytes_call {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Encaps1Placement pl) (rb : MachineRegs) {sp : BitVec 64} {cap : Nat}
    (spec : AbiSpec) (hframe : spec.FrameX30) (hneed : spec.stackNeed = 0)
    (hok_atom : AbiCallOk onExit (pl.atomAddr encapsStateToBytesAtom.id)
      (EncapsStateToBytesCtx pl) spec)
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_eq : rb.sp = sp) (hsp : sp.toNat % 16 = 0)
    (hpre : P ⊢ Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp cap ∗ spec.pre rb ∗ R)
    (hcont : ∀ rb' : MachineRegs, CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x7b2c#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow sp cap ∗ spec.post rb rb' ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x7b28#64) P post := by
  have hrel : relocSiteAt encapsulate1SerializedAtom.relocs 0x7b28 =
      some { offset := 0x7b28, kind := .call26,
             target := .atom encapsStateToBytesAtom.id 0, addend := 0 } := by decide
  have hw0 : word32OfBytesLE encapsulate1SerializedAtom.bytes 0x7b28 &&& 0xfc000000#32 =
      0x94000000#32 := by rw [ser_word32_eq (by decide) (by decide)]; decide
  have hok : AbiCallOk onExit
      (pl.callTarget encapsulate1SerializedAtom.id 0x7b28 (.atom encapsStateToBytesAtom.id 0))
      (Encaps1LoadedCtx pl) spec := by
    rw [AtomSep.ObjLink.LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hpl.ven_7b28,
      AtomSep.ObjLink.LinkPlacement.targetBase_atom_zero]
    exact AbiCallOk.mono_ctx (ctx_toBytes pl) hok_atom
  refine Reaches.mono_pre (by rw [← hsp_eq] at hpre; exact hpre) ?_
  refine step_atom_call26_frameX30 hframe (ctx_ser pl)
    hrel rfl rfl rfl hw0 (by decide) (by rw [hsp_eq]; exact hsp)
    (by rw [hneed]; exact Nat.zero_le _) hok ?_
  intro rb' hcs; rw [add_off_bv64 _ 0x7b28 4 0x7b2c rfl, hsp_eq]; exact hcont rb' hcs

private def seg7744 : CodeAtom := subAtom 501 (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x7744 0x1c)
private def seg7764 : CodeAtom := subAtom 502 (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x7764 0x54)
private def seg77b8 : CodeAtom := subAtom 503 (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x77b8 0x14)
private def seg77d0 : CodeAtom := subAtom 504 (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x77d0 0x10)
private def seg77e4 : CodeAtom := subAtom 505 (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x77e4 0x0c)
private def seg77f4 : CodeAtom := subAtom 507 (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x77f4 0x7c)
private def seg7970 : CodeAtom := subAtom 508 (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x7970 0x14)
private def seg7988 : CodeAtom := subAtom 509 (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x7988 0x10)
private def seg799c : CodeAtom := subAtom 510 (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x799c 0x08)
private def seg79a4 : CodeAtom := subAtom 511 (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x79a4 0x18)
private def seg79c0 : CodeAtom := subAtom 512 (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x79c0 0x24)
private def seg79e8 : CodeAtom := subAtom 513 (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x79e8 0x24)
private def seg7a10 : CodeAtom := subAtom 514 (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x7a10 0x0c)
private def seg7a20a : CodeAtom := subAtom 515 (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x7a20 0x88)
private def seg7a20b : CodeAtom := subAtom 520 (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x7aa8 0x80)
private def seg7b2c : CodeAtom := subAtom 516 (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x7b2c 0x0c)
private def seg7b38 : CodeAtom := subAtom 517 (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x7b38 0x14)
private def seg7b4c : CodeAtom := subAtom 518 (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x7b4c 0x20)
private def seg7b70 : CodeAtom := subAtom 519 (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x7b70 0x04)

private def compCstSlots (sp : BitVec 64) : SepProp :=
  ptsTo (sp + 0x870#64) .full (leBytes128 (dup4x32 10321340#32)) ∗
  ptsTo (sp + 0x880#64) .full (leBytes128 (dup4x32 1664#32)) ∗
  ptsTo (sp + 0x890#64) .full (leBytes128 (dup4x32 0x03fffc00#32)) ∗
  ptsTo (sp + 0x8a0#64) .full (leBytes128 (dup8x16 3329#16))

set_option maxHeartbeats 400000 in
set_option maxRecDepth 2048 in
private theorem step_outer_iter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Encaps1Placement pl) (i : Nat) (hi : i = 0 ∨ i = 1 ∨ i = 2)
    (u_i : Poly16) {hdr8 : List (BitVec 8)} (hhdr8 : hdr8.length = 8)
    (rb : MachineRegs) {sp : BitVec 64} {cap : Nat} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_align : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 16896 ≤ 2 ^ 64)
    (hrb_sp : rb.sp = sp) (hx19 : rb.x19 = sp + 0x8b0#64)
    (hx20 : rb.x20 = BitVec.ofNat 64 i) (hx21 : rb.x21 = sp + 0x3d60#64)
    (hx22 : rb.x22 = sp + 0x40b0#64) (hx23 : rb.x23 = sp + 0x10e0#64)
    (hx25 : rb.x25 = sp + 0x2cd0#64)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = sp → rb'.x19 = sp + 0x8b0#64 → rb'.x20 = BitVec.ofNat 64 (i + 1) →
      rb'.x21 = sp + 0x3d60#64 → rb'.x22 = sp + 0x40b0#64 →
      rb'.x23 = sp + 0x10e0#64 → rb'.x25 = sp + 0x2cd0#64 →
      Reaches onExit
        (pl.atomAddr encapsulate1SerializedAtom.id +
          BitVec.ofNat 64 (if i < 2 then 0x77b8 else 0x79a4))
        (Encaps1LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow sp cap ∗ compCstSlots sp ∗
          ptsTo (sp + 0x8b0#64) .full ((poly16VecBytes u_i).take 8) ∗
          ptsToUninit (sp + 0x8b8#64) 512 ∗
          ptsTo (sp + BitVec.ofNat 64 (0x10e0 + 512 * i)) .full (poly16VecBytes u_i) ∗
          ptsTo (sp + BitVec.ofNat 64 (0x2cd0 + 320 * i)) .full (ser10PolyBytes u_i) ∗
          ptsToUninit (sp + 0x3d60#64) 520 ∗ ptsToUninit (sp + 0x3f70#64) 320 ∗
          ptsToUninit (sp + 0x40b0#64) 320 ∗ R) post)
    (hpre : P ⊢ Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp cap ∗ compCstSlots sp ∗
      ptsTo (sp + 0x8b0#64) .full hdr8 ∗ ptsToUninit (sp + 0x8b8#64) 512 ∗
      ptsTo (sp + BitVec.ofNat 64 (0x10e0 + 512 * i)) .full (poly16VecBytes u_i) ∗
      ptsToUninit (sp + BitVec.ofNat 64 (0x2cd0 + 320 * i)) 320 ∗
      ptsToUninit (sp + 0x3d60#64) 520 ∗ ptsToUninit (sp + 0x3f70#64) 320 ∗
      ptsToUninit (sp + 0x40b0#64) 320 ∗ R := by
        dsimp only [Nat.reduceMul, Nat.reduceAdd]; sep_frame; exact .rfl) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x77b8#64) P post := by
  refine Reaches.mono_pre hpre ?_
  cases rb; dsimp only at hrb_sp hx19 hx20 hx21 hx22 hx23 hx25
  cases hrb_sp.symm; cases hx19.symm; cases hx20.symm; cases hx21.symm
  cases hx22.symm; cases hx23.symm; cases hx25.symm
  refine step_seg (idx := 503) (start := 0x77b8) (len := 0x14) (bs := seg77b8.bytes) ?_
  ntt768_chunk_steps; refine end_seg (endOff := 0x77cc) ?_; bind_regs rb1
  have hx1_1 : rb1.x1 = sp + BitVec.ofNat 64 (0x10e0 + 512 * i) := by
    change Add.add (sp + 0x10e0#64) (BitVec.ofNat 64 i <<< 9) = sp + BitVec.ofNat 64 (0x10e0 + 512 * i)
    rcases hi with rfl | rfl | rfl
    · exact BitVec.add_zero _
    · change (sp + 0x10e0#64) + 0x200#64 = sp + 0x12e0#64; rw [BitVec.add_assoc]; rfl
    · change (sp + 0x10e0#64) + 0x400#64 = sp + 0x14e0#64; rw [BitVec.add_assoc]; rfl
  refine step_ser_memcpy_uninit hpl rb1 (sp := sp) (dst := sp + 0x8b8#64)
    (src := sp + BitVec.ofNat 64 (0x10e0 + 512 * i)) (len := 512) (dq := .full)
    (srcBs := poly16VecBytes u_i) hpl.ven_77cc hsp_align (by simp)
    (sp_off_bnd hsp_bnd) (sp_off_bnd hsp_bnd (by omega)) (hx1 := hx1_1) (hcont := ?_)
  intro rb2 hcs2 _; unpack_cs rb2 hcs2
  refine rw_slot (A := ptsTo (sp + 0x8b0#64) .full hdr8 ∗ ptsTo (sp + 0x8b8#64) .full (poly16VecBytes u_i))
    (ptsTo (sp + 0x8b0#64) .full (hdr8 ++ poly16VecBytes u_i))
    (by rw [AtomSep.ptsTo_append (by rw [hhdr8]; simp), hhdr8, add_off_bv64 sp 0x8b0 8 0x8b8 rfl]
        exact .rfl) ?_
  refine step_seg (idx := 504) (start := 0x77d0) (len := 0x10) (bs := seg77d0.bytes) ?_
  ntt768_chunk_steps; refine end_seg (endOff := 0x77e0) ?_; bind_regs rb3
  refine step_ser_memcpy_uninit hpl rb3 (sp := sp) (dst := sp + 0x3d60#64) (src := sp + 0x8b0#64)
    (len := 520) (dq := .full) (srcBs := hdr8 ++ poly16VecBytes u_i) hpl.ven_77e0
    hsp_align (by simp [hhdr8]) (sp_off_bnd hsp_bnd) (sp_off_bnd hsp_bnd) (hcont := ?_)
  intro rb4 hcs4 _; unpack_cs rb4 hcs4
  refine bupd_slot (A := ptsTo (sp + 0x8b0#64) .full (hdr8 ++ poly16VecBytes u_i) ∗
      ptsTo (sp + 0x3d60#64) .full (hdr8 ++ poly16VecBytes u_i))
    (ptsToUninit (sp + 0x8b0#64) 512 ∗ ptsToUninit (sp + 0xab0#64) 8 ∗
      ptsTo (sp + 0x3d60#64) .full hdr8 ∗ ptsTo (sp + 0x3d68#64) .full (poly16VecBytes u_i)) ?_
    (hupd := by
      have hlen520 : (hdr8 ++ poly16VecBytes u_i).length = 520 := by simp [hhdr8]
      rw [AtomSep.ptsTo_append (addr := sp + 0x3d60#64) (by rw [hhdr8]; simp),
        hhdr8, add_off_bv64 sp 0x3d60 8 0x3d68 rfl]; sep_frame)
  refine step_seg (idx := 505) (start := 0x77e4) (len := 0x0c) (bs := seg77e4.bytes) ?_
  ntt768_chunk_steps; refine end_seg (endOff := 0x77f0) ?_; bind_regs rb5
  refine step_ser_memcpy_uninit hpl rb5 (sp := sp) (dst := sp + 0x8b0#64) (src := sp + 0x3d68#64)
    (len := 512) (dq := .full) (srcBs := poly16VecBytes u_i) hpl.ven_77f0
    hsp_align (by simp) (sp_off_bnd hsp_bnd) (sp_off_bnd hsp_bnd) (hcont := ?_)
  intro rb6 hcs6 _; unpack_cs rb6 hcs6
  refine bupd_slot (A := ptsTo (sp + 0x3d60#64) .full hdr8 ∗
      ptsTo (sp + 0x3d68#64) .full (poly16VecBytes u_i) ∗ ptsToUninit (sp + 0x40b0#64) 320)
    (ptsToUninit (sp + 0x3d60#64) 520 ∗ uninitSlots16 sp 0x40b0 20) ?_
    (hupd := by
      have hu_len := Encaps1Defs.poly16VecBytes_length u_i
      rw [← ptsToUninit_eq_uninitSlots16 sp 0x40b0 20 (by decide),
          ptsToUninit_at_eq_uninitSizes sp 0x3d60 520 [8, 512]]
      dsimp only [uninitSizes, Nat.reduceAdd]; sep_frame)
  dsimp only [compCstSlots, uninitSlots16, AtomSep.emp_sepConj, AtomSep.sepConj_emp]
  refine step_seg (idx := 507) (start := 0x77f4) (len := 0x7c) (bs := seg77f4.bytes) ?_
  ntt768_chunk_steps (latch := false) to 0x0c; sym_branch hbr
  · rcases hi with rfl | rfl | rfl <;> nomatch hbr
  · ntt768_chunk_steps (latch := false) to 0x7c
    refine end_seg (endOff := 0x7870) ?_; bind_regs rb7
    refine bupd_slot (A := ptsTo (sp + 0x40b0#64) .full (leBytes128 0#128) ∗
        ptsTo (sp + 0x40c0#64) .full (leBytes128 0#128) ∗ ptsTo (sp + 0x40d0#64) .full (leBytes128 0#128) ∗
        ptsTo (sp + 0x40e0#64) .full (leBytes128 0#128) ∗ ptsTo (sp + 0x40f0#64) .full (leBytes128 0#128) ∗
        ptsTo (sp + 0x4100#64) .full (leBytes128 0#128) ∗ ptsTo (sp + 0x4110#64) .full (leBytes128 0#128) ∗
        ptsTo (sp + 0x4120#64) .full (leBytes128 0#128) ∗ ptsTo (sp + 0x4130#64) .full (leBytes128 0#128) ∗
        ptsTo (sp + 0x4140#64) .full (leBytes128 0#128) ∗ ptsTo (sp + 0x4150#64) .full (leBytes128 0#128) ∗
        ptsTo (sp + 0x4160#64) .full (leBytes128 0#128) ∗ ptsTo (sp + 0x4170#64) .full (leBytes128 0#128) ∗
        ptsTo (sp + 0x4180#64) .full (leBytes128 0#128) ∗ ptsTo (sp + 0x4190#64) .full (leBytes128 0#128) ∗
        ptsTo (sp + 0x41a0#64) .full (leBytes128 0#128) ∗ ptsTo (sp + 0x41b0#64) .full (leBytes128 0#128) ∗
        ptsTo (sp + 0x41c0#64) .full (leBytes128 0#128) ∗ ptsTo (sp + 0x41d0#64) .full (leBytes128 0#128) ∗
        ptsTo (sp + 0x41e0#64) .full (leBytes128 0#128))
      (ptsToUninit (sp + 0x40b0#64) 320) ?_
      (hupd := by
        rw [ptsToUninit_eq_uninitSlots16 sp 0x40b0 20 (by decide)]
        dsimp only [uninitSlots16, Nat.reduceAdd, AtomSep.sepConj_emp]; sep_frame)
    refine step_ser_7870 (u := u_i) rb7 (inPtr := sp + 0x8b0#64) (outBase := sp + 0x40b0#64)
      (hx9 := rfl) ?_
    intro rb8 hsp8 ⟨hx19_8, hx20_8, hx21_8, hx22_8, hx23_8, hx24_8, hx25_8, _⟩
    cases rb8; dsimp only at hsp8 hx19_8 hx20_8 hx21_8 hx22_8 hx23_8 hx24_8 hx25_8
    cases hsp8.symm; cases hx19_8.symm; cases hx20_8.symm; cases hx21_8.symm
    cases hx22_8.symm; cases hx23_8.symm; cases hx24_8.symm; cases hx25_8.symm
    refine bupd_slot (A := ptsTo (sp + 0x8b0#64) .full (poly16VecBytes u_i) ∗
        ptsToUninit (sp + 0xab0#64) 8)
      (ptsTo (sp + 0x8b0#64) .full ((poly16VecBytes u_i).take 8) ∗ ptsToUninit (sp + 0x8b8#64) 512) ?_
      (hupd := by
        have hd : ((poly16VecBytes u_i).drop 8).length = 504 := by simp
        conv_lhs => rw [← List.take_append_drop 8 (poly16VecBytes u_i)]
        rw [AtomSep.ptsTo_append (by simp), show ((poly16VecBytes u_i).take 8).length = 8 by simp,
          add_off_bv64 sp 0x8b0 8 0x8b8 rfl,
          ptsToUninit_at_eq_uninitSizes sp 0x8b8 512 [504, 8]]
        dsimp only [uninitSizes, Nat.reduceAdd]; sep_frame)
    refine step_seg (idx := 508) (start := 0x7970) (len := 0x14) (bs := seg7970.bytes) ?_
    ntt768_chunk_steps; refine end_seg (endOff := 0x7984) ?_; bind_regs rb9
    refine step_ser_memcpy_uninit hpl rb9 (sp := sp) (dst := sp + 0x3f70#64) (src := sp + 0x40b0#64)
      (len := 320) (dq := .full) (srcBs := ser10PolyBytes u_i) hpl.ven_7984
      hsp_align (ser10PolyBytes_length u_i) (sp_off_bnd hsp_bnd) (sp_off_bnd hsp_bnd) (hcont := ?_)
    intro rb10 hcs10 _; unpack_cs rb10 hcs10
    refine step_seg (idx := 509) (start := 0x7988) (len := 0x10) (bs := seg7988.bytes) ?_
    ntt768_chunk_steps; refine end_seg (endOff := 0x7998) ?_; bind_regs rb11
    have hx0_11 : rb11.x0 = sp + BitVec.ofNat 64 (0x2cd0 + 320 * i) := by
      change Add.add (sp + 0x2cd0#64) ((BitVec.ofNat 64 i + (BitVec.ofNat 64 i <<< 2)) <<< 6) = _
      rcases hi with rfl | rfl | rfl
      · exact BitVec.add_zero _
      · change (sp + 0x2cd0#64) + 0x140#64 = sp + 0x2e10#64; rw [BitVec.add_assoc]; rfl
      · change (sp + 0x2cd0#64) + 0x280#64 = sp + 0x2f50#64; rw [BitVec.add_assoc]; rfl
    refine step_ser_memcpy_uninit hpl rb11 (sp := sp) (dst := sp + BitVec.ofNat 64 (0x2cd0 + 320 * i))
      (src := sp + 0x3f70#64) (len := 320) (dq := .full) (srcBs := ser10PolyBytes u_i) hpl.ven_7998
      hsp_align (ser10PolyBytes_length u_i) (sp_off_bnd hsp_bnd (by omega)) (sp_off_bnd hsp_bnd)
      (hx0 := hx0_11) (hcont := ?_)
    intro rb12 hcs12 _; unpack_cs rb12 hcs12
    refine bupd_slot (A := ptsTo (sp + 0x3f70#64) .full (ser10PolyBytes u_i) ∗
        ptsTo (sp + 0x40b0#64) .full (ser10PolyBytes u_i))
      (ptsToUninit (sp + 0x3f70#64) 320 ∗ ptsToUninit (sp + 0x40b0#64) 320) ?_
      (hupd := by have hl := ser10PolyBytes_length u_i; sep_frame)
    refine step_seg (idx := 510) (start := 0x799c) (len := 0x08) (bs := seg799c.bytes) ?_
    ntt768_chunk_steps (latch := false) to 0x04; sym_branch hbr
    · bind_regs rb13
      have hi2 : i < 2 := by
        rcases hi with rfl | rfl | rfl
        · decide
        · decide
        · nomatch hbr
      have hpc : ((p5Pl pl (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 0x799c)).atomAddr
          (subAtom 510 seg799c.bytes).id - 484#64) =
          pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 (if i < 2 then 0x77b8 else 0x79a4) := by
        simp only [p5Pl_atomAddr, hi2, ↓reduceIte]
        rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
      have hx20_eq : Add.add (BitVec.ofNat 64 i) 1#64 = BitVec.ofNat 64 (i + 1) := by
        rcases hi with rfl | rfl | rfl <;> rfl
      rw [hpc]; exact (hcont rb13 rfl rfl hx20_eq rfl rfl rfl rfl).mono_pre
        (by dsimp only [compCstSlots]; sep_frame)
    · bind_regs rb13
      have hi_eq : i = 2 := by
        rcases hi with rfl | rfl | rfl
        · nomatch hbr
        · nomatch hbr
        · rfl
      subst hi_eq; refine end_seg (endOff := 0x79a4) ?_
      exact (hcont rb13 rfl rfl rfl rfl rfl rfl rfl).mono_pre
        (by dsimp only [compCstSlots]; sep_frame)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 2048 in
private theorem step_ser_7a20 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp statePtr stateLen : BitVec 64} {cap : Nat} {e2 : Poly16}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (hrb_sp : rb.sp = sp) (hsp_align : sp.toNat % 16 = 0)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = sp → rb'.x0 = sp + 0x8b0#64 → rb'.x1 = statePtr → rb'.x2 = stateLen →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x7b28#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow sp cap ∗
          ptsToUninit (sp + 0x18#64) 16 ∗ ptsToUninit (sp + 0x500#64) 0x220 ∗
          ptsTo (sp + 0xeb0#64) .full (poly16VecBytes e2) ∗ R) post)
    (hpre : P ⊢ Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp cap ∗
      AtomSep.ptsToU64 (sp + 0x18#64) .full statePtr ∗
      AtomSep.ptsToU64 (sp + 0x20#64) .full stateLen ∗
      e2SpillSlots sp (PolyVec128 e2) ∗
      ptsToUninit (sp + 0xeb0#64) 512 ∗ R := by sep_frame; exact .rfl) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x7a20#64) P post := by
  refine Reaches.mono_pre hpre ?_
  cases rb; dsimp only at hrb_sp; cases hrb_sp.symm
  rw [ptsToUninit_eq_uninitSlots16 sp 0xeb0 32 (by decide)]
  dsimp only [AtomSep.ptsToU64]
  simp only [e2SpillSlots, e2RevSlotsFrom, uninitSlots16,
    AtomSep.sepConj_emp, Nat.reduceAdd, Nat.reduceMod]
  refine step_seg (idx := 515) (start := 0x7a20) (len := 0x88) (bs := seg7a20a.bytes) ?_
  ntt768_chunk_steps; refine end_seg (endOff := 0x7aa8) ?_
  refine step_seg (idx := 520) (start := 0x7aa8) (len := 0x80) (bs := seg7a20b.bytes) ?_
  ntt768_chunk_steps; refine end_seg (endOff := 0x7b28) ?_; bind_regs rb1
  refine bupd_slot (A := e2SpillSlots sp (PolyVec128 e2) ∗
      vecSlotsFrom sp .full (PolyVec128 e2) 0xeb0 0 32)
    (ptsToUninit (sp + 0x500#64) 0x220 ∗ ptsTo (sp + 0xeb0#64) .full (poly16VecBytes e2)) ?_
    (hpull := by
      simp only [e2SpillSlots, e2RevSlotsFrom, vecSlotsFrom,
        AtomSep.sepConj_emp, Nat.reduceAdd, Nat.reduceMod]
      sep_frame; exact .rfl)
    (hupd := by
      dsimp only [e2SpillSlots]
      rw [e2RevSlotsFrom_eq_ptsTo sp (PolyVec128 e2) 0x500 29 (by decide), merge_e2_eb0,
          ptsToUninit_at_eq_uninitSizes sp 0x500 0x220 [464, 16, 16, 16, 16, 16]]
      have he2_29_len : (e2RevBytesFrom (PolyVec128 e2) 29).length = 464 := by simp
      dsimp only [uninitSizes, Nat.reduceAdd]; sep_frame)
  refine Reaches.bupd_left ?_ (hcont rb1 rfl rfl rfl rfl)
  rw [ptsToUninit_at_eq_uninitSizes sp 0x18 16 [8, 8]]
  dsimp only [uninitSizes, Nat.reduceAdd]; sep_frame

set_option maxHeartbeats 400000 in
set_option maxRecDepth 2048 in
private theorem step_ser_phase5_prep {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Encaps1Placement pl) (rb : MachineRegs)
    {sp ssPtr sretPtr randPtr statePtr stateLen : BitVec 64} {cap : Nat} {dqRand : Dfrac}
    {u0 u1 u2 r0 r1 r2 e2 : Poly16} {ssBytes randBytes : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hrb_sp : rb.sp = sp) (hsp_align : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 16896 ≤ 2 ^ 64)
    (hss_len : ssBytes.length = 32) (hrand_len : randBytes.length = 32)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = sp → rb'.x0 = sp + 0x8b0#64 → rb'.x1 = statePtr → rb'.x2 = stateLen →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x7b28#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow sp cap ∗
          CalleeSavedAt sp [ssPtr, sretPtr] ∗ ptsToUninit (sp + 0x10#64) 0x8a0 ∗
          ptsTo (sp + 0x8b0#64) .full
            (poly16VecBytes r0 ++ poly16VecBytes r1 ++ poly16VecBytes r2 ++
              poly16VecBytes e2 ++ randBytes) ∗
          ptsToUninit (sp + 0x10d0#64) 0xa00 ∗
          ptsTo (sp + 0x1ad0#64) .full
            (ser10PolyBytes u0 ++ ser10PolyBytes u1 ++ ser10PolyBytes u2) ∗
          ptsToUninit (sp + 0x1e90#64) 0x1830 ∗
          ptsTo (sp + 0x36c0#64) .full ssBytes ∗ ptsToUninit (sp + 0x36e0#64) 0xb20 ∗
          ptsTo randPtr dqRand randBytes ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x7744#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp cap ∗
        CalleeSavedAt sp [ssPtr, sretPtr, randPtr, statePtr, stateLen] ∗
        ptsToUninit (sp + 0x28#64) 0x4d8 ∗ e2SpillSlots sp (PolyVec128 e2) ∗
        ptsToUninit (sp + 0x720#64) 0x190 ∗
        polySlots128 (sp + 0x8b0#64) .full (PolyVec128 u0) ∗
        polySlots128 (sp + 0xab0#64) .full (PolyVec128 u1) ∗
        polySlots128 (sp + 0xcb0#64) .full (PolyVec128 u2) ∗
        ptsToUninit (sp + 0xeb0#64) 0xbe0 ∗ ptsTo (sp + 0x1a90#64) .full ssBytes ∗
        ptsToUninit (sp + 0x1ab0#64) 0x1610 ∗
        polySlots128 (sp + 0x30c0#64) .full (PolyVec128 r0) ∗
        polySlots128 (sp + 0x32c0#64) .full (PolyVec128 r1) ∗
        polySlots128 (sp + 0x34c0#64) .full (PolyVec128 r2) ∗
        ptsToUninit (sp + 0x36c0#64) 0xb40 ∗ ptsTo randPtr dqRand randBytes ∗ R) post := by
  let u012 := poly16VecBytes u0 ++ poly16VecBytes u1 ++ poly16VecBytes u2
  let r012 := poly16VecBytes r0 ++ poly16VecBytes r1 ++ poly16VecBytes r2
  have hu_m := merge_three_polys_rest sp 0x8b0 u0 u1 u2
  have hr_m := merge_three_polys_rest sp 0x30c0 r0 r1 r2
  dsimp only [Nat.reduceAdd] at hu_m hr_m
  rw [hu_m, hr_m,
      ptsToUninit_at_eq_uninitSizes sp 0x720 0x190 [0x150, 16, 16, 16, 16],
      ptsToUninit_at_eq_uninitSizes sp 0xeb0 0xbe0 [0x230, 1536, 8, 0x3a8],
      ptsToUninit_at_eq_uninitSizes sp 0x1ab0 0x1610 [0x1220, 320, 320, 320, 0x30],
      ptsToUninit_at_eq_uninitSizes sp 0x36c0 0xb40 [0x6a0, 520, 8, 320, 320, 16]]
  dsimp only [uninitSizes, Nat.reduceAdd]
  generalize he2_eq : e2SpillSlots sp (PolyVec128 e2) = e2Spill
  cases rb; dsimp only at hrb_sp; cases hrb_sp.symm
  refine step_seg (idx := 501) (start := 0x7744) (len := 0x1c) (bs := seg7744.bytes) ?_
  ntt768_chunk_steps; refine end_seg (endOff := 0x7760) ?_; bind_regs rb1
  refine step_ser_memcpy_uninit hpl rb1 (sp := sp) (dst := sp + 0x10e0#64) (src := sp + 0x8b0#64)
    (len := 1536) (dq := .full) (srcBs := u012) hpl.ven_7760
    hsp_align (by simp [u012]) (sp_off_bnd hsp_bnd) (sp_off_bnd hsp_bnd) (hcont := ?_)
  intro rb2 hcs2 _; unpack_cs rb2 hcs2
  refine step_seg (idx := 502) (start := 0x7764) (len := 0x54) (bs := seg7764.bytes) ?_
  ntt768_chunk_steps; refine end_seg (endOff := 0x77b8) ?_; bind_regs rb3
  refine bupd_slot (A := ptsTo (sp + 0x870#64) .full (leBytes128 (dup4x32 10321340#32)) ∗
      ptsTo (sp + 0x880#64) .full (leBytes128 (dup4x32 1664#32)) ∗
      ptsTo (sp + 0x890#64) .full (leBytes128 (dup4x32 0x03fffc00#32)) ∗
      ptsTo (sp + 0x8a0#64) .full (leBytes128 (dup8x16 3329#16)) ∗
      ptsTo (sp + 0x8b0#64) .full u012 ∗ ptsTo (sp + 0x10e0#64) .full u012 ∗
      AtomSep.ptsToU64 (sp + 0x16e0#64) .full 0#64 ∗ ptsToUninit (sp + 0x16e8#64) 0x3a8)
    (compCstSlots sp ∗ ptsTo (sp + 0x8b0#64) .full (u012.take 8) ∗
     ptsToUninit (sp + 0x8b8#64) 1528 ∗
     ptsTo (sp + 0x10e0#64) .full (poly16VecBytes u0) ∗
     ptsTo (sp + 0x12e0#64) .full (poly16VecBytes u1) ∗
     ptsTo (sp + 0x14e0#64) .full (poly16VecBytes u2) ∗ ptsToUninit (sp + 0x16e0#64) 0x3b0) ?_
    (hupd := by
      have hd : (u012.drop 8).length = 1528 := by simp [u012]
      have h0_len : (Arm64.leBytes64 0#64).length = 8 := by decide
      have hsrc : ptsTo (sp + 0x10e0#64) .full u012 =
          (ptsTo (sp + 0x10e0#64) .full (poly16VecBytes u0) ∗
           ptsTo (sp + 0x12e0#64) .full (poly16VecBytes u1) ∗
           ptsTo (sp + 0x14e0#64) .full (poly16VecBytes u2)) := by
        dsimp only [u012]; rw [List.append_assoc, AtomSep.ptsTo_append (by simp),
          Encaps1Defs.poly16VecBytes_length, add_off_bv64 sp 0x10e0 512 0x12e0 rfl,
          AtomSep.ptsTo_append (by simp), Encaps1Defs.poly16VecBytes_length,
          add_off_bv64 sp 0x12e0 512 0x14e0 rfl]
      have h8b0 : ptsTo (sp + 0x8b0#64) .full u012 =
          (ptsTo (sp + 0x8b0#64) .full (u012.take 8) ∗ ptsTo (sp + 0x8b8#64) .full (u012.drop 8)) := by
        conv_lhs => rw [← List.take_append_drop 8 u012]
        rw [AtomSep.ptsTo_append (by simp [u012]), show (u012.take 8).length = 8 by simp [u012],
          add_off_bv64 sp 0x8b0 8 0x8b8 rfl]
      dsimp only [compCstSlots, AtomSep.ptsToU64]
      rw [hsrc, h8b0, ptsToUninit_at_eq_uninitSizes sp 0x16e0 0x3b0 [8, 0x3a8]]
      dsimp only [uninitSizes, Nat.reduceAdd]; sep_frame)
  rw [ptsToUninit_at_eq_uninitSizes sp 0x8b8 1528 [512, 0x3f8]]
  dsimp only [uninitSizes, Nat.reduceAdd]
  have hx23_3 : rb3.x23 = sp + 0x10e0#64 := by
    change Add.add (Add.add (sp + 0x1000#64) 0xd0#64) 0x10#64 = sp + 0x10e0#64
    change ((sp + 0x1000#64) + 0xd0#64) + 0x10#64 = sp + 0x10e0#64
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have hx21_3 : rb3.x21 = sp + 0x3d60#64 := by
    change (sp + 0x3000#64) + 0xd60#64 = sp + 0x3d60#64; rw [BitVec.add_assoc]; rfl
  have hx22_3 : rb3.x22 = sp + 0x40b0#64 := by
    change (sp + 0x4000#64) + 0xb0#64 = sp + 0x40b0#64; rw [BitVec.add_assoc]; rfl
  have hx25_3 : rb3.x25 = sp + 0x2cd0#64 := by
    change (sp + 0x2000#64) + 0xcd0#64 = sp + 0x2cd0#64; rw [BitVec.add_assoc]; rfl
  refine step_outer_iter hpl 0 (Or.inl rfl) u0 (hdr8 := u012.take 8) (by simp [u012]) rb3
    (sp := sp) (cap := cap) hsp_align hsp_bnd rfl rfl rfl hx21_3 hx22_3 hx23_3 hx25_3 ?_
  intro rb4 hsp4 hx19_4 hx20_4 hx21_4 hx22_4 hx23_4 hx25_4
  refine step_outer_iter hpl 1 (Or.inr (Or.inl rfl)) u1 (hdr8 := (poly16VecBytes u0).take 8) (by simp) rb4
    (sp := sp) (cap := cap) hsp_align hsp_bnd hsp4 hx19_4 hx20_4 hx21_4 hx22_4 hx23_4 hx25_4 ?_
  intro rb5 hsp5 hx19_5 hx20_5 hx21_5 hx22_5 hx23_5 hx25_5
  refine step_outer_iter hpl 2 (Or.inr (Or.inr rfl)) u2 (hdr8 := (poly16VecBytes u1).take 8) (by simp) rb5
    (sp := sp) (cap := cap) hsp_align hsp_bnd hsp5 hx19_5 hx20_5 hx21_5 hx22_5 hx23_5 hx25_5 ?_
  intro rb6 hsp6 _ _ _ _ _ _
  dsimp only [show ¬(2 < 2) by decide, ↓reduceIte, Nat.reduceMul, Nat.reduceAdd]
  let ct1Raw := ser10PolyBytes u0 ++ ser10PolyBytes u1 ++ ser10PolyBytes u2
  have hct1_len : ct1Raw.length = 960 := by simp [ct1Raw, ser10PolyBytes_length]
  refine bupd_slot
    (A := CalleeSavedAt sp [ssPtr, sretPtr, randPtr, statePtr, stateLen] ∗
      ptsToUninit (sp + 0x720#64) 0x150 ∗ compCstSlots sp ∗
      ptsTo (sp + 0x8b0#64) .full ((poly16VecBytes u2).take 8) ∗
      ptsToUninit (sp + 0x8b8#64) 512 ∗ ptsToUninit (sp + 0xab8#64) 0x3f8 ∗
      ptsToUninit (sp + 0xeb0#64) 0x230 ∗
      ptsTo (sp + 0x10e0#64) .full (poly16VecBytes u0) ∗
      ptsTo (sp + 0x12e0#64) .full (poly16VecBytes u1) ∗
      ptsTo (sp + 0x14e0#64) .full (poly16VecBytes u2) ∗
      ptsToUninit (sp + 0x16e0#64) 0x3b0 ∗
      (ptsTo (sp + 0x2cd0#64) .full (ser10PolyBytes u0) ∗
       ptsTo (sp + 0x2e10#64) .full (ser10PolyBytes u1) ∗
       ptsTo (sp + 0x2f50#64) .full (ser10PolyBytes u2)) ∗
      ptsToUninit (sp + 0x36c0#64) 0x6a0 ∗ ptsToUninit (sp + 0x3d60#64) 520 ∗
      ptsToUninit (sp + 0x3f68#64) 8 ∗ ptsToUninit (sp + 0x3f70#64) 320 ∗
      ptsToUninit (sp + 0x40b0#64) 320 ∗ ptsToUninit (sp + 0x41f0#64) 16)
    (AtomSep.ptsToU64 sp .full ssPtr ∗ AtomSep.ptsToU64 (sp + 0x08#64) .full sretPtr ∗
     AtomSep.ptsToU64 (sp + 0x10#64) .full randPtr ∗ AtomSep.ptsToU64 (sp + 0x18#64) .full statePtr ∗
     AtomSep.ptsToU64 (sp + 0x20#64) .full stateLen ∗ ptsToUninit (sp + 0x720#64) 0x190 ∗
     ptsToUninit (sp + 0x8b0#64) 1536 ∗ ptsToUninit (sp + 0xeb0#64) 0xbe0 ∗
     ptsTo (sp + 0x2cd0#64) .full ct1Raw ∗ ptsToUninit (sp + 0x36c0#64) 0xb40) ?_
    (hupd := by
      have ht8 : ((poly16VecBytes u2).take 8).length = 8 := by simp
      have hct1_m : (ptsTo (sp + 0x2cd0#64) .full (ser10PolyBytes u0) ∗
          ptsTo (sp + 0x2e10#64) .full (ser10PolyBytes u1) ∗
          ptsTo (sp + 0x2f50#64) .full (ser10PolyBytes u2)) =
          ptsTo (sp + 0x2cd0#64) .full ct1Raw := by
        dsimp only [ct1Raw]; rw [List.append_assoc,
          AtomSep.ptsTo_append (by simp [ser10PolyBytes_length]), ser10PolyBytes_length,
          add_off_bv64 sp 0x2cd0 320 0x2e10 rfl,
          AtomSep.ptsTo_append (by simp [ser10PolyBytes_length]), ser10PolyBytes_length,
          add_off_bv64 sp 0x2e10 320 0x2f50 rfl]
      have hu0_l := Encaps1Defs.poly16VecBytes_length u0
      have hu1_l := Encaps1Defs.poly16VecBytes_length u1
      have hu2_l := Encaps1Defs.poly16VecBytes_length u2
      dsimp only [compCstSlots]
      rw [calleeSavedAt_five_eq, hct1_m,
          ptsToUninit_at_eq_uninitSizes sp 0x720 0x190 [0x150, 16, 16, 16, 16],
          ptsToUninit_at_eq_uninitSizes sp 0x8b0 1536 [8, 512, 0x3f8],
          ptsToUninit_at_eq_uninitSizes sp 0xeb0 0xbe0 [0x230, 512, 512, 512, 0x3b0],
          ptsToUninit_at_eq_uninitSizes sp 0x36c0 0xb40 [0x6a0, 520, 8, 320, 320, 16]]
      dsimp only [uninitSizes, Nat.reduceAdd]; sep_frame)
  rw [ptsToUninit_at_eq_uninitSizes sp 0xeb0 0xbe0 [512, 16, 16, 960, 1536],
      ptsToUninit_at_eq_uninitSizes sp 0x1ab0 0x1220 [0x20, 960, 0xe40],
      ptsToUninit_at_eq_uninitSizes sp 0x36c0 0xb40 [16, 16, 0xb20]]
  dsimp only [uninitSizes, Nat.reduceAdd]
  cases rb6; dsimp only at hsp6; cases hsp6.symm
  refine step_seg (idx := 511) (start := 0x79a4) (len := 0x18) (bs := seg79a4.bytes) ?_
  ntt768_chunk_steps; refine end_seg (endOff := 0x79bc) ?_; bind_regs rb7
  refine step_ser_memcpy_uninit hpl rb7 (sp := sp) (dst := sp + 0x1490#64) (src := sp + 0x30c0#64)
    (len := 1536) (dq := .full) (srcBs := r012) hpl.ven_79bc
    hsp_align (by simp [r012]) (sp_off_bnd hsp_bnd) (sp_off_bnd hsp_bnd) (hcont := ?_)
  intro rb8 hcs8 _; unpack_cs rb8 hcs8
  rw [ptsTo_split32_128 randPtr dqRand hrand_len]
  refine step_seg (idx := 512) (start := 0x79c0) (len := 0x24) (bs := seg79c0.bytes) ?_
  ntt768_chunk_steps; refine end_seg (endOff := 0x79e4) ?_; bind_regs rb9
  refine step_ser_memcpy_uninit hpl rb9 (sp := sp) (dst := sp + 0x10d0#64) (src := sp + 0x2cd0#64)
    (len := 960) (dq := .full) (srcBs := ct1Raw) hpl.ven_79e4
    hsp_align hct1_len (sp_off_bnd hsp_bnd) (sp_off_bnd hsp_bnd) (hcont := ?_)
  intro rb10 hcs10 _; unpack_cs rb10 hcs10
  rw [ptsTo_split32_128 (sp + 0x1a90#64) .full hss_len, add_off_bv64 sp 0x1a90 16 0x1aa0 rfl]
  refine step_seg (idx := 513) (start := 0x79e8) (len := 0x24) (bs := seg79e8.bytes) ?_
  ntt768_chunk_steps; refine end_seg (endOff := 0x7a0c) ?_; bind_regs rb11
  refine step_ser_memcpy_uninit hpl rb11 (sp := sp) (dst := sp + 0x1ad0#64) (src := sp + 0x10d0#64)
    (len := 960) (dq := .full) (srcBs := ct1Raw) hpl.ven_7a0c
    hsp_align hct1_len (sp_off_bnd hsp_bnd) (sp_off_bnd hsp_bnd) (hcont := ?_)
  intro rb12 hcs12 _; unpack_cs rb12 hcs12
  refine step_seg (idx := 514) (start := 0x7a10) (len := 0x0c) (bs := seg7a10.bytes) ?_
  ntt768_chunk_steps; refine end_seg (endOff := 0x7a1c) ?_; bind_regs rb13
  refine step_ser_memcpy_uninit hpl rb13 (sp := sp) (dst := sp + 0x8b0#64) (src := sp + 0x1490#64)
    (len := 1536) (dq := .full) (srcBs := r012) hpl.ven_7a1c
    hsp_align (by simp [r012]) (sp_off_bnd hsp_bnd) (sp_off_bnd hsp_bnd) (hcont := ?_)
  intro rb14 hcs14 _
  subst he2_eq
  refine step_ser_7a20 rb14 (sp := sp) (statePtr := statePtr) (stateLen := stateLen)
    (cap := cap) (e2 := e2) hcs14.sp_eq hsp_align ?_
  intro rb15 hsp15 hx0_15 hx1_15 hx2_15
  let esRaw := r012 ++ poly16VecBytes e2 ++ randBytes
  have hm_es : (ptsTo (sp + 0x8b0#64) .full r012 ∗
      ptsTo (sp + 0xeb0#64) .full (poly16VecBytes e2) ∗
      ptsTo (sp + 0x10b0#64) .full randBytes) = ptsTo (sp + 0x8b0#64) .full esRaw := by
    dsimp only [esRaw]; rw [List.append_assoc r012,
      AtomSep.ptsTo_append (bs1 := r012) (by simp [r012, hrand_len]),
      show r012.length = 1536 by simp [r012], add_off_bv64 sp 0x8b0 1536 0xeb0 rfl,
      AtomSep.ptsTo_append (bs1 := poly16VecBytes e2) (by simp [hrand_len]),
      Encaps1Defs.poly16VecBytes_length, add_off_bv64 sp 0xeb0 512 0x10b0 rfl]
  refine rw_slot
    (A := (ptsTo (sp + 0x8b0#64) .full r012 ∗ ptsTo (sp + 0xeb0#64) .full (poly16VecBytes e2) ∗
       (ptsTo (sp + 0x10b0#64) .full (leBytes128 (word128OfBytesLE randBytes 0)) ∗
        ptsTo (sp + 0x10c0#64) .full (leBytes128 (word128OfBytesLE randBytes 16)))) ∗
      (ptsTo randPtr dqRand (leBytes128 (word128OfBytesLE randBytes 0)) ∗
       ptsTo (randPtr + 16#64) dqRand (leBytes128 (word128OfBytesLE randBytes 16))) ∗
      (ptsTo (sp + 0x36c0#64) .full (leBytes128 (word128OfBytesLE ssBytes 0)) ∗
       ptsTo (sp + 0x36d0#64) .full (leBytes128 (word128OfBytesLE ssBytes 16))) ∗
      (AtomSep.ptsToU64 sp .full ssPtr ∗ AtomSep.ptsToU64 (sp + 0x08#64) .full sretPtr))
    (ptsTo (sp + 0x8b0#64) .full esRaw ∗ ptsTo randPtr dqRand randBytes ∗
      ptsTo (sp + 0x36c0#64) .full ssBytes ∗ CalleeSavedAt sp [ssPtr, sretPtr])
    (by rw [show (ptsTo (sp + 0x10b0#64) .full (leBytes128 (word128OfBytesLE randBytes 0)) ∗
              ptsTo (sp + 0x10c0#64) .full (leBytes128 (word128OfBytesLE randBytes 16))) =
              ptsTo (sp + 0x10b0#64) .full randBytes by
              rw [ptsTo_split32_128 (sp + 0x10b0#64) .full hrand_len, add_off_bv64 sp 0x10b0 16 0x10c0 rfl],
            ← ptsTo_split32_128 randPtr dqRand hrand_len,
            show (ptsTo (sp + 0x36c0#64) .full (leBytes128 (word128OfBytesLE ssBytes 0)) ∗
              ptsTo (sp + 0x36d0#64) .full (leBytes128 (word128OfBytesLE ssBytes 16))) =
              ptsTo (sp + 0x36c0#64) .full ssBytes by
              rw [ptsTo_split32_128 (sp + 0x36c0#64) .full hss_len, add_off_bv64 sp 0x36c0 16 0x36d0 rfl],
            ← AtomSep.CalleeSavedAt_pair, hm_es]; exact .rfl) ?_
  refine Reaches.bupd_left ?_ (hcont rb15 hsp15 hx0_15 hx1_15 hx2_15)
  have hr012_len : r012.length = 1536 := by simp [r012]
  rw [ptsToUninit_at_eq_uninitSizes sp 0x10 0x8a0 [8, 16, 0x4d8, 0x220, 0x190],
      ptsToUninit_at_eq_uninitSizes sp 0x10d0 0xa00 [960, 1536, 16, 16, 0x20],
      ptsToUninit_at_eq_uninitSizes sp 0x1e90 0x1830 [0xe40, 960, 0x30, 1536]]
  dsimp only [uninitSizes, Nat.reduceAdd, AtomSep.ptsToU64]; sep_frame

/-! ## 2. Exported Phase-5 Theorems (`+0x7744 .. +0x7b74`) -/

set_option maxHeartbeats 400000 in
set_option maxRecDepth 2048 in
private theorem step_ser_7b4c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Encaps1Placement pl) (rb : MachineRegs)
    {sp ssPtr sretPtr : BitVec 64} {cap : Nat}
    {ssBytes ct1 : List (BitVec 8)} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hrb_sp : rb.sp = sp) (hsp_align : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 16896 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 961 ≤ 2 ^ 64)
    (hss_len : ssBytes.length = 32) (hct1_len : ct1.length = 960)
    (hcont : ∀ rb' : MachineRegs, rb'.sp = sp →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x7b74#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow sp cap ∗
          ptsToUninit sp 16 ∗ ptsTo (sp + 0x1ad0#64) .full ct1 ∗
          ptsToUninit (sp + 0x36c0#64) 32 ∗
          ptsTo ssPtr .full ssBytes ∗ ptsTo sretPtr .full ([0#8] ++ ct1) ∗ R) post)
    (hpre : P ⊢ Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp cap ∗
      CalleeSavedAt sp [ssPtr, sretPtr] ∗ ptsTo (sp + 0x1ad0#64) .full ct1 ∗
      ptsTo (sp + 0x36c0#64) .full ssBytes ∗
      ptsToUninit ssPtr 32 ∗ ptsToUninit sretPtr 961 ∗ R := by sep_frame; exact .rfl) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x7b4c#64) P post := by
  refine Reaches.mono_pre hpre ?_
  cases rb; dsimp only at hrb_sp; cases hrb_sp.symm
  rw [AtomSep.CalleeSavedAt_pair, ptsTo_split32_128 (sp + 0x36c0#64) .full hss_len,
      add_off_bv64 sp 0x36c0 16 0x36d0 rfl,
      AtomSep.ptsToUninit_add (addr := sretPtr) (m := 1) (n := 960) (by decide)]
  dsimp only [AtomSep.ptsToU64]
  refine step_seg (idx := 518) (start := 0x7b4c) (len := 0x20) (bs := seg7b4c.bytes) ?_
  ntt768_chunk_steps; refine end_seg (endOff := 0x7b6c) ?_; bind_regs rb4
  have hsret1_bnd : (sretPtr + 1#64).toNat + 960 ≤ 2 ^ 64 := by
    have h1 : (1#64).toNat = 1 := rfl
    rw [BitVec.toNat_add_of_lt (by omega)]; omega
  refine step_ser_memcpy_uninit hpl rb4 (sp := sp) (dst := sretPtr + 1#64) (src := sp + 0x1ad0#64)
    (len := 960) (dq := .full) (srcBs := ct1) hpl.ven_7b6c
    hsp_align hct1_len hsret1_bnd (sp_off_bnd hsp_bnd) (hcont := ?_)
  intro rb5 hcs5 _; unpack_cs rb5 hcs5
  refine step_seg (idx := 519) (start := 0x7b70) (len := 0x04) (bs := seg7b70.bytes) ?_
  ntt768_chunk_steps; refine end_seg (endOff := 0x7b74) ?_; bind_regs rb6
  rw [leBytes128_pair_eq_32 hss_len]
  refine rw_slot (A := ptsTo sretPtr .full [0#8] ∗ ptsTo (sretPtr + 1#64) .full ct1)
    (ptsTo sretPtr .full ([0#8] ++ ct1))
    (by rw [AtomSep.ptsTo_append (by rw [hct1_len]; decide)]; exact .rfl) ?_
  refine Reaches.bupd_left ?_ (hcont rb6 rfl)
  rw [AtomSep.ptsToUninit_add (addr := sp) (m := 8) (n := 8) (by omega),
      ptsToUninit_at_eq_uninitSizes sp 0x36c0 32 [16, 16]]
  dsimp only [uninitSizes, Nat.reduceAdd]; sep_frame

set_option maxHeartbeats 400000 in
set_option maxRecDepth 2048 in
/-- Phase 5 valid-state outcome (`2080 ≤ stateLen.toNat`, `+0x7744 .. +0x7b74`):
compresses and serializes `ct1`, serializes `EncapsState` (`2,080` B) to `statePtr`, writes
`ssBytes` (`32` B) to `ssPtr` and `[0#8] ++ ct1` (`961` B) to `sretPtr`, and collapses the
`16,896`-byte local stack frame back into `ptsToUninit sp 16896`. -/
theorem step_ser_phase5_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Encaps1Placement pl) (rb : MachineRegs)
    {sp ssPtr sretPtr randPtr statePtr stateLen : BitVec 64} {cap : Nat} {dqRand : Dfrac}
    {Bu Br Be2 : Int} {u0 u1 u2 r0 r1 r2 e2 : Poly16}
    {uVec rHat : Array Poly} {e2Spec : Poly} {ssBytes randBytes : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hrb_sp : rb.sp = sp) (hsp_align : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 16896 ≤ 2 ^ 64)
    (hstate_len : 2080 ≤ stateLen.toNat) (hsret_bnd : sretPtr.toNat + 961 ≤ 2 ^ 64)
    (hss_len : ssBytes.length = 32) (hrand_len : randBytes.length = 32)
    (hbnd_u0 : PolyBounded16 Bu u0) (hbnd_u1 : PolyBounded16 Bu u1) (hbnd_u2 : PolyBounded16 Bu u2)
    (hrep_u0 : PolyRepresents u0 (uVec.getD 0 zeroPoly))
    (hrep_u1 : PolyRepresents u1 (uVec.getD 1 zeroPoly))
    (hrep_u2 : PolyRepresents u2 (uVec.getD 2 zeroPoly))
    (hbnd_r0 : PolyBounded16 Br r0) (hbnd_r1 : PolyBounded16 Br r1) (hbnd_r2 : PolyBounded16 Br r2)
    (hrep_r0 : PolyRepresents r0 (rHat.getD 0 zeroPoly))
    (hrep_r1 : PolyRepresents r1 (rHat.getD 1 zeroPoly))
    (hrep_r2 : PolyRepresents r2 (rHat.getD 2 zeroPoly))
    (hbnd_e2 : PolyBounded16 Be2 e2) (hrep_e2 : PolyRepresents e2 e2Spec)
    (hBu : Bu < 3329 := by decide) (hBr : Br ≤ 1664 := by decide) (hBe2 : Be2 ≤ 1664 := by decide)
    (hcont : ∀ rb' : MachineRegs, rb'.sp = sp →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x7b74#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow sp cap ∗ ptsToUninit sp 16896 ∗
          ptsTo randPtr dqRand randBytes ∗
          ptsTo statePtr .full (encapsStateBytes rHat e2Spec randBytes) ∗
          ptsTo ssPtr .full ssBytes ∗
          ptsTo sretPtr .full
            ([0#8] ++ ((List.range 3).map fun i => compressAndEncode 10 (uVec.getD i zeroPoly)).flatten) ∗
          R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x7744#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp cap ∗
        CalleeSavedAt sp [ssPtr, sretPtr, randPtr, statePtr, stateLen] ∗
        ptsToUninit (sp + 0x28#64) 0x4d8 ∗ e2SpillSlots sp (PolyVec128 e2) ∗
        ptsToUninit (sp + 0x720#64) 0x190 ∗
        polySlots128 (sp + 0x8b0#64) .full (PolyVec128 u0) ∗
        polySlots128 (sp + 0xab0#64) .full (PolyVec128 u1) ∗
        polySlots128 (sp + 0xcb0#64) .full (PolyVec128 u2) ∗
        ptsToUninit (sp + 0xeb0#64) 0xbe0 ∗ ptsTo (sp + 0x1a90#64) .full ssBytes ∗
        ptsToUninit (sp + 0x1ab0#64) 0x1610 ∗
        polySlots128 (sp + 0x30c0#64) .full (PolyVec128 r0) ∗
        polySlots128 (sp + 0x32c0#64) .full (PolyVec128 r1) ∗
        polySlots128 (sp + 0x34c0#64) .full (PolyVec128 r2) ∗
        ptsToUninit (sp + 0x36c0#64) 0xb40 ∗ ptsTo randPtr dqRand randBytes ∗
        ptsToUninit statePtr 2080 ∗ ptsToUninit ssPtr 32 ∗ ptsToUninit sretPtr 961 ∗ R) post := by
  generalize hct1_def :
    ((List.range 3).map fun i => compressAndEncode 10 (uVec.getD i zeroPoly)).flatten = ct1 at *
  generalize hes_def : encapsStateBytes rHat e2Spec randBytes = es at *
  have hct1_eq : ser10PolyBytes u0 ++ ser10PolyBytes u1 ++ ser10PolyBytes u2 = ct1 := by
    subst hct1_def
    have h3 : List.range 3 = [0, 1, 2] := by decide
    simp only [h3, List.map, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.append_assoc,
      ser10PolyBytes_eq_compressAndEncode hBu hbnd_u0 hrep_u0,
      ser10PolyBytes_eq_compressAndEncode hBu hbnd_u1 hrep_u1,
      ser10PolyBytes_eq_compressAndEncode hBu hbnd_u2 hrep_u2]
  have hes_eq : poly16VecBytes r0 ++ poly16VecBytes r1 ++ poly16VecBytes r2 ++
      poly16VecBytes e2 ++ randBytes = es := by
    subst hes_def; rw [encapsStateBytes_eq_append,
      poly16VecBytes_eq_centered (polyBounded16_mono hBr hbnd_r0) hrep_r0,
      poly16VecBytes_eq_centered (polyBounded16_mono hBr hbnd_r1) hrep_r1,
      poly16VecBytes_eq_centered (polyBounded16_mono hBr hbnd_r2) hrep_r2,
      poly16VecBytes_eq_centered (polyBounded16_mono hBe2 hbnd_e2) hrep_e2]
  refine step_ser_phase5_prep hpl rb hrb_sp hsp_align hsp_bnd hss_len hrand_len ?_
  intro rb1 hsp1 hx0_1 hx1_1 hx2_1; rw [hct1_eq, hes_eq]
  have hes_len : es.length = 2080 := hes_def ▸ encapsStateBytes_length rHat e2Spec hrand_len
  refine step_ser_to_bytes_call hpl rb1 (encapsStateToBytesSpec .full es)
    (encapsStateToBytesSpec_frameX30 .full es) rfl
    (encapsState_to_bytes_atom_ok onExit pl .full es) hsp1 hsp_align
    (by dsimp only [encapsStateToBytesSpec]; rw [hx0_1, hx1_1]
        have hp : es.length = 2080 ∧ 2080 ≤ rb1.x2.toNat := ⟨hes_len, by rw [hx2_1]; exact hstate_len⟩
        sep_frame; exact .rfl) ?_
  intro rb2 hcs2; dsimp only [encapsStateToBytesSpec]; rw [hx0_1, hx1_1]
  refine Reaches.mono_pre (P' := ⌜rb2.x0 = 0xff#64⌝ ∗ _) (by sep_frame; exact .rfl)
    (Reaches.pure_left fun hx0_2 => ?_)
  have hsp2 : rb2.sp = sp := hcs2.sp_eq.trans hsp1
  cases rb2; dsimp only at hsp2 hx0_2; cases hsp2.symm; cases hx0_2.symm
  refine step_seg (idx := 516) (start := 0x7b2c) (len := 0x0c) (bs := seg7b2c.bytes) ?_
  ntt768_chunk_steps (latch := false) to 0x08
  sym_branch _hbr; bind_regs rb3
  refine rw_pc (pc2 := pl.atomAddr encapsulate1SerializedAtom.id + 0x7b4c#64)
    (by simp only [p5Pl_atomAddr, BitVec.add_assoc]; rfl) ?_
  have hct1_len : ct1.length = 960 := by rw [← hct1_eq]; simp [ser10PolyBytes_length]
  refine step_ser_7b4c hpl rb3 rfl hsp_align hsp_bnd hsret_bnd hss_len hct1_len ?_
  intro rb4 hsp4; refine Reaches.bupd_left ?_ (hcont rb4 hsp4)
  rw [ptsToUninit_sp_eq_uninitSizes sp [16, 0x8a0, 2080, 0xa00, 960, 0x1830, 32, 0xb20]]
  dsimp only [uninitSizes, Nat.reduceAdd]; rw [BitVec.add_zero]; sep_frame

set_option maxHeartbeats 400000 in
set_option maxRecDepth 2048 in
/-- Phase 5 short-state error outcome (`stateLen.toNat < 2080`, `+0x7744 .. +0x7b74`):
calls `EncapsState::to_bytes` (`w0 = 1`), writes `Err(InvalidInputLength)` (`[1#8, 1#8]`) to
`sretPtr` without touching `statePtr` or `ssPtr`, and collapses the `16,896`-byte local stack
frame back into `ptsToUninit sp 16896`. -/
theorem step_ser_phase5_short_state {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Encaps1Placement pl) (rb : MachineRegs)
    {sp ssPtr sretPtr randPtr statePtr stateLen : BitVec 64} {cap : Nat} {dqRand : Dfrac}
    {u0 u1 u2 r0 r1 r2 e2 : Poly16} {ssBytes randBytes : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hrb_sp : rb.sp = sp) (hsp_align : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 16896 ≤ 2 ^ 64)
    (hstate_short : stateLen.toNat < 2080)
    (hss_len : ssBytes.length = 32) (hrand_len : randBytes.length = 32)
    (hcont : ∀ rb' : MachineRegs, rb'.sp = sp →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x7b74#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow sp cap ∗ ptsToUninit sp 16896 ∗
          ptsTo randPtr dqRand randBytes ∗ ptsTo sretPtr .full [1#8, 1#8] ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x7744#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp cap ∗
        CalleeSavedAt sp [ssPtr, sretPtr, randPtr, statePtr, stateLen] ∗
        ptsToUninit (sp + 0x28#64) 0x4d8 ∗ e2SpillSlots sp (PolyVec128 e2) ∗
        ptsToUninit (sp + 0x720#64) 0x190 ∗
        polySlots128 (sp + 0x8b0#64) .full (PolyVec128 u0) ∗
        polySlots128 (sp + 0xab0#64) .full (PolyVec128 u1) ∗
        polySlots128 (sp + 0xcb0#64) .full (PolyVec128 u2) ∗
        ptsToUninit (sp + 0xeb0#64) 0xbe0 ∗ ptsTo (sp + 0x1a90#64) .full ssBytes ∗
        ptsToUninit (sp + 0x1ab0#64) 0x1610 ∗
        polySlots128 (sp + 0x30c0#64) .full (PolyVec128 r0) ∗
        polySlots128 (sp + 0x32c0#64) .full (PolyVec128 r1) ∗
        polySlots128 (sp + 0x34c0#64) .full (PolyVec128 r2) ∗
        ptsToUninit (sp + 0x36c0#64) 0xb40 ∗ ptsTo randPtr dqRand randBytes ∗
        ptsToUninit sretPtr 2 ∗ R) post := by
  refine step_ser_phase5_prep hpl rb hrb_sp hsp_align hsp_bnd hss_len hrand_len ?_
  intro rb1 hsp1 _ _ hx2_1
  refine step_ser_to_bytes_call hpl rb1 encapsStateToBytesShortSpec
    encapsStateToBytesShortSpec_frameX30 rfl
    (encapsState_to_bytes_short_atom_ok onExit pl) hsp1 hsp_align
    (by dsimp only [encapsStateToBytesShortSpec]
        have hp : rb1.x2.toNat < 2080 := by rw [hx2_1]; exact hstate_short
        sep_frame; exact .rfl) ?_
  intro rb2 hcs2; dsimp only [encapsStateToBytesShortSpec]
  refine Reaches.mono_pre (P' := ⌜rb2.x0 = 1#64⌝ ∗ _) (by sep_frame; exact .rfl)
    (Reaches.pure_left fun hx0_2 => ?_)
  have hsp2 : rb2.sp = sp := hcs2.sp_eq.trans hsp1
  cases rb2; dsimp only at hsp2 hx0_2; cases hsp2.symm; cases hx0_2.symm
  refine step_seg (idx := 516) (start := 0x7b2c) (len := 0x0c) (bs := seg7b2c.bytes) ?_
  ntt768_chunk_steps (latch := false) to 0x08
  sym_branch _hbr; refine end_seg (endOff := 0x7b38) ?_; bind_regs rb3
  rw [AtomSep.CalleeSavedAt_pair,
    AtomSep.ptsToUninit_add (addr := sretPtr) (m := 1) (n := 1) (by decide)]
  dsimp only [AtomSep.ptsToU64]
  refine step_seg (idx := 517) (start := 0x7b38) (len := 0x14) (bs := seg7b38.bytes) ?_
  ntt768_chunk_steps (latch := false) to 0x10; ntt768_step; bind_regs rb4
  refine rw_pc (pc2 := pl.atomAddr encapsulate1SerializedAtom.id + 0x7b74#64)
    (by simp only [p5Pl_atomAddr, BitVec.add_assoc]; rfl) ?_
  refine rw_slot (A := ptsTo sretPtr .full [1#8] ∗ ptsTo (sretPtr + 1#64) .full [1#8])
    (ptsTo sretPtr .full [1#8, 1#8])
    (by rw [show ([1#8, 1#8] : List (BitVec 8)) = [1#8] ++ [1#8] from rfl,
            AtomSep.ptsTo_append (by decide)]; exact .rfl) ?_
  refine Reaches.bupd_left ?_ (hcont rb4 rfl)
  have hct1_len : (ser10PolyBytes u0 ++ ser10PolyBytes u1 ++ ser10PolyBytes u2).length = 960 := by
    simp [ser10PolyBytes_length]
  have hes_len : (poly16VecBytes r0 ++ poly16VecBytes r1 ++ poly16VecBytes r2 ++
      poly16VecBytes e2 ++ randBytes).length = 2080 := by simp [hrand_len]
  rw [ptsToUninit_sp_eq_uninitSizes sp [8, 8, 0x8a0, 2080, 0xa00, 960, 0x1830, 32, 0xb20]]
  dsimp only [uninitSizes, Nat.reduceAdd, AtomSep.ptsToU64]; rw [BitVec.add_zero]; sep_frame

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Compress
