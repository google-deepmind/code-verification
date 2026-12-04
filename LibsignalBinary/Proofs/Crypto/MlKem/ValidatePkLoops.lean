/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2SimdBase
public import LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkPure -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Simd
meta import Lean
meta import GeneratedLean.CryptoAtoms

/-!
# Zeroing & NEON Loop Proofs for `validate_pk_bytes` (`LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkLoops`)

Verifies all stack-zeroing blocks and 16-iteration NEON `deserialize_12`-mod-`3329` and
`serialize_12` loops in `mlkem768::incremental::validate_pk_bytes` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkLoops

open Arm64 (Instr leBytes16 leBytes32 leBytes128 word32OfBytesLE)
open Arm64.Process (ProcessOutcome)
open Carbon.Pure (leBytes128_length)
open Carbon (Dfrac SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved Reaches emp
  ptsTo ptsTo_append ptsTo_uninit_of_full ptsToUninit ptsToUninit_add regsOwn sepConj_assoc
  sepConj_mono sepConj_mono_left bupd_intro bupd_sepConj bupd_frame_mid pers_dup)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded relocSiteAt step_atom_pure_noReloc)
open CryptoGames.MLKEM (byteEncode)
open LibsignalBinary.Generated.Crypto (rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental17validate_pk_bytesAtom)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (lane16 dup8x16 PolyVec128 ext_lane16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (simdAdd8h simdUshl8h simdCmhs8h
  simdCmltZero8h simdTbl16b simdExt16b simdTrn1_8h simdTrn2_8h simdTrn1_4s simdTrn2_4s simdSli4s
  simdSli2d lane16_simdAdd8h)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2SimdBase (subAtom shiftPl
  codeAtomLoaded_subslice_noRelocs dup4x32 evalPure_simdAdd8h evalPure_simdAnd16b)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Simd (evalPure_simdUshl8h evalPure_bic8h_0xf0_lsl8
  evalPure_simdCmltZero8h evalPure_simdExt16b_8 evalPure_simdTbl16b evalPure_simdTrn1_8h
  evalPure_simdTrn2_8h evalPure_simdTrn1_4s evalPure_simdTrn2_4s)
open LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkPure (cst3bc0Vec reducePolyModQ reducePoly16ModQ
  deserModQHalfVec deserModQ_chunk_eq_polyVec128 ser12VecPipe ser12StoreBytes_eq_slice
  evalPure_bic8h_0x0d_lsl8 evalPure_simdCmhs8h evalPure_simdSli4s_12 evalPure_simdSli2d_24
  evalPure_dupScalar_h2)

abbrev validatePkAtom : Carbon.ObjLink.CodeAtom :=
  rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental17validate_pk_bytesAtom

/-! ## 1. Sub-Atom Slicing & Fast Pure AdvSIMD Step Combinator -/

open Lean Meta in
local elab "vpk_slice%" ppSpace atomId:ident ppSpace startStx:num ppSpace lenStx:num : term => do
  let start := startStx.getNat; let len := lenStx.getNat
  let nm ← resolveGlobalConstNoOverload atomId
  let mut cur ← whnf (mkApp (mkConst ``Carbon.ObjLink.CodeAtom.bytes) (mkConst nm))
  for _ in [0 : start] do
    unless cur.isAppOfArity ``List.cons 3 do cur ← whnf cur
    cur := cur.getArg! 2
  let mut elems : Array Expr := Array.mkEmpty len
  for _ in [0 : len] do
    unless cur.isAppOfArity ``List.cons 3 do cur ← whnf cur
    elems := elems.push (cur.getArg! 1); cur := cur.getArg! 2
  let bv8Ty := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let consFn := mkApp (mkConst ``List.cons [0]) bv8Ty
  let mut res := mkApp (mkConst ``List.nil [0]) bv8Ty
  for idx in [0 : elems.size] do res := mkApp2 consFn elems[elems.size - 1 - idx]! res
  return res

private theorem readVReg_0 (r : MachineRegs) : r.readVReg128 (0#5 : Arm64.VReg) = r.simd.v0 := rfl
private theorem readVReg_1 (r : MachineRegs) : r.readVReg128 (1#5 : Arm64.VReg) = r.simd.v1 := rfl
private theorem readVReg_2 (r : MachineRegs) : r.readVReg128 (2#5 : Arm64.VReg) = r.simd.v2 := rfl
private theorem readVReg_3 (r : MachineRegs) : r.readVReg128 (3#5 : Arm64.VReg) = r.simd.v3 := rfl
private theorem readVReg_4 (r : MachineRegs) : r.readVReg128 (4#5 : Arm64.VReg) = r.simd.v4 := rfl
private theorem readVReg_5 (r : MachineRegs) : r.readVReg128 (5#5 : Arm64.VReg) = r.simd.v5 := rfl
private theorem readVReg_6 (r : MachineRegs) : r.readVReg128 (6#5 : Arm64.VReg) = r.simd.v6 := rfl
private theorem writeVReg_1 (r : MachineRegs) (v : BitVec 128) : r.writeVReg128 (1#5 : Arm64.VReg) v = { r with simd := { r.simd with v1 := v } } := rfl
private theorem writeVReg_2 (r : MachineRegs) (v : BitVec 128) : r.writeVReg128 (2#5 : Arm64.VReg) v = { r with simd := { r.simd with v2 := v } } := rfl
private theorem writeVReg_3 (r : MachineRegs) (v : BitVec 128) : r.writeVReg128 (3#5 : Arm64.VReg) v = { r with simd := { r.simd with v3 := v } } := rfl
private theorem writeVReg_4 (r : MachineRegs) (v : BitVec 128) : r.writeVReg128 (4#5 : Arm64.VReg) v = { r with simd := { r.simd with v4 := v } } := rfl
private theorem writeVReg_5 (r : MachineRegs) (v : BitVec 128) : r.writeVReg128 (5#5 : Arm64.VReg) v = { r with simd := { r.simd with v5 := v } } := rfl

private theorem step_seg_eval {onExit : ProcessOutcome → Prop} {R : SepProp}
    {atom : Carbon.ObjLink.CodeAtom} {pl : LinkPlacement} {off : BitVec 64}
    {inst : Instr} {rb rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (heval : Carbon.evalPureInstr? (pl.atomAddr atom.id + off) inst rb =
      some ((pl.atomAddr atom.id + off) + 4#64, rb'))
    (hoff_al : off.toNat % 4 = 0 := by decide) (hoff_bnd : off.toNat + 4 ≤ atom.bytes.length := by decide)
    (hrel : relocSiteAt atom.relocs off.toNat = none := by rfl)
    (hal_atom : Nat.max atom.align 4 % 4 = 0 := by rfl)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off.toNat) = some inst := by decide)
    (hcont : Reaches onExit (pl.atomAddr atom.id + (off + 4#64))
      (CodeAtomLoaded atom pl ∗ regsOwn rb' ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + off)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ R) post := by
  have hbvo : BitVec.ofNat 64 off.toNat = off := by simp
  rw [← hbvo] at heval ⊢
  refine step_atom_pure_noReloc (Entails.refl _) hoff_al hoff_bnd hrel hal_atom hdec heval ?_
  rw [hbvo, BitVec.add_assoc]; exact hcont

local macro "step_pure_vpk" e:term : tactic =>
  `(tactic| (
    refine step_seg_eval ($e) (hcont := ?_)
    simp (config := { decide := false }) only [readVReg_0, readVReg_1, readVReg_2, readVReg_3,
      readVReg_4, readVReg_5, readVReg_6, writeVReg_1, writeVReg_2, writeVReg_3, writeVReg_4, writeVReg_5]))

theorem enter_subslice_keep_ctx {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {idx start len : Nat} {bs : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded validatePkAtom pl) (hbs : bs = (validatePkAtom.bytes.drop start).take len)
    (hlen4 : len % 4 = 0) (hstart4 : start % 4 = 0) (hbnd : start + len ≤ validatePkAtom.bytes.length)
    (hrel : validatePkAtom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true)
    (hseg : Reaches onExit ((shiftPl pl (pl.atomAddr validatePkAtom.id + BitVec.ofNat 64 start)).atomAddr (subAtom idx bs).id + 0#64)
      (CodeAtomLoaded (subAtom idx bs) (shiftPl pl (pl.atomAddr validatePkAtom.id + BitVec.ofNat 64 start)) ∗ (ctx ∗ R)) post) :
    Reaches onExit (pl.atomAddr validatePkAtom.id + BitVec.ofNat 64 start) (ctx ∗ R) post := by
  have hdup : (ctx ∗ R) ⊢ (CodeAtomLoaded (subAtom idx bs) (shiftPl pl (pl.atomAddr validatePkAtom.id + BitVec.ofNat 64 start)) ∗ (ctx ∗ R)) := by
    refine Entails.trans (sepConj_mono_left R (Entails.of_eq (pers_dup ctx))) ?_
    rw [sepConj_assoc]; exact sepConj_mono_left _ (Entails.trans hcode (codeAtomLoaded_subslice_noRelocs hbs hlen4 hstart4 (by decide) hbnd hrel))
  rw [← show ((shiftPl pl (pl.atomAddr validatePkAtom.id + BitVec.ofNat 64 start)).atomAddr (subAtom idx bs).id + 0#64) =
      pl.atomAddr validatePkAtom.id + BitVec.ofNat 64 start by simp [shiftPl]]
  exact Reaches.mono_pre hdup hseg

theorem exit_subslice {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {idx start len : Nat} {bs : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit (pl.atomAddr validatePkAtom.id + BitVec.ofNat 64 (start + len)) R post) :
    Reaches onExit ((shiftPl pl (pl.atomAddr validatePkAtom.id + BitVec.ofNat 64 start)).atomAddr (subAtom idx bs).id + BitVec.ofNat 64 len)
      (CodeAtomLoaded (subAtom idx bs) (shiftPl pl (pl.atomAddr validatePkAtom.id + BitVec.ofNat 64 start)) ∗ R) post := by
  rw [show ((shiftPl pl (pl.atomAddr validatePkAtom.id + BitVec.ofNat 64 start)).atomAddr (subAtom idx bs).id + BitVec.ofNat 64 len) =
      pl.atomAddr validatePkAtom.id + BitVec.ofNat 64 (start + len) by simp [shiftPl, BitVec.add_assoc, ← BitVec.ofNat_add]]
  exact Reaches.mono_pre (by sep_cancel) hcont

private theorem bind_regs2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C : SepProp} {r : MachineRegs} {Rest : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ rb' : MachineRegs, rb' = r → Reaches onExit pc (C ∗ regsOwn rb' ∗ Rest) post) :
    Reaches onExit pc (C ∗ regsOwn r ∗ Rest) post := h r rfl

/-! ## 2. Sub-Atom Definitions, Stack Slots, & Generic 16-Iteration Loop Combinator -/

@[expose] def segZero8b0    : Carbon.ObjLink.CodeAtom := subAtom 10 (vpk_slice% validatePkAtom 0x00d8 0x0080)
@[expose] def segZeroAb0    : Carbon.ObjLink.CodeAtom := subAtom 11 (vpk_slice% validatePkAtom 0x0158 0x0080)
@[expose] def segZeroAb0Stp : Carbon.ObjLink.CodeAtom := subAtom 12 (vpk_slice% validatePkAtom 0x0384 0x0040)
@[expose] def segZeroSer384 : Carbon.ObjLink.CodeAtom := subAtom 13 (vpk_slice% validatePkAtom 0x0468 0x0060)
@[expose] def segDeser0     : Carbon.ObjLink.CodeAtom := subAtom 14 (vpk_slice% validatePkAtom 0x01d8 0x0060)
@[expose] def segDeser1     : Carbon.ObjLink.CodeAtom := subAtom 15 (vpk_slice% validatePkAtom 0x02f0 0x0060)
@[expose] def segDeser2     : Carbon.ObjLink.CodeAtom := subAtom 16 (vpk_slice% validatePkAtom 0x03c4 0x0060)
@[expose] def segSer0       : Carbon.ObjLink.CodeAtom := subAtom 17 (vpk_slice% validatePkAtom 0x04c8 0x0098)
@[expose] def segSer12      : Carbon.ObjLink.CodeAtom := subAtom 18 (vpk_slice% validatePkAtom 0x0604 0x0098)

@[expose] def polyChunk32 (ekSlice : List (BitVec 8)) (c : Nat) : List (BitVec 8) :=
  leBytes128 (PolyVec128 (reducePoly16ModQ ekSlice) ⟨(2 * c) % 32, by omega⟩) ++
  leBytes128 (PolyVec128 (reducePoly16ModQ ekSlice) ⟨(2 * c + 1) % 32, by omega⟩)

/-- 512-byte little-endian `i16[256]` stack representation of `reducePoly16ModQ ekSlice`. -/
@[expose] def polyModQBytes (ekSlice : List (BitVec 8)) : List (BitVec 8) :=
  ((List.range 16).map (polyChunk32 ekSlice)).flatten

@[simp] theorem polyModQBytes_length (ekSlice : List (BitVec 8)) :
    (polyModQBytes ekSlice).length = 512 := by
  have hr16 : List.range 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] := rfl
  unfold polyModQBytes polyChunk32; rw [hr16]; simp

private def uninitSlots (base : BitVec 64) (off step : Nat) : Nat → SepProp
  | 0 => emp | n + 1 => ptsToUninit (base + BitVec.ofNat 64 off) step ∗ uninitSlots base (off + step) step n

private theorem ptsToUninit_eq_uninitSlots (base : BitVec 64) (off step n : Nat) (hbnd : step * n ≤ 2 ^ 64) :
    ptsToUninit (base + BitVec.ofNat 64 off) (step * n) = uninitSlots base off step n := by
  induction n generalizing off with
  | zero => simp [uninitSlots]
  | succ k ih =>
    have hm : step * (k + 1) = step + step * k := by rw [Nat.mul_succ, Nat.add_comm]
    rw [hm] at hbnd ⊢
    rw [ptsToUninit_add (by omega), show (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 step =
        base + BitVec.ofNat 64 (off + step) by rw [BitVec.add_assoc, ← BitVec.ofNat_add],
        ih (off + step) (by omega)]; rfl

private def zeroSlots (base : BitVec 64) (off step : Nat) (z : List (BitVec 8)) : Nat → SepProp
  | 0 => emp | n + 1 => ptsTo (base + BitVec.ofNat 64 off) .full z ∗ zeroSlots base (off + step) step z n

private theorem zeroSlots_to_uninit (base : BitVec 64) (off step : Nat) (z : List (BitVec 8))
    (hz : z.length = step) (n : Nat) (hbnd : step * n ≤ 2 ^ 64) :
    zeroSlots base off step z n ⊢ |==> ptsToUninit (base + BitVec.ofNat 64 off) (step * n) := by
  rw [ptsToUninit_eq_uninitSlots base off step n hbnd]
  induction n generalizing off with
  | zero => simp [zeroSlots, uninitSlots]; exact bupd_intro emp
  | succ k ih =>
    have hm : step * (k + 1) = step + step * k := by rw [Nat.mul_succ, Nat.add_comm]
    exact Entails.trans (sepConj_mono (by rw [← hz]; exact ptsTo_uninit_of_full _ z)
      (ih (off + step) (by omega))) (bupd_sepConj _ _)

private def uninitIdxChunks (base : BitVec 64) (step : Nat) : Nat → Nat → SepProp
  | 0, _ => emp | rem + 1, c => ptsToUninit (base + BitVec.ofNat 64 (step * c)) step ∗ uninitIdxChunks base step rem (c + 1)

private theorem ptsToUninit_eq_uninitIdxChunks (base : BitVec 64) (step : Nat) (hbnd : step * 16 ≤ 2 ^ 64) :
    ptsToUninit base (step * 16) = uninitIdxChunks base step 16 0 := by
  have hgen : ∀ (rem c : Nat), c + rem = 16 → step * rem ≤ 2 ^ 64 →
      ptsToUninit (base + BitVec.ofNat 64 (step * c)) (step * rem) = uninitIdxChunks base step rem c := by
    intro rem; induction rem with
    | zero => intro c _ _; simp [uninitIdxChunks]
    | succ k ih =>
      intro c hc hsr
      have hm : step * (k + 1) = step + step * k := by rw [Nat.mul_succ, Nat.add_comm]
      rw [hm] at hsr ⊢
      rw [ptsToUninit_add (by omega), show (base + BitVec.ofNat 64 (step * c)) + BitVec.ofNat 64 step =
          base + BitVec.ofNat 64 (step * (c + 1)) by rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ],
          ih (c + 1) (by omega) (by omega)]; rfl
  simpa using hgen 16 0 rfl hbnd

private def fullIdxChunks (dq : Dfrac) (base : BitVec 64) (step : Nat) (f : Nat → List (BitVec 8)) : Nat → Nat → SepProp
  | 0, _ => emp | rem + 1, c => ptsTo (base + BitVec.ofNat 64 (step * c)) dq (f c) ∗ fullIdxChunks dq base step f rem (c + 1)

private theorem fullIdxChunks_eq_ptsTo (dq : Dfrac) (base : BitVec 64) (step : Nat)
    (f : Nat → List (BitVec 8)) (hstep : 0 < step) (hf : ∀ i, i < 16 → (f i).length = step)
    (hva : base.toNat + step * 16 ≤ 2 ^ 64) :
    fullIdxChunks dq base step f 16 0 = ptsTo base dq (((List.range 16).map f).flatten) := by
  have hgen : ∀ (rem c : Nat), c + rem = 16 →
      (base + BitVec.ofNat 64 (step * c)).toNat + step * rem ≤ 2 ^ 64 →
      fullIdxChunks dq base step f rem c =
        ptsTo (base + BitVec.ofNat 64 (step * c)) dq (((List.range rem).map (fun k => f (c + k))).flatten) := by
    intro rem; induction rem with
    | zero => intro c _ _; simp [fullIdxChunks]
    | succ r ih =>
      intro c hsum hva_c
      have hm : step * (r + 1) = step + step * r := by rw [Nat.mul_succ, Nat.add_comm]
      rw [hm] at hva_c
      have hlen0 : (f c).length = step := hf c (by omega)
      have htail_len : (((List.range r).map (fun k => f (c + 1 + k))).flatten).length = step * r := by
        have hle16 : c + 1 + r ≤ 16 := by omega
        clear * - hf hle16; induction r with
        | zero => simp
        | succ m ihm =>
          rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ihm (by omega)]
          simp [hf (c + 1 + m) (by omega), Nat.mul_succ]
      have hadd : (base + BitVec.ofNat 64 (step * c)) + BitVec.ofNat 64 step =
          base + BitVec.ofNat 64 (step * (c + 1)) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
      have hva' : (base + BitVec.ofNat 64 (step * (c + 1))).toNat + step * r ≤ 2 ^ 64 := by
        rcases Nat.eq_zero_or_pos r with rfl | hr
        · rw [Nat.mul_zero, Nat.add_zero]; exact Nat.le_of_lt (base + BitVec.ofNat 64 (step * (c + 1))).isLt
        · have := Nat.mul_pos hstep hr
          rw [← hadd, BitVec.toNat_add_of_lt (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      dsimp only [fullIdxChunks]; rw [ih (c + 1) (by omega) hva']
      have hr_cons : ((List.range (r + 1)).map (fun k => f (c + k))).flatten =
          f c ++ ((List.range r).map (fun k => f (c + 1 + k))).flatten := by
        rw [List.range_succ_eq_map, List.map_cons, List.flatten_cons, Nat.add_zero, List.map_map]
        congr 2; apply List.map_congr_left; intro k _; dsimp [Function.comp]; congr 1; omega
      rw [hr_cons, ptsTo_append (by rw [hlen0, htail_len]; omega), hlen0, hadd]
  simpa using hgen 16 0 rfl (by simpa using hva)

private theorem ptsTo_eq_sliceIdxChunks (dq : Dfrac) (base : BitVec 64) (step : Nat)
    (bs : List (BitVec 8)) (hstep : 0 < step) (hlen : bs.length = step * 16)
    (hva : base.toNat + step * 16 ≤ 2 ^ 64) :
    ptsTo base dq bs =
      fullIdxChunks dq base step (fun c => Carbon.Pure.readSlice bs (step * c) step) 16 0 := by
  rw [fullIdxChunks_eq_ptsTo dq base step _ hstep (fun c hc => Carbon.Pure.readSlice_length (by
    have hle : step * (c + 1) ≤ step * 16 := Nat.mul_le_mul_left step (by omega)
    rw [Nat.mul_succ] at hle; omega)) hva]
  congr 1
  have hcat : ∀ m : Nat, m ≤ 16 →
      ((List.range m).map (fun k => Carbon.Pure.readSlice bs (step * k) step)).flatten = bs.take (step * m) := by
    intro m hm; induction m with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.flatten_append, ih (by omega)]
      simp [Carbon.Pure.readSlice, Nat.mul_succ, List.take_add]
  rw [hcat 16 (by decide), List.take_of_length_le (by omega)]

private theorem run_loop16 {onExit : ProcessOutcome → Prop}
    {seg : Carbon.ObjLink.CodeAtom} {pl' : LinkPlacement} {endOff : BitVec 64}
    {dqIn : Dfrac} {inBase outBase : BitVec 64} {inStep outStep : Nat}
    {inFn outFn : Nat → List (BitVec 8)} {Inv : Nat → MachineRegs → Prop}
    {Done : MachineRegs → Prop} {rc0 : MachineRegs} {F : SepProp} {post : BitVec 64 → SepProp}
    (hinv0 : Inv 0 rc0)
    (hiter : ∀ (c : Nat) (rc : MachineRegs) (R : SepProp), c < 16 → Inv c rc →
      (c + 1 < 16 → ∀ rb1, Inv (c + 1) rb1 →
        Reaches onExit (pl'.atomAddr seg.id + 0#64) (CodeAtomLoaded seg pl' ∗ regsOwn rb1 ∗
          ptsTo (inBase + BitVec.ofNat 64 (inStep * c)) dqIn (inFn c) ∗
          ptsTo (outBase + BitVec.ofNat 64 (outStep * c)) .full (outFn c) ∗ R) post) →
      (c = 15 → ∀ rb1, Done rb1 →
        Reaches onExit (pl'.atomAddr seg.id + endOff) (CodeAtomLoaded seg pl' ∗ regsOwn rb1 ∗
          ptsTo (inBase + BitVec.ofNat 64 (inStep * c)) dqIn (inFn c) ∗
          ptsTo (outBase + BitVec.ofNat 64 (outStep * c)) .full (outFn c) ∗ R) post) →
      Reaches onExit (pl'.atomAddr seg.id + 0#64) (CodeAtomLoaded seg pl' ∗ regsOwn rc ∗
        ptsTo (inBase + BitVec.ofNat 64 (inStep * c)) dqIn (inFn c) ∗
        ptsToUninit (outBase + BitVec.ofNat 64 (outStep * c)) outStep ∗ R) post)
    (hk : ∀ rb1, Done rb1 → Reaches onExit (pl'.atomAddr seg.id + endOff)
        (CodeAtomLoaded seg pl' ∗ regsOwn rb1 ∗ fullIdxChunks dqIn inBase inStep inFn 16 0 ∗
          fullIdxChunks .full outBase outStep outFn 16 0 ∗ F) post) :
    Reaches onExit (pl'.atomAddr seg.id + 0#64) (CodeAtomLoaded seg pl' ∗ regsOwn rc0 ∗
        fullIdxChunks dqIn inBase inStep inFn 16 0 ∗ uninitIdxChunks outBase outStep 16 0 ∗ F) post := by
  have hgen : ∀ (rem c : Nat) (rc : MachineRegs) (G : SepProp), 0 < rem → c + rem = 16 → Inv c rc →
      (∀ rb1, Done rb1 → Reaches onExit (pl'.atomAddr seg.id + endOff)
        (CodeAtomLoaded seg pl' ∗ regsOwn rb1 ∗ fullIdxChunks dqIn inBase inStep inFn rem c ∗
          fullIdxChunks .full outBase outStep outFn rem c ∗ G) post) →
      Reaches onExit (pl'.atomAddr seg.id + 0#64) (CodeAtomLoaded seg pl' ∗ regsOwn rc ∗
        fullIdxChunks dqIn inBase inStep inFn rem c ∗ uninitIdxChunks outBase outStep rem c ∗ G) post := by
    intro rem; induction rem with
    | zero => intro _ _ _ hpos; omega
    | succ r ih =>
      intro c rc G _ hsum hinv hk_c; dsimp only [fullIdxChunks, uninitIdxChunks]
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · refine flip Reaches.mono_pre (hiter c rc G (by omega) hinv (fun hlt => by omega) fun _ rb1 hdone =>
          flip Reaches.mono_pre (hk_c rb1 hdone) (by dsimp [fullIdxChunks]; sep_cancel)) ?_
        dsimp [fullIdxChunks, uninitIdxChunks]; sep_cancel
      · refine flip Reaches.mono_pre (hiter c rc
          (fullIdxChunks dqIn inBase inStep inFn r (c + 1) ∗ uninitIdxChunks outBase outStep r (c + 1) ∗ G)
          (by omega) hinv (fun _ rb1 hinv1 => flip Reaches.mono_pre (ih (c + 1) rb1
            (ptsTo (inBase + BitVec.ofNat 64 (inStep * c)) dqIn (inFn c) ∗
             ptsTo (outBase + BitVec.ofNat 64 (outStep * c)) .full (outFn c) ∗ G)
            hr_pos (by omega) hinv1 fun rb2 hdone =>
              flip Reaches.mono_pre (hk_c rb2 hdone) (by dsimp [fullIdxChunks]; sep_cancel)) (by sep_cancel))
          (fun hc15 => by omega)) (by sep_cancel)
  exact hgen 16 0 rc0 F (by decide) rfl hinv0 hk

/-! ## 3. Stack-Zeroing Block Proofs -/

set_option maxRecDepth 65536 in
theorem step_zero_q2_512 {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {idx start off : Nat} {seg : Carbon.ObjLink.CodeAtom} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded validatePkAtom pl) (hsp : rb.sp.toNat % 16 = 0)
    (hkind : seg = segZero8b0 ∧ off = 0x8b0 ∨ seg = segZeroAb0 ∧ off = 0xab0)
    (hsub : seg = subAtom idx seg.bytes := by rfl)
    (hbs : seg.bytes = (validatePkAtom.bytes.drop start).take 0x0080 := by decide)
    (hstart4 : start % 4 = 0 := by decide) (hbnd : start + 0x0080 ≤ validatePkAtom.bytes.length := by decide)
    (hrel : validatePkAtom.relocs.all
      (fun r => decide (r.offset < start ∨ start + 0x0080 ≤ r.offset)) = true := by decide)
    (hcont : Reaches onExit (pl.atomAddr validatePkAtom.id + BitVec.ofNat 64 (start + 0x0080))
      (ctx ∗ regsOwn rb ∗ ptsToUninit (rb.sp + BitVec.ofNat 64 off) 512 ∗ R) post) :
    Reaches onExit (pl.atomAddr validatePkAtom.id + BitVec.ofNat 64 start)
      (ctx ∗ regsOwn rb ∗ ptsToUninit (rb.sp + BitVec.ofNat 64 off) 512 ∗ R) post := by
  refine enter_subslice_keep_ctx (idx := idx) (start := start) (len := 0x0080)
    (bs := seg.bytes) hcode hbs (by decide) hstart4 hbnd hrel ?_
  rw [← hsub]; rcases hkind with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine Reaches.mono_pre (P' := CodeAtomLoaded segZero8b0 _ ∗ regsOwn rb ∗
        (uninitSlots rb.sp 0x8b0 16 32 ∗ ctx ∗ R))
      (by rw [← ptsToUninit_eq_uninitSlots rb.sp 0x8b0 16 32 (by decide)]; sep_cancel) ?_
    simp only [uninitSlots, Nat.reduceAdd, Carbon.sepConj_emp]; sym_steps 16; sym_steps 16; rw [hsub]
    refine exit_subslice (idx := idx) (start := start) (len := 0x0080) ?_
    refine Reaches.mono_pre (P' := (ctx ∗ regsOwn rb) ∗ zeroSlots rb.sp 0x8b0 16 (leBytes128 rb.simd.v2) 32 ∗ R)
      (by simp only [zeroSlots, Nat.reduceAdd, Carbon.sepConj_emp]; sep_cancel) ?_
    exact Reaches.bupd_left (bupd_frame_mid (zeroSlots_to_uninit rb.sp 0x8b0 16 _
      (leBytes128_length _) 32 (by decide))) (Reaches.mono_pre (by sep_cancel) hcont)
  · refine Reaches.mono_pre (P' := CodeAtomLoaded segZeroAb0 _ ∗ regsOwn rb ∗
        (uninitSlots rb.sp 0xab0 16 32 ∗ ctx ∗ R))
      (by rw [← ptsToUninit_eq_uninitSlots rb.sp 0xab0 16 32 (by decide)]; sep_cancel) ?_
    simp only [uninitSlots, Nat.reduceAdd, Carbon.sepConj_emp]; sym_steps 16; sym_steps 16; rw [hsub]
    refine exit_subslice (idx := idx) (start := start) (len := 0x0080) ?_
    refine Reaches.mono_pre (P' := (ctx ∗ regsOwn rb) ∗ zeroSlots rb.sp 0xab0 16 (leBytes128 rb.simd.v2) 32 ∗ R)
      (by simp only [zeroSlots, Nat.reduceAdd, Carbon.sepConj_emp]; sep_cancel) ?_
    exact Reaches.bupd_left (bupd_frame_mid (zeroSlots_to_uninit rb.sp 0xab0 16 _
      (leBytes128_length _) 32 (by decide))) (Reaches.mono_pre (by sep_cancel) hcont)

set_option maxRecDepth 65536 in
theorem step_zero_ab0_stp {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {rb : MachineRegs} {base : BitVec 64} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded validatePkAtom pl) (hx21 : rb.x21 = base)
    (hcont : Reaches onExit (pl.atomAddr validatePkAtom.id + 0x03c4#64)
      (ctx ∗ regsOwn rb ∗ ptsToUninit base 512 ∗ R) post) :
    Reaches onExit (pl.atomAddr validatePkAtom.id + 0x0384#64)
      (ctx ∗ regsOwn rb ∗ ptsToUninit base 512 ∗ R) post := by
  subst hx21
  refine enter_subslice_keep_ctx (idx := 12) (start := 0x0384) (len := 0x0040)
    (bs := segZeroAb0Stp.bytes) hcode (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  have h512 : ptsToUninit rb.x21 512 = uninitSlots rb.x21 0 32 16 := by
    simpa using ptsToUninit_eq_uninitSlots rb.x21 0 32 16 (by decide)
  refine Reaches.mono_pre (P' := CodeAtomLoaded segZeroAb0Stp _ ∗ regsOwn rb ∗
      (uninitSlots rb.x21 0 32 16 ∗ ctx ∗ R)) (by rw [h512]; sep_cancel) ?_
  simp only [uninitSlots, Nat.reduceAdd, BitVec.add_zero, Carbon.sepConj_emp]; sym_steps 16
  refine exit_subslice (idx := 12) (start := 0x0384) (len := 0x0040) ?_
  refine Reaches.mono_pre (P' := (ctx ∗ regsOwn rb) ∗
      zeroSlots rb.x21 0 32 (leBytes128 rb.simd.v2 ++ leBytes128 rb.simd.v2) 16 ∗ R)
    (by simp only [zeroSlots, Nat.reduceAdd, BitVec.add_zero, Carbon.sepConj_emp]; sep_cancel) ?_
  refine Reaches.bupd_left (bupd_frame_mid (zeroSlots_to_uninit rb.x21 0 32 _ (by simp) 16 (by decide))) ?_
  simpa using Reaches.mono_pre (by sep_cancel) hcont

set_option maxRecDepth 65536 in
theorem step_zero_ser {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx] {pl : LinkPlacement} {start : Nat}
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded validatePkAtom pl) (hsp : rb.sp.toNat % 16 = 0)
    (hbs : segZeroSer384.bytes = (validatePkAtom.bytes.drop start).take 0x0060 := by decide)
    (hstart4 : start % 4 = 0 := by decide) (hbnd : start + 0x0060 ≤ validatePkAtom.bytes.length := by decide)
    (hrel : validatePkAtom.relocs.all
      (fun r => decide (r.offset < start ∨ start + 0x0060 ≤ r.offset)) = true := by decide)
    (hcont : Reaches onExit (pl.atomAddr validatePkAtom.id + BitVec.ofNat 64 (start + 0x0060))
      (ctx ∗ regsOwn rb ∗ ptsToUninit (rb.sp + 0x10d0#64) 384 ∗ R) post) :
    Reaches onExit (pl.atomAddr validatePkAtom.id + BitVec.ofNat 64 start)
      (ctx ∗ regsOwn rb ∗ ptsToUninit (rb.sp + 0x10d0#64) 384 ∗ R) post := by
  refine enter_subslice_keep_ctx (idx := 13) (start := start) (len := 0x0060)
    (bs := segZeroSer384.bytes) hcode hbs (by decide) hstart4 hbnd hrel ?_
  refine Reaches.mono_pre (P' := CodeAtomLoaded segZeroSer384 _ ∗ regsOwn rb ∗
      (uninitSlots rb.sp 0x10d0 16 24 ∗ ctx ∗ R))
    (by rw [← ptsToUninit_eq_uninitSlots rb.sp 0x10d0 16 24 (by decide)]; sep_cancel) ?_
  simp only [uninitSlots, Nat.reduceAdd, Carbon.sepConj_emp]; sym_steps 24
  refine exit_subslice (idx := 13) (start := start) (len := 0x0060) ?_
  refine Reaches.mono_pre (P' := (ctx ∗ regsOwn rb) ∗ zeroSlots rb.sp 0x10d0 16 (leBytes128 rb.simd.v1) 24 ∗ R)
    (by simp only [zeroSlots, Nat.reduceAdd, Carbon.sepConj_emp]; sep_cancel) ?_
  exact Reaches.bupd_left (bupd_frame_mid (zeroSlots_to_uninit rb.sp 0x10d0 16 _
    (leBytes128_length _) 24 (by decide))) (Reaches.mono_pre (by sep_cancel) hcont)

/-! ## 4. 16-Iteration NEON `deserialize_12` + Modulo-`3329` Loops -/

private theorem readSlice_nested_24 {ekSlice : List (BitVec 8)} {c sub len : Nat}
    (_hc : c < 16) (_hlen : ekSlice.length = 384) (hsub : sub + len ≤ 24) :
    Carbon.Pure.readSlice (Carbon.Pure.readSlice ekSlice (24 * c) 24) sub len =
      Carbon.Pure.readSlice ekSlice (24 * c + sub) len := by
  unfold Carbon.Pure.readSlice
  rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]

private theorem zeroExtend64_zeroExtend128 (w : BitVec 32) :
    (w.zeroExtend 64).zeroExtend 128 = w.zeroExtend 128 := by simp [BitVec.zeroExtend]

/-- Callee-saved GPR/SIMD, `sp`, and `x30` preservation across inner loop iterations. -/
@[expose] def LoopPreserved (rb0 rb1 : MachineRegs) : Prop :=
  CalleeSavedPreserved rb0 rb1 ∧ rb1.x30 = rb0.x30

private theorem loopPreserved_refl (rb : MachineRegs) : LoopPreserved rb rb := ⟨{}, rfl⟩

private theorem loopPreserved_trans {a b c : MachineRegs}
    (h1 : LoopPreserved a b) (h2 : LoopPreserved b c) : LoopPreserved a c :=
  ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

local macro "step_deser12_simd" : tactic =>
  `(tactic| (
    step_pure_vpk (evalPure_simdTbl16b _ 6#5 2#5 2#5 _); step_pure_vpk (evalPure_simdTbl16b _ 6#5 3#5 3#5 _)
    step_pure_vpk (evalPure_simdUshl8h _ 0#5 2#5 2#5 _); step_pure_vpk (evalPure_simdUshl8h _ 0#5 3#5 3#5 _)
    step_pure_vpk (evalPure_bic8h_0xf0_lsl8 _ 2#5 _); step_pure_vpk (evalPure_bic8h_0xf0_lsl8 _ 3#5 _)
    step_pure_vpk (evalPure_simdCmhs8h _ 1#5 2#5 4#5 _); step_pure_vpk (evalPure_simdCmhs8h _ 1#5 3#5 5#5 _)
    step_pure_vpk (evalPure_bic8h_0x0d_lsl8 _ 4#5 _); step_pure_vpk (evalPure_bic8h_0x0d_lsl8 _ 5#5 _)
    step_pure_vpk (evalPure_simdAdd8h _ 2#5 4#5 2#5 _); step_pure_vpk (evalPure_simdAdd8h _ 3#5 5#5 3#5 _)))

private theorem deserModQHalfVec_expand (w64 : BitVec 64) (w32 : BitVec 32) :
    simdAdd8h (simdCmhs8h (simdUshl8h (simdTbl16b
        (Arm64.setSimdLane (w64.zeroExtend 128) 32 2 (w32.zeroExtend 128)) cst3bc0Vec)
        (dup4x32 0xfffc0000#32) &&& dup8x16 0x0fff#16) (dup8x16 0x0d01#16) &&& dup8x16 0xf2ff#16)
      (simdUshl8h (simdTbl16b (Arm64.setSimdLane (w64.zeroExtend 128) 32 2 (w32.zeroExtend 128)) cst3bc0Vec)
        (dup4x32 0xfffc0000#32) &&& dup8x16 0x0fff#16) = deserModQHalfVec w64 w32 := rfl

local macro "close_deser_post" hc:ident hekLen:ident hdeser:ident hpchunk:ident hv6:ident : tactic =>
  `(tactic| (
    simp +zetaDelta only [$hv6:ident, zeroExtend64_zeroExtend128, $hpchunk:ident,
      readSlice_nested_24 $hc $hekLen (by decide : 0 + 8 ≤ 24),
      readSlice_nested_24 $hc $hekLen (by decide : 8 + 4 ≤ 24),
      readSlice_nested_24 $hc $hekLen (by decide : 12 + 8 ≤ 24),
      readSlice_nested_24 $hc $hekLen (by decide : 20 + 4 ≤ 24), Nat.add_zero]
    rw [deserModQHalfVec_expand, deserModQHalfVec_expand, ($hdeser).1, ($hdeser).2]; sep_frame))

local macro "prove_c16" hb:ident hx:ident c:ident : tactic =>
  `(tactic| (revert $hb; rw [$hx:term]; rcases $c:ident with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_ <;> first | (intro; omega) | decide))

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 65536 in
private theorem step_deser0_iter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {dqEk : Dfrac}
    {ekSlice : List (BitVec 8)} {c : Nat} {rb : MachineRegs} {ekBase outBase : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hc : c < 16) (hekLen : ekSlice.length = 384) (hx9 : rb.x9 = ekBase + BitVec.ofNat 64 (24 * c))
    (hx8 : rb.x8 = BitVec.ofNat 64 (32 * c)) (hx22 : rb.x22 = outBase)
    (hv0 : rb.simd.v0 = dup4x32 0xfffc0000#32) (hv1 : rb.simd.v1 = dup8x16 0x0d01#16) (hv6 : rb.simd.v6 = cst3bc0Vec)
    (hnext : c + 1 < 16 → ∀ rb1 : MachineRegs, LoopPreserved rb rb1 ∧ rb1.x9 = ekBase + BitVec.ofNat 64 (24 * (c + 1)) ∧
      rb1.x8 = BitVec.ofNat 64 (32 * (c + 1)) ∧ rb1.simd.v0 = dup4x32 0xfffc0000#32 ∧
      rb1.simd.v1 = dup8x16 0x0d01#16 ∧ rb1.simd.v6 = cst3bc0Vec →
      Reaches onExit (pl.atomAddr segDeser0.id + 0#64) (CodeAtomLoaded segDeser0 pl ∗ regsOwn rb1 ∗
        ptsTo (ekBase + BitVec.ofNat 64 (24 * c)) dqEk (Carbon.Pure.readSlice ekSlice (24 * c) 24) ∗
        ptsTo (outBase + BitVec.ofNat 64 (32 * c)) .full (polyChunk32 ekSlice c) ∗ R) post)
    (hdone : c = 15 → ∀ rb1 : MachineRegs, LoopPreserved rb rb1 ∧ rb1.simd.v6 = cst3bc0Vec →
      Reaches onExit (pl.atomAddr segDeser0.id + 0x0060#64) (CodeAtomLoaded segDeser0 pl ∗ regsOwn rb1 ∗
        ptsTo (ekBase + BitVec.ofNat 64 (24 * c)) dqEk (Carbon.Pure.readSlice ekSlice (24 * c) 24) ∗
        ptsTo (outBase + BitVec.ofNat 64 (32 * c)) .full (polyChunk32 ekSlice c) ∗ R) post) :
    Reaches onExit (pl.atomAddr segDeser0.id + 0#64) (CodeAtomLoaded segDeser0 pl ∗ regsOwn rb ∗
      ptsTo (ekBase + BitVec.ofNat 64 (24 * c)) dqEk (Carbon.Pure.readSlice ekSlice (24 * c) 24) ∗
      ptsToUninit (outBase + BitVec.ofNat 64 (32 * c)) 32 ∗ R) post := by
  have hch_len : (Carbon.Pure.readSlice ekSlice (24 * c) 24).length = 24 := Carbon.Pure.readSlice_length (by omega)
  have hx9_add : (ekBase + BitVec.ofNat 64 (24 * c)) + 24#64 = ekBase + BitVec.ofNat 64 (24 * (c + 1)) := by
    rw [BitVec.add_assoc, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_add, Nat.mul_succ]
  have hx8_add : BitVec.ofNat 64 (32 * c) + 32#64 = BitVec.ofNat 64 (32 * (c + 1)) := by
    rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add, Nat.mul_succ]
  have hdeser := deserModQ_chunk_eq_polyVec128 ekSlice c hc hekLen
  have hpchunk : polyChunk32 ekSlice c = leBytes128 (PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c, by omega⟩) ++
      leBytes128 (PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c + 1, by omega⟩) := by
    unfold polyChunk32; simp [Nat.mod_eq_of_lt (by omega : 2 * c < 32), Nat.mod_eq_of_lt (by omega : 2 * c + 1 < 32)]
  rw [← hx9, ← hx22, ← hx8]; sym_steps 10; step_deser12_simd; sym_steps 1; sym_branch hb
  · have hc_lt : c + 1 < 16 := by prove_c16 hb hx8 c
    apply bind_regs2; intro rb1 hrb1; refine Reaches.mono_pre ?_ (hnext hc_lt rb1 ⟨by subst hrb1; exact ⟨{}, rfl⟩,
      by subst hrb1; rw [hx9, hx9_add], by subst hrb1; rw [hx8, hx8_add],
      by subst hrb1; exact hv0, by subst hrb1; exact hv1, by subst hrb1; exact hv6⟩)
    simp only [hx9, hx22, hx8, hv0, hv1]; close_deser_post hc hekLen hdeser hpchunk hv6
  · have hc15 : c = 15 := by prove_c16 hb hx8 c
    apply bind_regs2; intro rb1 hrb1
    refine Reaches.mono_pre ?_ (hdone hc15 rb1 ⟨by subst hrb1; exact ⟨{}, rfl⟩, by subst hrb1; exact hv6⟩)
    simp only [hx9, hx22, hx8, hv0, hv1]; close_deser_post hc hekLen hdeser hpchunk hv6

set_option maxRecDepth 65536 in
theorem step_deser_loop0 {onExit : ProcessOutcome → Prop} {ctx R : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {dqEk : Dfrac} {ekSlice : List (BitVec 8)} {rb : MachineRegs} {ekBase outBase : BitVec 64} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded validatePkAtom pl) (hekLen : ekSlice.length = 384)
    (hek_va : ekBase.toNat + 384 ≤ 2 ^ 64) (hout_va : outBase.toNat + 512 ≤ 2 ^ 64)
    (hx9 : rb.x9 = ekBase) (hx8 : rb.x8 = 0#64) (hx22 : rb.x22 = outBase)
    (hv0 : rb.simd.v0 = dup4x32 0xfffc0000#32) (hv1 : rb.simd.v1 = dup8x16 0x0d01#16) (hv6 : rb.simd.v6 = cst3bc0Vec)
    (hcont : ∀ rb1 : MachineRegs, LoopPreserved rb rb1 → rb1.simd.v6 = cst3bc0Vec →
      Reaches onExit (pl.atomAddr validatePkAtom.id + 0x0238#64)
        (ctx ∗ regsOwn rb1 ∗ ptsTo ekBase dqEk ekSlice ∗ ptsTo outBase .full (polyModQBytes ekSlice) ∗ R) post) :
    Reaches onExit (pl.atomAddr validatePkAtom.id + 0x01d8#64)
      (ctx ∗ regsOwn rb ∗ ptsTo ekBase dqEk ekSlice ∗ ptsToUninit outBase 512 ∗ R) post := by
  refine enter_subslice_keep_ctx (idx := 14) (start := 0x01d8) (len := 0x0060)
    (bs := segDeser0.bytes) hcode (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  have hek_chunks := ptsTo_eq_sliceIdxChunks dqEk ekBase 24 ekSlice (by decide) hekLen hek_va
  have hout_chunks := ptsToUninit_eq_uninitIdxChunks outBase 32 (by decide)
  have hpoly_chunks := fullIdxChunks_eq_ptsTo .full outBase 32 (polyChunk32 ekSlice) (by decide) (fun _ _ => by simp [polyChunk32]) hout_va
  refine flip Reaches.mono_pre (run_loop16 (dqIn := dqEk) (F := ctx ∗ R)
    (Inv := fun c rc => LoopPreserved rb rc ∧ rc.x9 = ekBase + BitVec.ofNat 64 (24 * c) ∧
      rc.x8 = BitVec.ofNat 64 (32 * c) ∧ rc.simd.v0 = dup4x32 0xfffc0000#32 ∧ rc.simd.v1 = dup8x16 0x0d01#16 ∧ rc.simd.v6 = cst3bc0Vec)
    (Done := fun rb1 => LoopPreserved rb rb1 ∧ rb1.simd.v6 = cst3bc0Vec) ⟨loopPreserved_refl rb, by simpa using hx9, hx8, hv0, hv1, hv6⟩
    (fun c rc G hc ⟨hlp, hx9_c, hx8_c, hv0_c, hv1_c, hv6_c⟩ hnext hdone =>
      step_deser0_iter (dqEk := dqEk) hc hekLen hx9_c hx8_c (hlp.1.x22_eq.trans hx22) hv0_c hv1_c hv6_c
        (fun hlt rb1 ⟨hlp1, rest⟩ => hnext hlt rb1 ⟨loopPreserved_trans hlp hlp1, rest⟩)
        (fun hc15 rb1 ⟨hlp1, hv6_1⟩ => hdone hc15 rb1 ⟨loopPreserved_trans hlp hlp1, hv6_1⟩)) ?_) ?_
  · intro rb1 ⟨hlp1, hv6_1⟩; rw [← hek_chunks, hpoly_chunks]
    exact exit_subslice (idx := 14) (start := 0x01d8) (len := 0x0060) (Reaches.mono_pre (by sep_cancel) (hcont rb1 hlp1 hv6_1))
  · rw [show subAtom 14 segDeser0.bytes = segDeser0 from rfl, hek_chunks, show (512 : Nat) = 32 * 16 from rfl, hout_chunks]; sep_cancel

private theorem ptr_deser1_base (pkBase : BitVec 64) (c : Nat) :
    (pkBase + (BitVec.ofNat 64 (24 * c) - 0x180#64)) + 0x300#64 = (pkBase + 0x180#64) + BitVec.ofNat 64 (24 * c) := by
  have h1 : (BitVec.ofNat 64 (24 * c) - 0x180#64) + 0x300#64 = 0x180#64 + BitVec.ofNat 64 (24 * c) := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, show (-0x180#64 : BitVec 64) + 0x300#64 = 0x180#64 from rfl, BitVec.add_comm]
  rw [BitVec.add_assoc, h1, ← BitVec.add_assoc]

private theorem ptr_deser2_base (pkBase : BitVec 64) (c : Nat) :
    (pkBase + (BitVec.ofNat 64 (24 * c) - 0x180#64)) + 0x480#64 = (pkBase + 0x300#64) + BitVec.ofNat 64 (24 * c) := by
  have h1 : (BitVec.ofNat 64 (24 * c) - 0x180#64) + 0x480#64 = 0x300#64 + BitVec.ofNat 64 (24 * c) := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, show (-0x180#64 : BitVec 64) + 0x480#64 = 0x300#64 from rfl, BitVec.add_comm]
  rw [BitVec.add_assoc, h1, ← BitVec.add_assoc]

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 65536 in
private theorem step_deser_neg_iter {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {seg : Carbon.ObjLink.CodeAtom} {dqEk : Dfrac} {ekSlice : List (BitVec 8)}
    {c : Nat} {rb : MachineRegs} {pkBase ekOff outBase : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hseg : seg = segDeser1 ∧ ekOff = 0x180#64 ∨ seg = segDeser2 ∧ ekOff = 0x300#64)
    (hc : c < 16) (hekLen : ekSlice.length = 384) (hx10 : rb.x10 = pkBase)
    (hx9 : rb.x9 = BitVec.ofNat 64 (24 * c) - 0x180#64)
    (hx8 : rb.x8 = outBase + 0x10#64 + BitVec.ofNat 64 (32 * c))
    (hv0 : rb.simd.v0 = dup4x32 0xfffc0000#32) (hv1 : rb.simd.v1 = dup8x16 0x0d01#16) (hv6 : rb.simd.v6 = cst3bc0Vec)
    (hnext : c + 1 < 16 → ∀ rb1 : MachineRegs, LoopPreserved rb rb1 ∧ rb1.x10 = pkBase ∧
      rb1.x9 = BitVec.ofNat 64 (24 * (c + 1)) - 0x180#64 ∧ rb1.x8 = outBase + 0x10#64 + BitVec.ofNat 64 (32 * (c + 1)) ∧
      rb1.simd.v0 = dup4x32 0xfffc0000#32 ∧ rb1.simd.v1 = dup8x16 0x0d01#16 ∧ rb1.simd.v6 = cst3bc0Vec →
      Reaches onExit (pl.atomAddr seg.id + 0#64) (CodeAtomLoaded seg pl ∗ regsOwn rb1 ∗
        ptsTo ((pkBase + ekOff) + BitVec.ofNat 64 (24 * c)) dqEk (Carbon.Pure.readSlice ekSlice (24 * c) 24) ∗
        ptsTo (outBase + BitVec.ofNat 64 (32 * c)) .full (polyChunk32 ekSlice c) ∗ R) post)
    (hdone : c = 15 → ∀ rb1 : MachineRegs, LoopPreserved rb rb1 ∧ rb1.simd.v6 = cst3bc0Vec →
      Reaches onExit (pl.atomAddr seg.id + 0x0060#64) (CodeAtomLoaded seg pl ∗ regsOwn rb1 ∗
        ptsTo ((pkBase + ekOff) + BitVec.ofNat 64 (24 * c)) dqEk (Carbon.Pure.readSlice ekSlice (24 * c) 24) ∗
        ptsTo (outBase + BitVec.ofNat 64 (32 * c)) .full (polyChunk32 ekSlice c) ∗ R) post) :
    Reaches onExit (pl.atomAddr seg.id + 0#64) (CodeAtomLoaded seg pl ∗ regsOwn rb ∗
      ptsTo ((pkBase + ekOff) + BitVec.ofNat 64 (24 * c)) dqEk (Carbon.Pure.readSlice ekSlice (24 * c) 24) ∗
      ptsToUninit (outBase + BitVec.ofNat 64 (32 * c)) 32 ∗ R) post := by
  have hch_len : (Carbon.Pure.readSlice ekSlice (24 * c) 24).length = 24 := Carbon.Pure.readSlice_length (by omega)
  have hx9_add : (BitVec.ofNat 64 (24 * c) - 0x180#64) + 0x18#64 = BitVec.ofNat 64 (24 * (c + 1)) - 0x180#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-0x180#64) 0x18#64, ← BitVec.add_assoc,
        show (0x18#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_add, Nat.mul_succ, ← BitVec.sub_eq_add_neg]
  have hx8_sub : (outBase + 0x10#64 + BitVec.ofNat 64 (32 * c)) - 0x10#64 = outBase + BitVec.ofNat 64 (32 * c) := by
    rw [BitVec.add_assoc, BitVec.add_comm 0x10#64, ← BitVec.add_assoc, BitVec.add_sub_cancel]
  have hx8_add : (outBase + 0x10#64 + BitVec.ofNat 64 (32 * c)) + 0x20#64 = outBase + 0x10#64 + BitVec.ofNat 64 (32 * (c + 1)) := by
    rw [BitVec.add_assoc (outBase + 0x10#64), show (0x20#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add, Nat.mul_succ]
  have hdeser := deserModQ_chunk_eq_polyVec128 ekSlice c hc hekLen
  have hpchunk : polyChunk32 ekSlice c = leBytes128 (PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c, by omega⟩) ++
      leBytes128 (PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c + 1, by omega⟩) := by
    unfold polyChunk32; simp [Nat.mod_eq_of_lt (by omega : 2 * c < 32), Nat.mod_eq_of_lt (by omega : 2 * c + 1 < 32)]
  rcases hseg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [← ptr_deser1_base pkBase c, ← hx8_sub, ← hx10, ← hx9, ← hx8]
    sym_steps 9; step_deser12_simd; sym_steps 2; sym_branch hb
    · have hc_lt : c + 1 < 16 := by prove_c16 hb hx9 c
      apply bind_regs2; intro rb1 hrb1
      refine Reaches.mono_pre ?_ (hnext hc_lt rb1 ⟨by subst hrb1; exact ⟨{}, rfl⟩,
        by subst hrb1; exact hx10, by subst hrb1; rw [hx9, hx9_add], by subst hrb1; rw [hx8, hx8_add],
        by subst hrb1; exact hv0, by subst hrb1; exact hv1, by subst hrb1; exact hv6⟩)
      simp only [hx10, hx9, hx8, hx8_sub, ptr_deser1_base pkBase c, hv0, hv1]; close_deser_post hc hekLen hdeser hpchunk hv6
    · have hc15 : c = 15 := by prove_c16 hb hx9 c
      apply bind_regs2; intro rb1 hrb1
      refine Reaches.mono_pre ?_ (hdone hc15 rb1 ⟨by subst hrb1; exact ⟨{}, rfl⟩, by subst hrb1; exact hv6⟩)
      simp only [hx10, hx9, hx8, hx8_sub, ptr_deser1_base pkBase c, hv0, hv1]; close_deser_post hc hekLen hdeser hpchunk hv6
  · rw [← ptr_deser2_base pkBase c, ← hx8_sub, ← hx10, ← hx9, ← hx8]
    sym_steps 9; step_deser12_simd; sym_steps 2; sym_branch hb
    · have hc_lt : c + 1 < 16 := by prove_c16 hb hx9 c
      apply bind_regs2; intro rb1 hrb1
      refine Reaches.mono_pre ?_ (hnext hc_lt rb1 ⟨by subst hrb1; exact ⟨{}, rfl⟩,
        by subst hrb1; exact hx10, by subst hrb1; rw [hx9, hx9_add], by subst hrb1; rw [hx8, hx8_add],
        by subst hrb1; exact hv0, by subst hrb1; exact hv1, by subst hrb1; exact hv6⟩)
      simp only [hx10, hx9, hx8, hx8_sub, ptr_deser2_base pkBase c, hv0, hv1]; close_deser_post hc hekLen hdeser hpchunk hv6
    · have hc15 : c = 15 := by prove_c16 hb hx9 c
      apply bind_regs2; intro rb1 hrb1
      refine Reaches.mono_pre ?_ (hdone hc15 rb1 ⟨by subst hrb1; exact ⟨{}, rfl⟩, by subst hrb1; exact hv6⟩)
      simp only [hx10, hx9, hx8, hx8_sub, ptr_deser2_base pkBase c, hv0, hv1]; close_deser_post hc hekLen hdeser hpchunk hv6

set_option maxRecDepth 65536 in
theorem step_deser_neg_loop {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {idx start : Nat} {seg : Carbon.ObjLink.CodeAtom} {dqEk : Dfrac} {ekSlice : List (BitVec 8)}
    {rb : MachineRegs} {pkBase ekOff outBase : BitVec 64} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded validatePkAtom pl)
    (hseg : seg = segDeser1 ∧ ekOff = 0x180#64 ∨ seg = segDeser2 ∧ ekOff = 0x300#64)
    (hsub : seg = subAtom idx seg.bytes := by rfl)
    (hbs : seg.bytes = (validatePkAtom.bytes.drop start).take 0x0060 := by decide)
    (hstart4 : start % 4 = 0 := by decide) (hbnd : start + 0x0060 ≤ validatePkAtom.bytes.length := by decide)
    (hrel : validatePkAtom.relocs.all
      (fun r => decide (r.offset < start ∨ start + 0x0060 ≤ r.offset)) = true := by decide)
    (hekLen : ekSlice.length = 384)
    (hek_va : (pkBase + ekOff).toNat + 384 ≤ 2 ^ 64) (hout_va : outBase.toNat + 512 ≤ 2 ^ 64)
    (hx10 : rb.x10 = pkBase) (hx9 : rb.x9 = -0x180#64) (hx8 : rb.x8 = outBase + 0x10#64)
    (hv0 : rb.simd.v0 = dup4x32 0xfffc0000#32)
    (hv1 : rb.simd.v1 = dup8x16 0x0d01#16) (hv6 : rb.simd.v6 = cst3bc0Vec)
    (hcont : ∀ rb1 : MachineRegs, LoopPreserved rb rb1 → rb1.simd.v6 = cst3bc0Vec →
      Reaches onExit (pl.atomAddr validatePkAtom.id + BitVec.ofNat 64 (start + 0x0060))
        (ctx ∗ regsOwn rb1 ∗ ptsTo (pkBase + ekOff) dqEk ekSlice ∗
          ptsTo outBase .full (polyModQBytes ekSlice) ∗ R) post) :
    Reaches onExit (pl.atomAddr validatePkAtom.id + BitVec.ofNat 64 start)
      (ctx ∗ regsOwn rb ∗ ptsTo (pkBase + ekOff) dqEk ekSlice ∗
        ptsToUninit outBase 512 ∗ R) post := by
  refine enter_subslice_keep_ctx (idx := idx) (start := start) (len := 0x0060)
    (bs := seg.bytes) hcode hbs (by decide) hstart4 hbnd hrel ?_
  rw [← hsub]
  have hek_chunks := ptsTo_eq_sliceIdxChunks dqEk (pkBase + ekOff) 24 ekSlice (by decide) hekLen hek_va
  have hout_chunks := ptsToUninit_eq_uninitIdxChunks outBase 32 (by decide)
  have hpoly_chunks := fullIdxChunks_eq_ptsTo .full outBase 32 (polyChunk32 ekSlice) (by decide)
    (fun _ _ => by simp [polyChunk32]) hout_va
  refine flip Reaches.mono_pre (run_loop16 (dqIn := dqEk) (F := ctx ∗ R)
    (Inv := fun c rc => LoopPreserved rb rc ∧ rc.x10 = pkBase ∧
      rc.x9 = BitVec.ofNat 64 (24 * c) - 0x180#64 ∧
      rc.x8 = outBase + 0x10#64 + BitVec.ofNat 64 (32 * c) ∧
      rc.simd.v0 = dup4x32 0xfffc0000#32 ∧ rc.simd.v1 = dup8x16 0x0d01#16 ∧ rc.simd.v6 = cst3bc0Vec)
    (Done := fun rb1 => LoopPreserved rb rb1 ∧ rb1.simd.v6 = cst3bc0Vec)
    ⟨loopPreserved_refl rb, hx10, by simpa using hx9, by simpa using hx8, hv0, hv1, hv6⟩
    (fun c rc G hc ⟨hlp, hx10_c, hx9_c, hx8_c, hv0_c, hv1_c, hv6_c⟩ hnext hdone =>
      step_deser_neg_iter (dqEk := dqEk) hseg hc hekLen hx10_c hx9_c hx8_c hv0_c hv1_c hv6_c
        (fun hlt rb1 ⟨hlp1, rest⟩ => hnext hlt rb1 ⟨loopPreserved_trans hlp hlp1, rest⟩)
        (fun hc15 rb1 ⟨hlp1, hv6_1⟩ => hdone hc15 rb1 ⟨loopPreserved_trans hlp hlp1, hv6_1⟩)) ?_) ?_
  · intro rb1 ⟨hlp1, hv6_1⟩; rw [← hek_chunks, hpoly_chunks, hsub]
    exact exit_subslice (idx := idx) (start := start) (len := 0x0060)
      (Reaches.mono_pre (by sep_cancel) (hcont rb1 hlp1 hv6_1))
  · rw [hek_chunks, show (512 : Nat) = 32 * 16 from rfl, hout_chunks]; sep_cancel

/-! ## 5. 16-Iteration NEON `serialize_12` Loops -/

private theorem zext128_truncate16 (x : BitVec 16) : (x.zeroExtend 128).truncate 16 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, hk]

private theorem split_uninit24_ser12 (dst : BitVec 64) :
    ptsToUninit dst 24 = (ptsToUninit dst 4 ∗ ptsToUninit (dst + 4#64) 2 ∗ ptsToUninit (dst + 6#64) 4 ∗
      ptsToUninit (dst + 10#64) 2 ∗ ptsToUninit (dst + 12#64) 4 ∗ ptsToUninit (dst + 16#64) 2 ∗
      ptsToUninit (dst + 18#64) 4 ∗ ptsToUninit (dst + 22#64) 2) := by
  rw [show (24 : Nat) = 4 + (2 + (4 + (2 + (4 + (2 + (4 + 2)))))) from rfl]
  repeat rw [ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc]; rfl

private theorem merge_ptsTo24_ser12 (dst : BitVec 64)
    (w0 w6 w12 w18 : BitVec 32) (h4 h10 h16 h22 : BitVec 16) :
    (ptsTo dst .full (leBytes32 w0) ∗ ptsTo (dst + 4#64) .full (leBytes16 h4) ∗
     ptsTo (dst + 6#64) .full (leBytes32 w6) ∗ ptsTo (dst + 10#64) .full (leBytes16 h10) ∗
     ptsTo (dst + 12#64) .full (leBytes32 w12) ∗ ptsTo (dst + 16#64) .full (leBytes16 h16) ∗
     ptsTo (dst + 18#64) .full (leBytes32 w18) ∗ ptsTo (dst + 22#64) .full (leBytes16 h22)) =
    ptsTo dst .full
      (leBytes32 w0 ++ leBytes16 h4 ++ leBytes32 w6 ++ leBytes16 h10 ++
       leBytes32 w12 ++ leBytes16 h16 ++ leBytes32 w18 ++ leBytes16 h22) := by
  have hl32 : ∀ w : BitVec 32, (leBytes32 w).length = 4 := fun _ => rfl
  have hl16 : ∀ h : BitVec 16, (leBytes16 h).length = 2 := fun _ => rfl
  simp only [List.append_assoc]; repeat rw [ptsTo_append (by simp [hl32, hl16])]
  simp only [hl32, hl16, BitVec.add_assoc]; rfl

private theorem ser12VecPipe_of_parts (v q0 s p : BitVec 128)
    (hq0 : dup8x16 0x0d01#16 = q0) (hs : simdAdd8h (simdCmltZero8h v &&& q0) v = s)
    (hp : simdSli4s (simdTrn1_8h s s) (simdTrn2_8h s s) 12 = p) :
    simdSli2d (simdTrn1_4s p p) (simdTrn2_4s p p) 24 = ser12VecPipe v := by
  cases hq0; cases hs; cases hp; rfl

local macro "step_ser12_pipe" a0:ident b0:ident : tactic =>
  `(tactic| (
    generalize hq0 : dup8x16 0x0d01#16 = q0
    step_pure_vpk (evalPure_simdCmltZero8h _ 1#5 3#5 _); step_pure_vpk (evalPure_simdCmltZero8h _ 2#5 4#5 _)
    step_pure_vpk (evalPure_simdAnd16b _ 0#5 3#5 3#5 _); step_pure_vpk (evalPure_simdAnd16b _ 0#5 4#5 4#5 _)
    step_pure_vpk (evalPure_simdAdd8h _ 1#5 3#5 1#5 _); step_pure_vpk (evalPure_simdAdd8h _ 2#5 4#5 2#5 _)
    generalize hs1 : simdAdd8h (simdCmltZero8h $a0 &&& q0) $a0 = s1
    generalize hs2 : simdAdd8h (simdCmltZero8h $b0 &&& q0) $b0 = s2
    step_pure_vpk (evalPure_simdTrn1_8h _ 1#5 1#5 3#5 _); step_pure_vpk (evalPure_simdTrn2_8h _ 1#5 1#5 1#5 _)
    step_pure_vpk (evalPure_simdTrn1_8h _ 2#5 2#5 4#5 _); step_pure_vpk (evalPure_simdTrn2_8h _ 2#5 2#5 2#5 _)
    step_pure_vpk (evalPure_simdSli4s_12 _ 1#5 3#5 _); step_pure_vpk (evalPure_simdSli4s_12 _ 2#5 4#5 _)
    generalize hp1 : simdSli4s (simdTrn1_8h s1 s1) (simdTrn2_8h s1 s1) 12 = p1
    generalize hp2 : simdSli4s (simdTrn1_8h s2 s2) (simdTrn2_8h s2 s2) 12 = p2
    step_pure_vpk (evalPure_simdTrn1_4s _ 3#5 3#5 1#5 _); step_pure_vpk (evalPure_simdTrn2_4s _ 3#5 3#5 2#5 _)
    step_pure_vpk (evalPure_simdTrn1_4s _ 4#5 4#5 3#5 _); step_pure_vpk (evalPure_simdTrn2_4s _ 4#5 4#5 4#5 _)
    step_pure_vpk (evalPure_simdSli2d_24 _ 2#5 1#5 _); step_pure_vpk (evalPure_simdSli2d_24 _ 4#5 3#5 _)
    have hm1 := ser12VecPipe_of_parts $a0 q0 s1 p1 hq0 hs1 hp1
    have hm2 := ser12VecPipe_of_parts $b0 q0 s2 p2 hq0 hs2 hp2
    rw [hm1, hm2]; generalize hr1 : ser12VecPipe $a0 = r1; generalize hr2 : ser12VecPipe $b0 = r2
    step_pure_vpk (evalPure_simdExt16b_8 _ 1#5 1#5 2#5 _); step_pure_vpk (evalPure_dupScalar_h2 _ 1#5 4#5 _)
    sym_steps 1; step_pure_vpk (evalPure_simdExt16b_8 _ 3#5 3#5 5#5 _)
    step_pure_vpk (evalPure_dupScalar_h2 _ 3#5 1#5 _); sym_steps 1
    step_pure_vpk (evalPure_dupScalar_h2 _ 2#5 3#5 _); sym_steps 1
    step_pure_vpk (evalPure_dupScalar_h2 _ 5#5 2#5 _); sym_steps 5
    subst hr1 hr2 hq0; simp only [zext128_truncate16]))

private theorem ptr_ser_sub (inBase : BitVec 64) (c : Nat) :
    (inBase + 0x10#64 + BitVec.ofNat 64 (32 * c)) - 0x10#64 = inBase + BitVec.ofNat 64 (32 * c) := by
  rw [BitVec.add_assoc, BitVec.add_comm 0x10#64, ← BitVec.add_assoc, BitVec.add_sub_cancel]

private theorem ptr_ser_add9 (inBase : BitVec 64) (c : Nat) :
    (inBase + 0x10#64 + BitVec.ofNat 64 (32 * c)) + 0x20#64 = inBase + 0x10#64 + BitVec.ofNat 64 (32 * (c + 1)) := by
  rw [BitVec.add_assoc (inBase + 0x10#64), show (0x20#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add, Nat.mul_succ]

private theorem ptr_ser_add8 (c : Nat) : BitVec.ofNat 64 (24 * c) + 0x18#64 = BitVec.ofNat 64 (24 * (c + 1)) := by
  rw [show (0x18#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_add, Nat.mul_succ]

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 65536 in
private theorem step_ser0_iter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {dqIn : Dfrac}
    {ekSlice : List (BitVec 8)} {c : Nat} {rb : MachineRegs} {inBase outBase : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hc : c < 16) (hekLen : ekSlice.length = 384) (hx10 : rb.x10 = outBase)
    (hx8 : rb.x8 = BitVec.ofNat 64 (24 * c)) (hx9 : rb.x9 = inBase + 0x10#64 + BitVec.ofNat 64 (32 * c)) (hv0 : rb.simd.v0 = dup8x16 0x0d01#16)
    (hnext : c + 1 < 16 → ∀ rb1 : MachineRegs, LoopPreserved rb rb1 ∧ rb1.x10 = outBase ∧
      rb1.x8 = BitVec.ofNat 64 (24 * (c + 1)) ∧ rb1.x9 = inBase + 0x10#64 + BitVec.ofNat 64 (32 * (c + 1)) ∧ rb1.simd.v0 = dup8x16 0x0d01#16 →
      Reaches onExit (pl.atomAddr segSer0.id + 0#64) (CodeAtomLoaded segSer0 pl ∗ regsOwn rb1 ∗
        ptsTo (inBase + BitVec.ofNat 64 (32 * c)) dqIn (polyChunk32 ekSlice c) ∗
        ptsTo (outBase + BitVec.ofNat 64 (24 * c)) .full (Carbon.Pure.readSlice (byteEncode 12 (reducePolyModQ ekSlice)) (24 * c) 24) ∗ R) post)
    (hdone : c = 15 → ∀ rb1 : MachineRegs, LoopPreserved rb rb1 →
      Reaches onExit (pl.atomAddr segSer0.id + 0x0098#64) (CodeAtomLoaded segSer0 pl ∗ regsOwn rb1 ∗
        ptsTo (inBase + BitVec.ofNat 64 (32 * c)) dqIn (polyChunk32 ekSlice c) ∗
        ptsTo (outBase + BitVec.ofNat 64 (24 * c)) .full (Carbon.Pure.readSlice (byteEncode 12 (reducePolyModQ ekSlice)) (24 * c) 24) ∗ R) post) :
    Reaches onExit (pl.atomAddr segSer0.id + 0#64) (CodeAtomLoaded segSer0 pl ∗ regsOwn rb ∗
      ptsTo (inBase + BitVec.ofNat 64 (32 * c)) dqIn (polyChunk32 ekSlice c) ∗ ptsToUninit (outBase + BitVec.ofNat 64 (24 * c)) 24 ∗ R) post := by
  set a0 := PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c, by omega⟩; set b0 := PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c + 1, by omega⟩
  have hpchunk : polyChunk32 ekSlice c = leBytes128 a0 ++ leBytes128 b0 := by
    unfold polyChunk32; simp [a0, b0, Nat.mod_eq_of_lt (by omega : 2 * c < 32), Nat.mod_eq_of_lt (by omega : 2 * c + 1 < 32)]
  rw [hpchunk, split_uninit24_ser12 (outBase + BitVec.ofNat 64 (24 * c)), ← ptr_ser_sub inBase c, ← hx9, ← hx8, ← hx10]
  generalize ha_g : a0 = a, hb_g : b0 = b
  sym_steps 5; rw [hv0]; step_ser12_pipe a b; sym_branch hb
  · have hc_lt : c + 1 < 16 := by prove_c16 hb hx8 c
    have hser := ser12StoreBytes_eq_slice ekSlice c hc hekLen
    apply bind_regs2; intro rb1 hrb1; refine Reaches.mono_pre ?_ (hnext hc_lt rb1 ⟨by subst hrb1; exact ⟨{}, rfl⟩,
      by subst hrb1; exact hx10, by subst hrb1; rw [hx8, ptr_ser_add8], by subst hrb1; rw [hx9, ptr_ser_add9], by subst hrb1; rfl⟩)
    subst ha_g hb_g; rw [← hpchunk, ← hser, ← merge_ptsTo24_ser12]; simp only [hx10, hx8, hx9, ptr_ser_sub]; sep_frame
  · have hc15 : c = 15 := by prove_c16 hb hx8 c
    have hser := ser12StoreBytes_eq_slice ekSlice c hc hekLen
    apply bind_regs2; intro rb1 hrb1; refine Reaches.mono_pre ?_ (hdone hc15 rb1 (by subst hrb1; exact ⟨{}, rfl⟩))
    subst ha_g hb_g; rw [← hpchunk, ← hser, ← merge_ptsTo24_ser12]; simp only [hx10, hx8, hx9, ptr_ser_sub]; sep_frame

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 65536 in
private theorem step_ser12_iter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {dqIn : Dfrac}
    {ekSlice : List (BitVec 8)} {c : Nat} {rb : MachineRegs} {inBase outBase : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hc : c < 16) (hekLen : ekSlice.length = 384) (hx21 : rb.x21 = outBase)
    (hx8 : rb.x8 = BitVec.ofNat 64 (24 * c)) (hx9 : rb.x9 = inBase + 0x10#64 + BitVec.ofNat 64 (32 * c)) (hv0 : rb.simd.v0 = dup8x16 0x0d01#16)
    (hnext : c + 1 < 16 → ∀ rb1 : MachineRegs, LoopPreserved rb rb1 ∧ rb1.x21 = outBase ∧
      rb1.x8 = BitVec.ofNat 64 (24 * (c + 1)) ∧ rb1.x9 = inBase + 0x10#64 + BitVec.ofNat 64 (32 * (c + 1)) ∧ rb1.simd.v0 = dup8x16 0x0d01#16 →
      Reaches onExit (pl.atomAddr segSer12.id + 0#64) (CodeAtomLoaded segSer12 pl ∗ regsOwn rb1 ∗
        ptsTo (inBase + BitVec.ofNat 64 (32 * c)) dqIn (polyChunk32 ekSlice c) ∗
        ptsTo (outBase + BitVec.ofNat 64 (24 * c)) .full (Carbon.Pure.readSlice (byteEncode 12 (reducePolyModQ ekSlice)) (24 * c) 24) ∗ R) post)
    (hdone : c = 15 → ∀ rb1 : MachineRegs, LoopPreserved rb rb1 →
      Reaches onExit (pl.atomAddr segSer12.id + 0x0098#64) (CodeAtomLoaded segSer12 pl ∗ regsOwn rb1 ∗
        ptsTo (inBase + BitVec.ofNat 64 (32 * c)) dqIn (polyChunk32 ekSlice c) ∗
        ptsTo (outBase + BitVec.ofNat 64 (24 * c)) .full (Carbon.Pure.readSlice (byteEncode 12 (reducePolyModQ ekSlice)) (24 * c) 24) ∗ R) post) :
    Reaches onExit (pl.atomAddr segSer12.id + 0#64) (CodeAtomLoaded segSer12 pl ∗ regsOwn rb ∗
      ptsTo (inBase + BitVec.ofNat 64 (32 * c)) dqIn (polyChunk32 ekSlice c) ∗ ptsToUninit (outBase + BitVec.ofNat 64 (24 * c)) 24 ∗ R) post := by
  set a0 := PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c, by omega⟩; set b0 := PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c + 1, by omega⟩
  have hpchunk : polyChunk32 ekSlice c = leBytes128 a0 ++ leBytes128 b0 := by
    unfold polyChunk32; simp [a0, b0, Nat.mod_eq_of_lt (by omega : 2 * c < 32), Nat.mod_eq_of_lt (by omega : 2 * c + 1 < 32)]
  rw [hpchunk, split_uninit24_ser12 (outBase + BitVec.ofNat 64 (24 * c)), ← ptr_ser_sub inBase c, ← hx9, ← hx8, ← hx21]
  generalize ha_g : a0 = a, hb_g : b0 = b
  sym_steps 5; rw [hv0]; step_ser12_pipe a b; sym_branch hb
  · have hc_lt : c + 1 < 16 := by prove_c16 hb hx8 c
    have hser := ser12StoreBytes_eq_slice ekSlice c hc hekLen
    apply bind_regs2; intro rb1 hrb1; refine Reaches.mono_pre ?_ (hnext hc_lt rb1 ⟨by subst hrb1; exact ⟨{}, rfl⟩,
      by subst hrb1; exact hx21, by subst hrb1; rw [hx8, ptr_ser_add8], by subst hrb1; rw [hx9, ptr_ser_add9], by subst hrb1; rfl⟩)
    subst ha_g hb_g; rw [← hpchunk, ← hser, ← merge_ptsTo24_ser12]; simp only [hx21, hx8, hx9, ptr_ser_sub]; sep_frame
  · have hc15 : c = 15 := by prove_c16 hb hx8 c
    have hser := ser12StoreBytes_eq_slice ekSlice c hc hekLen
    apply bind_regs2; intro rb1 hrb1; refine Reaches.mono_pre ?_ (hdone hc15 rb1 (by subst hrb1; exact ⟨{}, rfl⟩))
    subst ha_g hb_g; rw [← hpchunk, ← hser, ← merge_ptsTo24_ser12]; simp only [hx21, hx8, hx9, ptr_ser_sub]; sep_frame

set_option maxRecDepth 65536 in
theorem step_ser_loop {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {idx start : Nat} {seg : Carbon.ObjLink.CodeAtom} {dqIn : Dfrac} {ekSlice : List (BitVec 8)}
    {rb : MachineRegs} {inBase outBase : BitVec 64} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded validatePkAtom pl)
    (hseg : seg = segSer0 ∧ rb.x10 = outBase ∨ seg = segSer12 ∧ rb.x21 = outBase)
    (hsub : seg = subAtom idx seg.bytes := by rfl)
    (hbs : seg.bytes = (validatePkAtom.bytes.drop start).take 0x0098 := by decide)
    (hstart4 : start % 4 = 0 := by decide) (hbnd : start + 0x0098 ≤ validatePkAtom.bytes.length := by decide)
    (hrel : validatePkAtom.relocs.all (fun r => decide (r.offset < start ∨ start + 0x0098 ≤ r.offset)) = true := by decide)
    (hekLen : ekSlice.length = 384) (hin_va : inBase.toNat + 512 ≤ 2 ^ 64) (hout_va : outBase.toNat + 384 ≤ 2 ^ 64)
    (hx8 : rb.x8 = 0#64) (hx9 : rb.x9 = inBase + 0x10#64) (hv0 : rb.simd.v0 = dup8x16 0x0d01#16)
    (hcont : ∀ rb1 : MachineRegs, LoopPreserved rb rb1 →
      Reaches onExit (pl.atomAddr validatePkAtom.id + BitVec.ofNat 64 (start + 0x0098))
        (ctx ∗ regsOwn rb1 ∗ ptsTo inBase dqIn (polyModQBytes ekSlice) ∗
          ptsTo outBase .full (byteEncode 12 (reducePolyModQ ekSlice)) ∗ R) post) :
    Reaches onExit (pl.atomAddr validatePkAtom.id + BitVec.ofNat 64 start)
      (ctx ∗ regsOwn rb ∗ ptsTo inBase dqIn (polyModQBytes ekSlice) ∗ ptsToUninit outBase 384 ∗ R) post := by
  refine enter_subslice_keep_ctx (idx := idx) (start := start) (len := 0x0098)
    (bs := seg.bytes) hcode hbs (by decide) hstart4 hbnd hrel ?_
  rw [← hsub]
  have hin_chunks := (fullIdxChunks_eq_ptsTo dqIn inBase 32 (polyChunk32 ekSlice) (by decide)
    (fun _ _ => by simp [polyChunk32]) hin_va).symm
  have hout_chunks := ptsToUninit_eq_uninitIdxChunks outBase 24 (by decide)
  have hser_chunks := ptsTo_eq_sliceIdxChunks .full outBase 24 (byteEncode 12 (reducePolyModQ ekSlice))
    (by decide) (by simp) hout_va
  rcases hseg with ⟨rfl, hx10⟩ | ⟨rfl, hx21⟩
  · refine flip Reaches.mono_pre (run_loop16 (dqIn := dqIn) (F := ctx ∗ R)
      (Inv := fun c rc => LoopPreserved rb rc ∧ rc.x10 = outBase ∧
        rc.x8 = BitVec.ofNat 64 (24 * c) ∧ rc.x9 = inBase + 0x10#64 + BitVec.ofNat 64 (32 * c) ∧ rc.simd.v0 = dup8x16 0x0d01#16)
      (Done := fun rb1 => LoopPreserved rb rb1) ⟨loopPreserved_refl rb, hx10, hx8, by simpa using hx9, hv0⟩
      (fun c rc G hc ⟨hlp, hx10_c, hx8_c, hx9_c, hv0_c⟩ hnext hdone =>
        step_ser0_iter (dqIn := dqIn) hc hekLen hx10_c hx8_c hx9_c hv0_c
          (fun hlt rb1 ⟨hlp1, rest⟩ => hnext hlt rb1 ⟨loopPreserved_trans hlp hlp1, rest⟩)
          (fun hc15 rb1 hlp1 => hdone hc15 rb1 (loopPreserved_trans hlp hlp1))) ?_) ?_
    · intro rb1 hlp1; rw [← hin_chunks, ← hser_chunks, hsub]
      exact exit_subslice (idx := idx) (start := start) (len := 0x0098) (Reaches.mono_pre (by sep_cancel) (hcont rb1 hlp1))
    · dsimp only [polyModQBytes]; rw [hin_chunks, show (384 : Nat) = 24 * 16 from rfl, hout_chunks]; sep_cancel
  · refine flip Reaches.mono_pre (run_loop16 (dqIn := dqIn) (F := ctx ∗ R)
      (Inv := fun c rc => LoopPreserved rb rc ∧ rc.x21 = outBase ∧
        rc.x8 = BitVec.ofNat 64 (24 * c) ∧ rc.x9 = inBase + 0x10#64 + BitVec.ofNat 64 (32 * c) ∧ rc.simd.v0 = dup8x16 0x0d01#16)
      (Done := fun rb1 => LoopPreserved rb rb1) ⟨loopPreserved_refl rb, hx21, hx8, by simpa using hx9, hv0⟩
      (fun c rc G hc ⟨hlp, hx21_c, hx8_c, hx9_c, hv0_c⟩ hnext hdone =>
        step_ser12_iter (dqIn := dqIn) hc hekLen hx21_c hx8_c hx9_c hv0_c
          (fun hlt rb1 ⟨hlp1, rest⟩ => hnext hlt rb1 ⟨loopPreserved_trans hlp hlp1, rest⟩)
          (fun hc15 rb1 hlp1 => hdone hc15 rb1 (loopPreserved_trans hlp hlp1))) ?_) ?_
    · intro rb1 hlp1; rw [← hin_chunks, ← hser_chunks, hsub]
      exact exit_subslice (idx := idx) (start := start) (len := 0x0098) (Reaches.mono_pre (by sep_cancel) (hcont rb1 hlp1))
    · dsimp only [polyModQBytes]; rw [hin_chunks, show (384 : Nat) = 24 * 16 from rfl, hout_chunks]; sep_cancel

end LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkLoops
