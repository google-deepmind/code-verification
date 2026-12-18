/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttB -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttV -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DotBase -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep
meta import Lean
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper

/-!
# 3-Way NTT Dot Product for P6_ReencV `[0xbc84 .. 0xc17c]` (`Decaps768ReencVDot`)

Proves `step_reencV_dot` (`0xbdcc` outer 3-iteration + 16-iteration `ntt_multiply` loop) on a
compact `944`-byte relocation-free `subAtom` via `Decaps768DotBase` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencVDot

open Arm64 (leBytes16 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp Entails MachineRegs Reaches emp subPState regsOwn ptsTo ptsToUninit)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (Poly16 neonPolyNttMul16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (zetaTableAt)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (simdAdd8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (polyAdd16)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  decapsulateNeonAtom zetasAtom Decaps768LoadedCtx Decaps768RodataCtx
  reaches_with_subCtx reaches_forget_ptsTo vec32ToBytes poly16ToBytes vec16PairsFrom
  ptsTo_vec32ToBytes_eq_pairs32 uninitSlots ptsToUninit_eq_uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc (decapsNeon_len with_decaps_subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttB (poly5160Slots ptsTo_of_poly5160Slots)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttV (invNttScratch7)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure (
  hwNttMulOut0 hwNttMulOut1 zeroPoly16 polyVec128_zeroPoly16 simdAdd8h_comm_polyVec128
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DotBase (
  accStack13 bind_regs_after_ctx bind_regs_after_code2 drop_discarded4
  zetaTableAt_zext32_ne_0x8000 trunc16_zext64_16 neg32_zext64_trunc16' hwNttZetaVec_fold
  mono_first hwNttMulOut0_eq_mod hwNttMulOut1_eq_mod
  vec16PairsFrom_succ vec16PairsFrom_append1 vec16PairsFrom_split_at
  vec16Pairs_to_vec32Slots vec32Slots_to_poly16 bne_0x200_true_of_lt
  tempZero32_to_pairs reclaim_accStack13_raw step_dot_inner16 step_dot_outer3
)

@[expose] def outerRegs (rb0 rbS : MachineRegs) (pl : LinkPlacement) (sp : BitVec 64)
    (jVal lhsPtr rhsPtr : BitVec 64) (accVecs : Fin 32 → BitVec 128) : MachineRegs :=
  { rb0 with
    sp := sp, x8 := jVal, x10 := lhsPtr, x19 := rhsPtr,
    x9 := pl.atomAddr zetasAtom.id + 134#64, x11 := 62209#64, x12 := 3329#64,
    x13 := sp + 0x5800#64, x14 := rbS.x14, x15 := rbS.x15,
    x0 := rbS.x0, x1 := rbS.x1, x2 := rbS.x2, x16 := rbS.x16, x17 := rbS.x17, x18 := rbS.x18,
    pstate := rbS.pstate, fpsr := rbS.fpsr,
    simd := { rb0.simd with
      v0 := 0#128,
      v22 := accVecs ⟨13, by decide⟩, v23 := accVecs ⟨14, by decide⟩, v24 := accVecs ⟨15, by decide⟩,
      v25 := accVecs ⟨16, by decide⟩, v26 := accVecs ⟨17, by decide⟩, v27 := accVecs ⟨18, by decide⟩,
      v28 := accVecs ⟨19, by decide⟩, v29 := accVecs ⟨20, by decide⟩, v30 := accVecs ⟨21, by decide⟩,
      v31 := accVecs ⟨22, by decide⟩, v8 := accVecs ⟨23, by decide⟩, v9 := accVecs ⟨24, by decide⟩,
      v10 := accVecs ⟨25, by decide⟩, v11 := accVecs ⟨26, by decide⟩, v12 := accVecs ⟨27, by decide⟩,
      v13 := accVecs ⟨28, by decide⟩, v14 := accVecs ⟨29, by decide⟩, v15 := accVecs ⟨30, by decide⟩,
      v1 := accVecs ⟨31, by decide⟩,
      v2 := rbS.simd.v2, v3 := rbS.simd.v3, v4 := rbS.simd.v4, v5 := rbS.simd.v5,
      v6 := rbS.simd.v6, v7 := rbS.simd.v7, v16 := rbS.simd.v16, v17 := rbS.simd.v17,
      v18 := rbS.simd.v18, v19 := rbS.simd.v19, v20 := rbS.simd.v20, v21 := rbS.simd.v21 } }

@[expose] def innerRegs (rb0 rbS : MachineRegs) (pl : LinkPlacement) (sp : BitVec 64)
    (jVal lhsPtr rhsPtr innerOff zCur : BitVec 64) (accVecs : Fin 32 → BitVec 128) : MachineRegs :=
  { outerRegs rb0 rbS pl sp jVal lhsPtr rhsPtr accVecs with x14 := innerOff, x15 := zCur }

@[expose] def reencVDotExitRegs (rb0 rbS : MachineRegs) (pl : LinkPlacement) (sp : BitVec 64)
    (accVecs : Fin 32 → BitVec 128) : MachineRegs :=
  innerRegs rb0 { rbS with pstate := subPState 3#64 3#64 } pl sp
    3#64 (sp + 0x1cb0#64) (sp + 0x34d0#64)
    0x200#64 ((pl.atomAddr zetasAtom.id + BitVec.ofNat 64 256) + 6#64) accVecs

/-! ## 1. Initialization Sub-Atom `[0xbc84 .. 0xbdcc]` & Loop Sub-Atom `[0xbdcc .. 0xc17c]` -/

private inductive VerifyBsVD where
  | err
  | ok (bs : List (BitVec 8))

private noncomputable def fastVerifyNoRelVD :
    AtomSep.ObjLink.CodeWordTree → Nat → List (BitVec 8) → VerifyBsVD :=
  @AtomSep.ObjLink.CodeWordTree.rec (fun _ => Nat → List (BitVec 8) → VerifyBsVD)
    (fun span bs => @Bool.rec (fun _ => VerifyBsVD) .err (.ok bs) (Nat.beq span 0))
    (fun w? span bs =>
      @Bool.rec (fun _ => VerifyBsVD) .err
        (@List.rec (BitVec 8) (fun _ => VerifyBsVD) .err
          (fun b0 bs1 _ => @List.rec (BitVec 8) (fun _ => VerifyBsVD) .err
            (fun b1 bs2 _ => @List.rec (BitVec 8) (fun _ => VerifyBsVD) .err
              (fun b2 bs3 _ => @List.rec (BitVec 8) (fun _ => VerifyBsVD) .err
                (fun b3 bs' _ =>
                  @Option.rec (BitVec 32) (fun _ => VerifyBsVD) .err
                    (fun w =>
                      @Bool.rec (fun _ => VerifyBsVD) .err (.ok bs')
                        (Nat.beq
                          (Nat.add b0.toFin.val
                            (Nat.mul 256 (Nat.add b1.toFin.val
                              (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val))))))
                          w.toFin.val))
                    w?) bs3) bs2) bs1) bs)
        (Nat.beq span 1))
    (fun w span bs =>
      @Bool.rec (fun _ => VerifyBsVD) .err
        (@List.rec (BitVec 8) (fun _ => VerifyBsVD) .err
          (fun b0 bs1 _ => @List.rec (BitVec 8) (fun _ => VerifyBsVD) .err
            (fun b1 bs2 _ => @List.rec (BitVec 8) (fun _ => VerifyBsVD) .err
              (fun b2 bs3 _ => @List.rec (BitVec 8) (fun _ => VerifyBsVD) .err
                (fun b3 bs' _ =>
                  @Bool.rec (fun _ => VerifyBsVD) .err (.ok bs')
                    (Nat.beq
                      (Nat.add b0.toFin.val
                        (Nat.mul 256 (Nat.add b1.toFin.val
                          (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val))))))
                      w.toFin.val)) bs3) bs2) bs1) bs)
        (Nat.beq span 1))
    (fun half _ _ ihl ihr span bs =>
      @Bool.rec (fun _ => VerifyBsVD) .err
        (@VerifyBsVD.rec (fun _ => VerifyBsVD) .err (fun bs1 => ihr (Nat.sub span half) bs1) (ihl half bs))
        (Nat.ble half span))

private theorem shift8_or_eq_add_vd (a b : Nat) (hb : b < 256) :
    a <<< 8 ||| b = a * 256 + b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, show a * 256 + b = 2 ^ 8 * a + b by omega,
      Nat.testBit_two_pow_mul_add a (show b < 2 ^ 8 by omega) i]
  by_cases hi : i < 8
  · have hge : ¬(i ≥ 8) := by omega
    simp [hi, hge]
  · have hge : i ≥ 8 := by omega
    have hb0 : b.testBit i = false := Nat.testBit_lt_two_pow (by
      have hpow : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge; omega)
    simp [hi, hge, hb0]

private theorem fastWordEq_vd (b0 b1 b2 b3 : BitVec 8) (w : BitVec 32) :
    Nat.beq (Nat.add b0.toFin.val (Nat.mul 256 (Nat.add b1.toFin.val
      (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val)))))) w.toFin.val =
    ((b3 ++ b2 ++ b1 ++ b0) == w) := by
  have hval : (b3 ++ b2 ++ b1 ++ b0).toNat =
      b0.toFin.val + 256 * (b1.toFin.val + 256 * (b2.toFin.val + 256 * b3.toFin.val)) := by
    simp only [BitVec.toNat_append]
    rw [shift8_or_eq_add_vd _ _ b2.isLt, shift8_or_eq_add_vd _ _ b1.isLt, shift8_or_eq_add_vd _ _ b0.isLt]
    change _ = b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)); omega
  change Nat.beq _ w.toNat = ((b3 ++ b2 ++ b1 ++ b0) == w)
  have hbeq : ((b3 ++ b2 ++ b1 ++ b0) == w) = Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat := by
    cases h : ((b3 ++ b2 ++ b1 ++ b0) == w)
    · symm; cases hb : Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat
      · rfl
      · have heq := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true hb); subst heq; simp at h
    · symm; rw [beq_iff_eq] at h; subst h; exact Nat.beq_refl _
  rw [hbeq, hval]; rfl

private theorem fastVerifyNoRelVD_sound :
    ∀ (t : AtomSep.ObjLink.CodeWordTree) (span off : Nat) (bs bs' : List (BitVec 8)),
      fastVerifyNoRelVD t span bs = .ok bs' →
      AtomSep.ObjLink.verifyCodeWordTreeFor AtomSep.ObjLink.arm64RelocArch t span off bs [] = some (bs', [])
  | .empty, 0, _, bs, bs', h => by cases h; rfl
  | .empty, _ + 1, _, _, _, h => by cases h
  | .leaf _, 0, _, _, _, h => by cases h
  | .leaf _, _ + 2, _, _, _, h => by cases h
  | .leaf none, 1, _, bs, _, h => by
    rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> cases h
  | .leaf (some w), 1, _, bs, bs', h => by
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩ <;> try (cases h)
    change @Bool.rec (fun _ => VerifyBsVD) .err (.ok rest) (Nat.beq _ w.toFin.val) = .ok bs' at h
    rw [fastWordEq_vd] at h
    cases hq : ((b3 ++ b2 ++ b1 ++ b0) == w) <;> simp [hq] at h
    subst h
    unfold AtomSep.ObjLink.verifyCodeWordTreeFor AtomSep.ObjLink.dropRelocsLtFor AtomSep.ObjLink.noRelocAtHeadFor
    simp [hq]
  | .relocLeaf _, 0, _, _, _, h => by cases h
  | .relocLeaf _, _ + 2, _, _, _, h => by cases h
  | .relocLeaf w, 1, _, bs, bs', h => by
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩ <;> try (cases h)
    change @Bool.rec (fun _ => VerifyBsVD) .err (.ok rest) (Nat.beq _ w.toFin.val) = .ok bs' at h
    rw [fastWordEq_vd] at h
    cases hq : ((b3 ++ b2 ++ b1 ++ b0) == w) <;> simp [hq] at h
    subst h
    unfold AtomSep.ObjLink.verifyCodeWordTreeFor
    simp [hq]
  | .branch half l r, span, off, bs, bs', h => by
    change @Bool.rec (fun _ => VerifyBsVD) .err
      (@VerifyBsVD.rec (fun _ => VerifyBsVD) .err (fun bs1 => fastVerifyNoRelVD r (Nat.sub span half) bs1)
        (fastVerifyNoRelVD l half bs)) (Nat.ble half span) = .ok bs' at h
    cases hle : Nat.ble half span
    · rw [hle] at h; cases h
    · rw [hle] at h
      have hle' : half ≤ span := Nat.ble_eq.mp hle
      cases hl : fastVerifyNoRelVD l half bs with
      | err => rw [hl] at h; cases h
      | ok bs1 =>
        rw [hl] at h
        unfold AtomSep.ObjLink.verifyCodeWordTreeFor
        simp only [hle', ↓reduceIte, fastVerifyNoRelVD_sound l half off bs bs1 hl]
        exact fastVerifyNoRelVD_sound r (span - half) (off + 4 * half) bs1 bs' h

private theorem fastVerifyNoRelVDValid_sound
    (tree : AtomSep.ObjLink.CodeWordTree) (atom : AtomSep.ObjLink.CodeAtom) (nWords : Nat)
    (halign : (Nat.max atom.align 4 % 4 == 0) = true)
    (hnorel : atom.relocs = [])
    (h : (@VerifyBsVD.rec (fun _ => Bool) false (fun _ => true)
           (fastVerifyNoRelVD tree nWords atom.bytes)) = true) :
    tree.Valid atom nWords = true := by
  unfold AtomSep.ObjLink.CodeWordTree.Valid AtomSep.ObjLink.CodeWordTree.ValidFor
  change ((Nat.max atom.align 4 % 4 == 0 &&
      AtomSep.ObjLink.relocsSortedFromFor AtomSep.ObjLink.arm64RelocArch 0 atom.relocs &&
      (AtomSep.ObjLink.verifyCodeWordTreeFor AtomSep.ObjLink.arm64RelocArch tree nWords 0
        atom.bytes atom.relocs).isSome) = true)
  cases hv : fastVerifyNoRelVD tree nWords atom.bytes with
  | err => rw [hv] at h; cases h
  | ok bs' =>
    rw [hnorel, fastVerifyNoRelVD_sound tree nWords 0 atom.bytes bs' hv]
    simp_all [AtomSep.ObjLink.relocsSortedFromFor]

local elab "#derive_wtree_norel_vd" id:ident : command => do
  let atomDeclName ← Lean.Elab.Command.liftCoreM (Lean.Elab.realizeGlobalConstNoOverloadWithInfo id)
  let atomExpr := Lean.mkConst atomDeclName
  let (words, rawWords, tExpr, nWords) ← Lean.Elab.Command.liftCoreM do
    Lean.withoutExporting do
      Lean.Meta.MetaM.run' do
        let some res ← AtomSep.SymExecImpl.computeAtomWordTreeFromAtom? atomExpr (minWords := 1)
          | throwError "failed to compute CodeWordTree for `{atomDeclName}`"
        return res
  let env ← Lean.getEnv
  let curNs ← Lean.getCurrNamespace
  let userDeclName := (Lean.privateToUserName? atomDeclName).getD atomDeclName
  let baseFull := curNs ++ Lean.Name.mkSimple userDeclName.getString!
  let defName := Lean.mkPrivateName env (baseFull.appendAfter "_wtree")
  let okName := Lean.mkPrivateName env (baseFull.appendAfter "_wtree_ok")
  let validCall := Lean.mkApp3 (Lean.mkConst ``AtomSep.ObjLink.CodeWordTree.Valid)
    (Lean.mkConst defName) atomExpr (Lean.mkNatLit nWords)
  let okTy := Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one])
    (Lean.mkConst ``Bool) validCall (Lean.mkConst ``Bool.true)
  let okPrf := Lean.mkAppN (Lean.mkConst ``fastVerifyNoRelVDValid_sound)
    #[Lean.mkConst defName, atomExpr, Lean.mkNatLit nWords,
      Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true),
      Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one])
        (Lean.mkApp (Lean.mkConst ``List [Lean.Level.zero]) (Lean.mkConst ``AtomSep.ObjLink.RelocSite))
        (Lean.mkApp (Lean.mkConst ``List.nil [Lean.Level.zero]) (Lean.mkConst ``AtomSep.ObjLink.RelocSite)),
      Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)]
  Lean.Elab.Command.liftCoreM do
    Lean.withExporting (isExporting := false) do
      Lean.addDecl (.defnDecl (Lean.mkDefinitionValEx defName []
        (Lean.mkConst ``AtomSep.ObjLink.CodeWordTree) tExpr (.regular 0) .safe [defName]))
      Lean.enableRealizationsForConst defName
      Lean.Meta.MetaM.run' (Lean.Meta.check okTy)
      Lean.addDecl (.thmDecl { name := okName, levelParams := [], type := okTy, value := okPrf })
      Lean.enableRealizationsForConst okName
      AtomSep.registerCodeWordTreeDecl {
        atomName := atomDeclName
        treeDef := defName
        treeOk := okName
        nWords := nWords
        isPublic := false
      }
    AtomSep.atomWordTreeDataCache.modify fun m => m.insert atomDeclName (some (words, tExpr, nWords))
    AtomSep.SymExecImpl.atomRawWordsCache.modify fun m => m.insert atomDeclName (some rawWords)

private theorem fast_len_eq_vd {xs : List (BitVec 8)} {n : Nat}
    (h : AtomSep.Process.fastLenBytes xs = n) : xs.length = n := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; exact h

private inductive FastBytePhaseVD where
  | s0 | s1 (b0 : Nat) | s2 (b0 b1 : Nat) | s3 (b0 b1 b2 : Nat)

private noncomputable def fastNttLookupVD :
    LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree → Nat → Nat :=
  @LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.rec (fun _ => Nat → Nat)
    (fun w _ => w.toFin.val)
    (fun _ _ ihE ihO idx =>
      @Bool.rec (fun _ => Nat) (ihO (Nat.div idx 2)) (ihE (Nat.div idx 2)) (Nat.beq (Nat.mod idx 2) 0))

private theorem fastNttLookupVD_eq :
    ∀ (t : LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree) (idx : Nat),
      fastNttLookupVD t idx = (t.lookup idx).toFin.val
  | .leaf _, _ => rfl
  | .node even odd, idx => by
    change @Bool.rec (fun _ => Nat) (fastNttLookupVD odd (Nat.div idx 2)) (fastNttLookupVD even (Nat.div idx 2))
      (Nat.beq (Nat.mod idx 2) 0) = _
    dsimp only [LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.lookup]
    cases h : Nat.beq (Nat.mod idx 2) 0
    · have h' : (idx % 2 == 0) = false := h; rw [h']; exact fastNttLookupVD_eq odd (idx / 2)
    · have h' : (idx % 2 == 0) = true := h; rw [h']; exact fastNttLookupVD_eq even (idx / 2)

private noncomputable def fastCheckNttWTreeVD
    (t : LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree) :
    List (BitVec 8) → FastBytePhaseVD → Nat → Bool :=
  @List.rec (BitVec 8) (fun _ => FastBytePhaseVD → Nat → Bool)
    (fun _ _ => true)
    (fun b _ ih phase base =>
      @FastBytePhaseVD.rec (fun _ => Bool)
        (ih (.s1 b.toFin.val) base)
        (fun b0 => ih (.s2 b0 b.toFin.val) base)
        (fun b0 b1 => ih (.s3 b0 b1 b.toFin.val) base)
        (fun b0 b1 b2 =>
          @Bool.rec (fun _ => Bool) false (ih .s0 (Nat.succ base))
            (Nat.beq (Nat.add b0 (Nat.mul 256 (Nat.add b1 (Nat.mul 256 (Nat.add b2 (Nat.mul 256 b.toFin.val))))))
              (fastNttLookupVD t base)))
        phase)

private theorem fastCheckNttWTreeVD_eq
    (t : LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree) :
    ∀ (bs : List (BitVec 8)) (base : Nat),
      fastCheckNttWTreeVD t bs .s0 base =
        LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.checkWordTree bs base t
  | b0 :: b1 :: b2 :: b3 :: rest, base => by
    change @Bool.rec (fun _ => Bool) false (fastCheckNttWTreeVD t rest .s0 (Nat.succ base))
      (Nat.beq (Nat.add b0.toFin.val (Nat.mul 256 (Nat.add b1.toFin.val
        (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val)))))) (fastNttLookupVD t base)) = _
    dsimp only [LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.checkWordTree]
    rw [fastNttLookupVD_eq, fastWordEq_vd]
    cases ((b3 ++ b2 ++ b1 ++ b0) == t.lookup base)
    · rfl
    · simp only [Bool.true_and]; exact fastCheckNttWTreeVD_eq t rest (base + 1)
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ => rfl

private theorem fastCheckNttWTreeVD_sound
    {t : LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree} {bs : List (BitVec 8)}
    (h : fastCheckNttWTreeVD t bs .s0 0 = true) :
    LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.checkWordTree bs 0 t = true := by
  rw [← fastCheckNttWTreeVD_eq]; exact h

private meta partial def buildNttWTreeExprVD (words : Array Lean.Expr) : Lean.Expr :=
  if _ : words.size ≤ 1 then
    let w := if h0 : 0 < words.size then words[0] else
      Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 32) (Lean.mkNatLit 0)
    Lean.mkApp (Lean.mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.leaf) w
  else Id.run do
    let mut evens : Array Lean.Expr := #[]
    let mut odds : Array Lean.Expr := #[]
    for i in [0 : words.size] do
      if i % 2 == 0 then evens := evens.push words[i]! else odds := odds.push words[i]!
    return Lean.mkApp2 (Lean.mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.node)
      (buildNttWTreeExprVD evens) (buildNttWTreeExprVD odds)

private meta partial def extractWordsFromNttTreeVD (t : Lean.Expr) : Array Lean.Expr :=
  let tc := t.cleanupAnnotations
  if tc.isAppOfArity ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.leaf 1 then #[tc.getArg! 0]
  else if tc.isAppOfArity ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.node 2 then
    let ev := extractWordsFromNttTreeVD (tc.getArg! 0)
    let od := extractWordsFromNttTreeVD (tc.getArg! 1)
    Id.run do
      let mut out : Array Lean.Expr := #[]
      for i in [0 : ev.size] do
        out := out.push ev[i]!
        if h : i < od.size then out := out.push od[i]
      return out
  else #[]

local elab "#derive_ntt_cached_vd" id:ident : command => do
  let atomDeclName ← Lean.Elab.Command.liftCoreM (Lean.Elab.realizeGlobalConstNoOverloadWithInfo id)
  let atomExpr := Lean.mkConst atomDeclName
  let bytesExpr := Lean.mkApp (Lean.mkConst ``AtomSep.ObjLink.CodeAtom.bytes) atomExpr
  let (n, treeE) ← Lean.Elab.Command.liftCoreM do
    Lean.withoutExporting do Lean.Meta.MetaM.run' do
      let mut cur ← Lean.Meta.whnf bytesExpr; let mut byteVals : Array Nat := #[]
      while cur.isAppOfArity ``List.cons 3 do
        let some b ← AtomSep.SymExecImpl.evalClosedBitVecNat? 8 (cur.getArg! 1) | throwError "derive_ntt_cached_vd: non-literal byte"
        byteVals := byteVals.push b.toNat; cur ← Lean.Meta.whnf (cur.getArg! 2)
      let n := byteVals.size; let nWords := n / 4
      let mut wLits : Array Lean.Expr := Array.mkEmpty nWords
      for k in [0 : nWords] do
        let wNat := byteVals[4 * k]! ||| (byteVals[4 * k + 1]! <<< 8) ||| (byteVals[4 * k + 2]! <<< 16) ||| (byteVals[4 * k + 3]! <<< 24)
        wLits := wLits.push (Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 32) (Lean.mkNatLit wNat))
      return (n, buildNttWTreeExprVD wLits)
  let env ← Lean.getEnv; let curNs ← Lean.getCurrNamespace
  let userDeclName := (Lean.privateToUserName? atomDeclName).getD atomDeclName
  let baseFull := curNs ++ Lean.Name.mkSimple userDeclName.getString!
  let tNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_wtree")
  let cNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_wtree_ok")
  let lNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_len_symm")
  let aNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_align")
  Lean.Elab.Command.liftCoreM do
    Lean.withExporting (isExporting := false) do
      Lean.addDecl (.defnDecl (Lean.mkDefinitionValEx tNm [] (Lean.mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree) treeE (.regular 0) .safe [tNm]))
      Lean.enableRealizationsForConst tNm
      let tConst := Lean.mkConst tNm
      let chkTy := Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one]) (Lean.mkConst ``Bool)
        (Lean.mkApp3 (Lean.mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.checkWordTree) bytesExpr (Lean.mkNatLit 0) tConst) (Lean.mkConst ``Bool.true)
      let chkPrf := Lean.mkAppN (Lean.mkConst ``fastCheckNttWTreeVD_sound)
        #[tConst, bytesExpr, Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)]
      Lean.addDecl (.thmDecl { name := cNm, levelParams := [], type := chkTy, value := chkPrf })
      Lean.enableRealizationsForConst cNm
      let lenExpr := Lean.mkApp2 (Lean.mkConst ``List.length [Lean.Level.zero]) (Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 8)) bytesExpr
      let lenSymmTy := Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit n) lenExpr
      let hLenFwd := Lean.mkAppN (Lean.mkConst ``fast_len_eq_vd) #[bytesExpr, Lean.mkNatLit n, Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit n)]
      let lenSymmPrf := Lean.mkAppN (Lean.mkConst ``Eq.symm [Lean.Level.one]) #[Lean.mkConst ``Nat, lenExpr, Lean.mkNatLit n, hLenFwd]
      Lean.addDecl (.thmDecl { name := lNm, levelParams := [], type := lenSymmTy, value := lenSymmPrf })
      Lean.enableRealizationsForConst lNm
      let alignTy ← Lean.Meta.MetaM.run' do
        Lean.Meta.mkEq (← Lean.Meta.mkAppM ``HMod.hMod #[← Lean.Meta.mkAppM ``Nat.max #[Lean.mkApp (Lean.mkConst ``AtomSep.ObjLink.CodeAtom.align) atomExpr, Lean.mkNatLit 4], Lean.mkNatLit 4]) (Lean.mkNatLit 0)
      Lean.addDecl (.thmDecl { name := aNm, levelParams := [], type := alignTy, value := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit 0) })
      Lean.enableRealizationsForConst aNm

private def initZeroBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xbc84 0x148
private def loopBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xbdcc 0x3b0

private def initZeroAtom : CodeAtom := subAtom 410 initZeroBytes
private def loopAtom : CodeAtom := subAtom 411 loopBytes
#derive_wtree_norel_vd initZeroAtom
#derive_wtree_norel_vd loopAtom
#derive_ntt_cached_vd initZeroAtom
#derive_ntt_cached_vd loopAtom

private meta partial def findCodeAtomNamesVD (e : Lean.Expr) (acc : Array Lean.Name) : Array Lean.Name :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then findCodeAtomNamesVD (ec.getArg! 1) (findCodeAtomNamesVD (ec.getArg! 0) acc)
  else if ec.isAppOfArity ``AtomSep.ObjLink.CodeAtomLoaded 2 then
    match (ec.getArg! 0).cleanupAnnotations.constName? with | some nm => acc.push nm | none => acc
  else acc

private meta def findCachedNttFactsVD? (mvarId : Lean.MVarId) :
    Lean.MetaM (Option LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.CachedAtomFacts) :=
  mvarId.withContext do
    let goalTy := (← Lean.instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``AtomSep.Reaches 4 do return none
    let env ← Lean.getEnv; let curNs ← Lean.getCurrNamespace
    for atomDeclName in findCodeAtomNamesVD (goalTy.getArg! 2) #[] do
      let userDeclName := (Lean.privateToUserName? atomDeclName).getD atomDeclName
      let baseFull := curNs ++ Lean.Name.mkSimple userDeclName.getString!
      let tNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_wtree")
      let cNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_wtree_ok")
      let lNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_len_symm")
      let aNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_align")
      if let some (.defnInfo ti) := env.find? tNm then
        if env.contains cNm && env.contains lNm && env.contains aNm then
          let atomExpr := Lean.mkConst atomDeclName
          let bytesExpr := Lean.mkApp (Lean.mkConst ``AtomSep.ObjLink.CodeAtom.bytes) atomExpr
          let wordLits := extractWordsFromNttTreeVD ti.value
          return some {
            atomExpr := atomExpr
            bytesExpr := bytesExpr
            atomLen := wordLits.size * 4
            hAtomLenSymm := Lean.mkConst lNm
            hAlignAtom := Lean.mkConst aNm
            wordTree? := some (Lean.mkConst tNm, Lean.mkConst cNm, wordLits)
          }
    return none

private meta def atStopOffVD (goal : Lean.MVarId) (stopOff : Nat) : Lean.MetaM Bool :=
  goal.withContext do
    let gTy := (← Lean.instantiateMVars (← goal.getType)).cleanupAnnotations
    if gTy.isAppOfArity ``AtomSep.Reaches 4 then
      if let some (_, _, curOff, _) ← AtomSep.SymExecImpl.parseAtomPc? (gTy.getArg! 1) then return curOff == stopOff
    return false

private meta def regToExprVD : Arm64.Reg → Lean.Expr
  | .gpr r => Lean.mkApp (Lean.mkConst ``Arm64.Reg.gpr) (Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 5) (Lean.mkNatLit r.toNat))
  | .sp => Lean.mkConst ``Arm64.Reg.sp
  | .xzr => Lean.mkConst ``Arm64.Reg.xzr

private meta def instrToExprVD? (inst : Arm64.Instr) : Option Lean.Expr :=
  let bE := fun (b : Bool) => if b then Lean.mkConst ``Bool.true else Lean.mkConst ``Bool.false
  let bv := fun (w n : Nat) => Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit w) (Lean.mkNatLit n)
  let am := fun (base : Arm64.Reg) (imm : BitVec 64) => Lean.mkApp2 (Lean.mkConst ``Arm64.AddrMode.Offset) (regToExprVD base) (bv 64 imm.toNat)
  let qSz := Lean.mkConst ``Arm64.SimdMemSize.Q128
  match inst with
  | .simdThreeSame q u sz rm op rn rd => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.simdThreeSame) #[bE q, bE u, bv 2 sz.toNat, bv 5 rm.toNat, bv 5 op.toNat, bv 5 rn.toNat, bv 5 rd.toNat])
  | .simdImmShift q u immh immb opc rn rd => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.simdImmShift) #[bE q, bE u, bv 4 immh.toNat, bv 3 immb.toNat, bv 5 opc.toNat, bv 5 rn.toNat, bv 5 rd.toNat])
  | .simdInsDup q op imm5 imm4 rn rd => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.simdInsDup) #[bE q, bE op, bv 5 imm5.toNat, bv 4 imm4.toNat, bv 5 rn.toNat, bv 5 rd.toNat])
  | .ldrSimd .Q128 vt (.Offset base imm) => some (Lean.mkApp3 (Lean.mkConst ``Arm64.Instr.ldrSimd) qSz (bv 5 vt.toNat) (am base imm))
  | .strSimd .Q128 vt (.Offset base imm) => some (Lean.mkApp3 (Lean.mkConst ``Arm64.Instr.strSimd) qSz (bv 5 vt.toNat) (am base imm))
  | .ldpSimd .Q128 vt1 vt2 (.Offset base imm) => some (Lean.mkApp4 (Lean.mkConst ``Arm64.Instr.ldpSimd) qSz (bv 5 vt1.toNat) (bv 5 vt2.toNat) (am base imm))
  | .stpSimd .Q128 vt1 vt2 (.Offset base imm) => some (Lean.mkApp4 (Lean.mkConst ``Arm64.Instr.stpSimd) qSz (bv 5 vt1.toNat) (bv 5 vt2.toNat) (am base imm))
  | .moveWide .W32 .MOVZ rd imm16 hw => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.moveWide) #[Lean.mkConst ``Arm64.RegWidth.W32, Lean.mkConst ``Arm64.MoveWideOp.MOVZ, regToExprVD rd, bv 16 imm16.toNat, Lean.mkNatLit hw])
  | .logicalShift .W64 .ORR rd rn rm .LSL amt => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.logicalShift) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.LogicalOp.ORR, regToExprVD rd, regToExprVD rn, regToExprVD rm, Lean.mkConst ``Arm64.ShiftType.LSL, Lean.mkNatLit amt])
  | .addSubImm .W64 .ADD rd rn imm12 sh => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubImm) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.ADD, regToExprVD rd, regToExprVD rn, bv 12 imm12.toNat, bE sh])
  | .addSubImm .W64 .SUBS .xzr rn imm12 sh => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubImm) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.SUBS, Lean.mkConst ``Arm64.Reg.xzr, regToExprVD rn, bv 12 imm12.toNat, bE sh])
  | .addSubShift .W64 .ADD rd rn rm .LSL amt => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubShift) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.ADD, regToExprVD rd, regToExprVD rn, regToExprVD rm, Lean.mkConst ``Arm64.ShiftType.LSL, Lean.mkNatLit amt])
  | _ => none

private meta def buildCachedFastNttVD? (mvarId : Lean.MVarId) :
    Lean.MetaM (Option LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step.FastNttAtomFacts) :=
  mvarId.withContext do
    let some base ← findCachedNttFactsVD? mvarId | return none
    let some (treeE, hChk, wordLits) := base.wordTree? | return none
    let mut decoded : Array (Option (Arm64.Instr × Lean.Expr × Lean.Expr)) := Array.mkEmpty wordLits.size
    for wLit in wordLits do
      let some wBv ← AtomSep.SymExecImpl.evalClosedBitVecNat? 32 wLit | return none
      match Arm64.decode wBv >>= fun i => (instrToExprVD? i).map (i, ·) with
      | some (inst, instExpr) =>
        let hDec ← match ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.mkFastDecodeProof wBv.toNat.toUInt32 wLit instExpr with
          | some h => Pure.pure h
          | none =>
            let optInstr := Lean.mkApp (Lean.mkConst ``Option [Lean.Level.zero]) (Lean.mkConst ``Arm64.Instr)
            let someInst := Lean.mkApp2 (Lean.mkConst ``Option.some [Lean.Level.zero]) (Lean.mkConst ``Arm64.Instr) instExpr
            Lean.Meta.mkExpectedTypeHint (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) optInstr someInst)
              (← Lean.Meta.mkEq (Lean.mkApp (Lean.mkConst ``Arm64.decode) wLit) someInst)
        decoded := decoded.push (some (inst, instExpr, hDec))
      | none => decoded := decoded.push none
    return some ⟨base, treeE, hChk, wordLits, decoded⟩

private meta def evalNatVD? (e : Lean.Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  match ec with
  | .lit (.natVal n) => some n
  | _ =>
    if ec.isAppOfArity ``OfNat.ofNat 3 then
      match (ec.getArg! 1).cleanupAnnotations with
      | .lit (.natVal n) => some n
      | _ => none
    else none

private meta def evalBv32VD? (e : Lean.Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``BitVec.ofNat 2 then
    if evalNatVD? (ec.getArg! 0) == some 32 then evalNatVD? (ec.getArg! 1) else none
  else if ec.isAppOfArity ``OfNat.ofNat 3 then evalNatVD? (ec.getArg! 1)
  else none

private meta def rewriteDecodeFastCoreVD? (e : Lean.Expr) : Lean.MetaM (Option Lean.Expr) := do
  let fn := e.getAppFn
  if let some nm := fn.constName? then
    if nm.toString.startsWith "LibsignalBinary.Proofs.Crypto.MlKem.SimdEval.decode_" && e.getAppNumArgs ≥ 2 then
      let wLit := (e.getArg! 0).cleanupAnnotations
      let instExpr := e.getArg! 1
      if wLit.isAppOfArity ``BitVec.ofNat 2 then
        if let some nVal := (wLit.getArg! 1).cleanupAnnotations.rawNatLit? then
          let nLit := Lean.mkRawNatLit nVal
          let optNat := Lean.mkApp (Lean.mkConst ``Option [Lean.Level.zero]) (Lean.mkConst ``Nat)
          let someN := Lean.mkApp2 (Lean.mkConst ``Option.some [Lean.Level.zero]) (Lean.mkConst ``Nat) nLit
          let encCall := Lean.mkApp (Lean.mkConst ``AtomSep.FastDecode.encodeFastNat) instExpr
          if ← Lean.Meta.isDefEq encCall someN then
            let hEnc ← Lean.Meta.mkExpectedTypeHint
              (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) optNat someN) (← Lean.Meta.mkEq encCall someN)
            return some (Lean.mkApp3 (Lean.mkConst ``AtomSep.FastDecode.decode_of_encodeFastNat) instExpr nLit hEnc)
  if e.isAppOfArity ``id 2 then
    let ty := (e.getArg! 0).cleanupAnnotations
    if let some (_, lhs, rhs) := ty.eq? then
      let lhsC := lhs.cleanupAnnotations
      if lhsC.isAppOfArity ``Arm64.decode 1 then
        let wArg := lhsC.getArg! 0
        if let some wNat := evalBv32VD? wArg then
          let rhsC := rhs.cleanupAnnotations
          if rhsC.isAppOfArity ``Option.some 2 then
            let instExpr := rhsC.getArg! 1
            let nLit := Lean.mkRawNatLit wNat
            let optNat := Lean.mkApp (Lean.mkConst ``Option [Lean.Level.zero]) (Lean.mkConst ``Nat)
            let someN := Lean.mkApp2 (Lean.mkConst ``Option.some [Lean.Level.zero]) (Lean.mkConst ``Nat) nLit
            let encCall := Lean.mkApp (Lean.mkConst ``AtomSep.FastDecode.encodeFastNat) instExpr
            if ← Lean.Meta.isDefEq encCall someN then
              let hEnc ← Lean.Meta.mkExpectedTypeHint
                (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) optNat someN)
                (← Lean.Meta.mkEq encCall someN)
              return some (Lean.mkApp3 (Lean.mkConst ``AtomSep.FastDecode.decode_of_encodeFastNat) instExpr nLit hEnc)
            if let some prf ← LibsignalBinary.Proofs.Crypto.MlKem.SimdStep.mkFastDecodeProofCore?
                wNat.toUInt32 wArg instExpr then
              return some prf
  return none

private meta partial def rewriteProofVD (e : Lean.Expr) :
    Lean.MonadCacheT Lean.ExprStructEq Lean.Expr Lean.MetaM Lean.Expr :=
  Lean.checkCache (⟨e⟩ : Lean.ExprStructEq) fun _ => do
    if let some prf ← rewriteDecodeFastCoreVD? e then return prf
    if e.isAppOfArity ``of_decide_eq_true 3 then
      let p := (e.getArg! 0).cleanupAnnotations
      if p.isAppOfArity ``LE.le 4 && (p.getArg! 0).cleanupAnnotations.isConstOf ``Nat then
        let a := p.getArg! 2; let b := p.getArg! 3
        if !a.hasLooseBVars && !b.hasLooseBVars then
          return Lean.mkApp3 (Lean.mkConst ``Nat.le_of_ble_eq_true) a b
            (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
    match e with
    | .app f a => return e.updateApp! (← rewriteProofVD f) (← rewriteProofVD a)
    | .lam _ t b _ => return e.updateLambdaE! t (← rewriteProofVD b)
    | .letE _ t v b _ => return e.updateLetE! t (← rewriteProofVD v) (← rewriteProofVD b)
    | .mdata _ b => return e.updateMData! (← rewriteProofVD b)
    | _ => return e

private meta def gprNamesVD : Array Lean.Name := #[
  ``Arm64.Reg.x0, ``Arm64.Reg.x1, ``Arm64.Reg.x2, ``Arm64.Reg.x3, ``Arm64.Reg.x4,
  ``Arm64.Reg.x5, ``Arm64.Reg.x6, ``Arm64.Reg.x7, ``Arm64.Reg.x8, ``Arm64.Reg.x9,
  ``Arm64.Reg.x10, ``Arm64.Reg.x11, ``Arm64.Reg.x12, ``Arm64.Reg.x13, ``Arm64.Reg.x14,
  ``Arm64.Reg.x15, ``Arm64.Reg.x16, ``Arm64.Reg.x17, ``Arm64.Reg.x18, ``Arm64.Reg.x19,
  ``Arm64.Reg.x20, ``Arm64.Reg.x21, ``Arm64.Reg.x22, ``Arm64.Reg.x23, ``Arm64.Reg.x24,
  ``Arm64.Reg.x25, ``Arm64.Reg.x26, ``Arm64.Reg.x27, ``Arm64.Reg.x28, ``Arm64.Reg.x29,
  ``Arm64.Reg.x30, ``Arm64.Reg.sp]

private meta def resolveGprIdxVD? (r : Lean.Expr) : Lean.MetaM (Option Nat) := do
  let rc := r.cleanupAnnotations
  if rc.isConstOf ``Arm64.Reg.xzr then return some 31
  if let some nm := rc.constName? then
    if let some i := gprNamesVD.idxOf? nm then
      if i < 31 then return some i
  if rc.isAppOfArity ``Arm64.Reg.fromZRBits 1 then
    if let some bv ← AtomSep.SymExecImpl.evalClosedBitVecNat? 5 (rc.getArg! 0) then
      return some bv.toNat
  return none

private meta partial def scrubExprVDM (e : Lean.Expr) :
    Lean.MonadCacheT Lean.ExprStructEq Lean.Expr Lean.MetaM Lean.Expr :=
  Lean.checkCache { val := e : Lean.ExprStructEq } fun _ => do
    let c := e.cleanupAnnotations
    if c.isAppOfArity ``AtomSep.MachineRegs.readReg64 2 then
      let rb ← scrubExprVDM (c.getArg! 0); let reg := c.getArg! 1; let rbc := rb.cleanupAnnotations
      if rbc.isAppOfArity ``AtomSep.MachineRegs.mk 35 then
        if let some idx ← (resolveGprIdxVD? reg : Lean.MetaM _) then
          if idx == 31 then return AtomSep.SymExecImpl.mkBv64OfNat 0
          if idx < 31 then return rbc.getArg! idx
      return Lean.mkApp2 c.getAppFn rb reg
    if c.isAppOfArity ``AtomSep.MachineRegs.readReg32 2 then
      let rb ← scrubExprVDM (c.getArg! 0); let reg := c.getArg! 1; let rbc := rb.cleanupAnnotations
      if rbc.isAppOfArity ``AtomSep.MachineRegs.mk 35 then
        if let some idx ← (resolveGprIdxVD? reg : Lean.MetaM _) then
          if idx == 31 then return Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 32) (Lean.mkNatLit 0)
          if idx < 31 then
            let v64 := rbc.getArg! idx
            if let some bv ← (AtomSep.SymExecImpl.evalClosedBitVecNat? 64 v64 : Lean.MetaM _) then
              return Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 32) (Lean.mkNatLit (bv.toNat % (2 ^ 32)))
            return Lean.mkApp3 (Lean.mkConst ``BitVec.truncate) (Lean.mkNatLit 64) (Lean.mkNatLit 32) v64
      return Lean.mkApp2 c.getAppFn rb reg
    if c.isAppOfArity ``BitVec.truncate 3 || c.isAppOfArity ``BitVec.zeroExtend 3 || c.isAppOfArity ``BitVec.setWidth 3 then
      let wIn := c.getArg! 0; let wOut := c.getArg! 1; let inner ← scrubExprVDM (c.getArg! 2)
      if let (some nIn, some nOut) := (← (AtomSep.SymExecImpl.evalClosedNat? wIn : Lean.MetaM _), ← (AtomSep.SymExecImpl.evalClosedNat? wOut : Lean.MetaM _)) then
        if let some bv ← (AtomSep.SymExecImpl.evalClosedBitVecNat? nIn inner : Lean.MetaM _) then
          let vOut := bv.toNat % (2 ^ nOut)
          if nOut == 64 then return AtomSep.SymExecImpl.mkBv64OfNat vOut
          return Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit nOut) (Lean.mkNatLit vOut)
      return Lean.mkApp3 c.getAppFn wIn wOut inner
    match e with
    | .app fn arg =>
      let fn' ← scrubExprVDM fn; let arg' ← scrubExprVDM arg
      if fn' == fn && arg' == arg then return e else return Lean.mkApp fn' arg'
    | _ => return e

private meta def scrubGoalRegsVD (mvarId : Lean.MVarId) : Lean.MetaM Lean.MVarId :=
  mvarId.withContext do
    let goalTy := (← Lean.instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``AtomSep.Reaches 4 do return mvarId
    let (onExit, pcRaw, preRaw, post) := (goalTy.getArg! 0, goalTy.getArg! 1, (goalTy.getArg! 2).cleanupAnnotations, goalTy.getArg! 3)
    unless preRaw.isAppOfArity ``AtomSep.sepConj 2 do return mvarId
    let ctx := preRaw.getArg! 0; let rest1 := (preRaw.getArg! 1).cleanupAnnotations
    unless rest1.isAppOfArity ``AtomSep.sepConj 2 && (rest1.getArg! 0).cleanupAnnotations.isAppOfArity ``AtomSep.regsOwn 1 do return mvarId
    let rbRaw := (rest1.getArg! 0).cleanupAnnotations.getArg! 0; let rTail := rest1.getArg! 1
    let rbClean ← (scrubExprVDM rbRaw).run
    if rbClean == rbRaw then return mvarId
    let hPc := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) AtomSep.SymExecImpl.bv64Type pcRaw
    let hRb ← Lean.Meta.mkExpectedTypeHint
      (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``AtomSep.MachineRegs) rbClean) (← Lean.Meta.mkEq rbRaw rbClean)
    let newPre := Lean.mkApp2 (Lean.mkConst ``AtomSep.sepConj) ctx
      (Lean.mkApp2 (Lean.mkConst ``AtomSep.sepConj) (Lean.mkApp (Lean.mkConst ``AtomSep.regsOwn) rbClean) rTail)
    let mNext ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (Lean.mkApp4 (Lean.mkConst ``AtomSep.Reaches) onExit pcRaw newPre post)
    mvarId.assign (Lean.mkAppN (Lean.mkConst ``AtomSep.Reaches.congr_pc_regs_ctx)
      #[onExit, pcRaw, pcRaw, ctx, rTail, rbRaw, rbClean, post, hPc, hRb, mNext])
    return mNext.mvarId!

local syntax (name := nttChunkVDSyn) "ntt_chunk_vd" " to " num : tactic
local syntax (name := decapsFastVDSyn) "decaps_fast_vd" " to " num : tactic
local syntax (name := balFastVDSyn) "bal_fast_vd" " to " num : tactic

@[local tactic nttChunkVDSyn]
private meta def elabNttChunkVD : Lean.Elab.Tactic.Tactic
  | `(tactic| ntt_chunk_vd to $offStx:num) => Lean.Elab.Tactic.withMainContext do
    let stopOff := offStx.getNat
    let g0 ← Lean.Elab.Tactic.getMainGoal
    let gOut ← AtomSep.SymExecImpl.withStepperRecDepth <| AtomSep.SymExecImpl.withDeepSliceMode do
      let cached? ← findCachedNttFactsVD? g0
      let initBaseExpr ← g0.withContext do
        let gTy := (← Lean.instantiateMVars (← g0.getType)).cleanupAnnotations
        let some (initPl, initAtomId, _, _) ← AtomSep.SymExecImpl.parseAtomPc? (gTy.getArg! 1)
          | throwError "ntt_chunk_vd: bad PC"
        Pure.pure (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.LinkPlacement.atomAddr) initPl initAtomId)
      let mSeg ← g0.withContext do Lean.Meta.mkFreshExprSyntheticOpaqueMVar (← g0.getType) (← g0.getTag)
      let (gNext, _, _, _) ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.runNtt768ChunkCut
        mSeg.mvarId! initBaseExpr (some stopOff) 4 .never cached?
      g0.withContext do
        let prf ← Lean.instantiateMVars mSeg
        g0.assign (← (rewriteProofVD prf).run)
      Pure.pure gNext
    Lean.Elab.Tactic.replaceMainGoal [gOut]
  | _ => Lean.Elab.throwUnsupportedSyntax

@[local tactic decapsFastVDSyn]
private meta def elabDecapsFastVD : Lean.Elab.Tactic.Tactic
  | `(tactic| decaps_fast_vd to $offStx:num) => Lean.Elab.Tactic.withMainContext do
    let stopOff := offStx.getNat
    let g0 ← Lean.Elab.Tactic.getMainGoal
    let gOut ← AtomSep.SymExecImpl.withStepperRecDepth <| AtomSep.SymExecImpl.withDeepSliceMode do
      let cached? ← findCachedNttFactsVD? g0
      let initBaseExpr ← g0.withContext do
        let gTy := (← Lean.instantiateMVars (← g0.getType)).cleanupAnnotations
        let some (initPl, initAtomId, _, _) ← AtomSep.SymExecImpl.parseAtomPc? (gTy.getArg! 1)
          | throwError "decaps_fast_vd: bad PC"
        Pure.pure (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.LinkPlacement.atomAddr) initPl initAtomId)
      let mSeg ← g0.withContext do Lean.Meta.mkFreshExprSyntheticOpaqueMVar (← g0.getType) (← g0.getTag)
      let mut g := mSeg.mvarId!
      for _ in [0 : 64] do
        if (← AtomSep.BlockChunkImpl.isGoalAtAtomStopOff g initBaseExpr stopOff) then break
        let curOff? ← g.withContext do
          let gTy := (← Lean.instantiateMVars (← g.getType)).cleanupAnnotations
          if let some (_, _, curOff, _) ← AtomSep.SymExecImpl.parseAtomPc? (gTy.getArg! 1) then Pure.pure (some curOff) else Pure.pure none
        let some curOff := curOff? | break
        if curOff ≥ stopOff then break
        let subStop := Nat.min stopOff (curOff + 48)
        let steps := (subStop - curOff) / 4
        if steps == 0 then break
        let (gNext, stepsDone, _, _) ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.runNtt768ChunkCut
          g initBaseExpr (some subStop) steps .never cached?
        if stepsDone == 0 then break
        g ← scrubGoalRegsVD gNext
      g0.withContext do
        let prf ← Lean.instantiateMVars mSeg
        g0.assign (← (rewriteProofVD prf).run)
      Pure.pure g
    Lean.Elab.Tactic.replaceMainGoal [gOut]
  | _ => Lean.Elab.throwUnsupportedSyntax

@[local tactic balFastVDSyn]
private meta def elabBalFastVD : Lean.Elab.Tactic.Tactic
  | `(tactic| bal_fast_vd to $offStx:num) => Lean.Elab.Tactic.withMainContext do
    let g ← Lean.Elab.Tactic.getMainGoal
    let stopOff := offStx.getNat
    let gOut ← AtomSep.SymExecImpl.withStepperRecDepth <| AtomSep.SymExecImpl.withDeepSliceMode do
      let mut curGoal ← AtomSep.SymExecImpl.normGoalRegsInPlace g (etaBareFVar := false)
      let initBaseExpr ← curGoal.withContext do
        let goalTy := (← Lean.instantiateMVars (← curGoal.getType)).cleanupAnnotations
        let some (initPl, initAtomId, _, _) ← AtomSep.SymExecImpl.parseAtomPc? (goalTy.getArg! 1)
          | throwError "bal_fast_vd: bad PC"
        Pure.pure (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.LinkPlacement.atomAddr) initPl initAtomId)
      let dCache ← IO.mkRef ({} : Lean.ExprMap Lean.Expr)
      let some c ← buildCachedFastNttVD? curGoal
        | throwError "bal_fast_vd: no cached atom facts"
      let bv64Ty := AtomSep.SymExecImpl.bv64Type
      let (gPk0, pkInit) ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.packBalGoalRest? curGoal
      curGoal := gPk0
      let mut isPacked := pkInit
      for _ in [0 : 64] do
        if (← atStopOffVD curGoal stopOff) then break
        let (nextGoal, stepsDone, reachedStop, nowPacked) ← curGoal.withContext do
          let goalTy := (← Lean.instantiateMVars (← curGoal.getType)).cleanupAnnotations
          let (onExit, pc0, P0, post) := (goalTy.getArg! 0, goalTy.getArg! 1, goalTy.getArg! 2, goalTy.getArg! 3)
          let (mPcNext, mPNext) := (← Lean.Meta.mkFreshExprMVar bv64Ty, ← Lean.Meta.mkFreshExprMVar (Lean.mkConst ``AtomSep.SepProp))
          let midPost := Lean.Expr.lam `pc' bv64Ty (Lean.mkApp2 (Lean.mkConst ``AtomSep.sepConj)
            (Lean.mkApp (Lean.mkConst ``AtomSep.pure) (Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one]) bv64Ty (.bvar 0) mPcNext)) mPNext) .default
          let rawChunkTy := Lean.mkApp4 (Lean.mkConst ``AtomSep.Reaches) onExit pc0 P0 midPost
          let mChunk ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar rawChunkTy
          let mut subGoal := mChunk.mvarId!; let mut steps := 0; let mut hit := false; let mut pk := isPacked
          while steps < 48 do
            if (← atStopOffVD subGoal stopOff) then hit := true; break
            let mut steppedFast := false
            if pk then
              let sv ← Lean.saveState
              try
                subGoal ← LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper.stepDirectFast dCache subGoal c
                steppedFast := true
              catch _ => Lean.restoreState sv
            else
              let sv ← Lean.saveState
              try
                let (gRe, didRe) ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.packBalGoalRest? subGoal
                if didRe then
                  subGoal ← LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper.stepDirectFast dCache gRe c
                  pk := true; steppedFast := true
                else Lean.restoreState sv
              catch _ => Lean.restoreState sv
            if !steppedFast then
              if pk then
                subGoal ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.unpackBalGoalRest? subGoal
                pk := false
              subGoal ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.stepSingleNtt768Instr subGoal (some c.base)
            steps := steps + 1
          if (← atStopOffVD subGoal stopOff) then hit := true
          let (pcEnd, PEnd) ← subGoal.withContext do
            let endTy := (← Lean.instantiateMVars (← subGoal.getType)).cleanupAnnotations
            let (pcE, pE) := (endTy.getArg! 1, endTy.getArg! 2)
            unless (← Lean.Meta.isDefEq mPcNext pcE) && (← Lean.Meta.isDefEq mPNext pE) do
              throwError "bal_fast_vd: chunk unify failed"
            subGoal.assign (Lean.mkApp3 (Lean.mkConst ``AtomSep.Reaches.refl) onExit pcE pE)
            Pure.pure (← Lean.instantiateMVars pcE, ← Lean.instantiateMVars pE)
          let chunkPrf ← (rewriteProofVD (← Lean.instantiateMVars mChunk)).run
          let chunkTy ← Lean.instantiateMVars rawChunkTy
          let mNext ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (Lean.mkApp4 (Lean.mkConst ``AtomSep.Reaches) onExit pcEnd PEnd post)
          let cutBody := Lean.mkAppN (Lean.mkConst ``AtomSep.Reaches.cut_at) #[onExit, pc0, pcEnd, P0, PEnd, post, .bvar 0, mNext]
          curGoal.assign (Lean.mkApp (Lean.Expr.lam `_hChunk chunkTy cutBody .default) chunkPrf)
          Pure.pure (mNext.mvarId!, steps, hit, pk)
        curGoal := nextGoal; isPacked := nowPacked
        if reachedStop || stepsDone == 0 then break
      if isPacked then
        curGoal ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.unpackBalGoalRest? curGoal
      curGoal ← AtomSep.SymExecImpl.normGoalRegsInPlace curGoal (etaBareFVar := false)
      curGoal ← curGoal.withContext do
        let gTy := (← Lean.instantiateMVars (← curGoal.getType)).cleanupAnnotations
        let targetPc ← Lean.Meta.mkAppM ``HAdd.hAdd #[initBaseExpr, AtomSep.SymExecImpl.mkBv64OfNat stopOff]
        let newTy := Lean.mkApp4 (Lean.mkConst ``AtomSep.Reaches) (gTy.getArg! 0) targetPc (gTy.getArg! 2) (gTy.getArg! 3)
        curGoal.replaceTargetDefEq newTy
      Pure.pure curGoal
    Lean.Elab.Tactic.replaceMainGoal [gOut]
  | _ => Lean.Elab.throwUnsupportedSyntax

private noncomputable def fastMatchAllVD : List (List (BitVec 8)) → List (BitVec 8) → Bool
  | [], _ => true
  | s :: ss, rest =>
    match AtomSep.Process.fastMatchBytes s rest with
    | none => false
    | some rem => fastMatchAllVD ss rem

private theorem fastMatchAllVD_sound :
    ∀ (ss : List (List (BitVec 8))) (rest : List (BitVec 8)),
      fastMatchAllVD ss rest = true → ∃ tail, rest = ss.flatten ++ tail
  | [], rest, _ => ⟨rest, rfl⟩
  | s :: ss, rest, h => by
    unfold fastMatchAllVD at h
    cases hm : AtomSep.Process.fastMatchBytes s rest with
    | none => rw [hm] at h; cases h
    | some rem =>
      rw [hm] at h
      have hs := AtomSep.Process.fastMatchBytes_sound s hm
      rcases fastMatchAllVD_sound ss rem h with ⟨tail, ht⟩
      exact ⟨tail, by rw [hs, ht, List.flatten_cons, List.append_assoc]⟩

private theorem vd_all_slices :
    initZeroBytes = (decapsulateNeonAtom.bytes.drop 0xbc84).take 0x148 ∧
    loopBytes = (decapsulateNeonAtom.bytes.drop 0xbdcc).take 0x3b0 := by
  have hm : fastMatchAllVD [initZeroBytes, loopBytes]
      (AtomSep.Process.fastDropBytes 0xbc84 decapsulateNeonAtom.bytes) = true := rfl
  rcases fastMatchAllVD_sound _ _ hm with ⟨tail, htail⟩
  rw [AtomSep.Process.fastDropBytes_eq_drop] at htail
  have step : ∀ {s rest : List (BitVec 8)} {off len : Nat},
      decapsulateNeonAtom.bytes.drop off = s ++ rest →
      AtomSep.Process.fastLenBytes s = len →
      s = (decapsulateNeonAtom.bytes.drop off).take len ∧
      decapsulateNeonAtom.bytes.drop (off + len) = rest := by
    intro s rest off len h hlen
    rw [AtomSep.Process.fastLenBytes_eq_length] at hlen
    refine ⟨by rw [h, ← hlen, List.take_left], ?_⟩
    rw [← List.drop_drop, h, ← hlen, List.drop_left]
  simp only [List.flatten_cons, List.flatten_nil, List.nil_append, List.append_assoc] at htail
  obtain ⟨h0, r0⟩ := step htail (len := 0x148) rfl
  obtain ⟨h1, _⟩ := step r0 (len := 0x3b0) rfl
  exact ⟨h0, h1⟩

private theorem norel_win :
    decapsulateNeonAtom.relocs.all (fun r => decide (r.offset < 0xbc84 ∨ 0xc17c ≤ r.offset)) = true := by
  decide

private theorem norel_sub {start len : Nat}
    (hge : 0xbc84 ≤ start := by decide) (hle : start + len ≤ 0xc17c := by decide) :
    decapsulateNeonAtom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true := by
  have hw := List.all_eq_true.mp norel_win
  rw [List.all_eq_true]; intro r hr
  have h := of_decide_eq_true (hw r hr)
  exact decide_eq_true (by omega)

private theorem hsubZ_cal (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢
    CodeAtomLoaded initZeroAtom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0xbc84)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 410) (start := 0xbc84) (len := 0x148)
    vd_all_slices.1 (by decide) (by decide) (by decide)
    (by rw [decapsNeon_len]; omega) norel_sub

private theorem hsubL_cal (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢
    CodeAtomLoaded loopAtom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0xbdcc)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 411) (start := 0xbdcc) (len := 0x3b0)
    vd_all_slices.2 (by decide) (by decide) (by decide)
    (by rw [decapsNeon_len]; omega) norel_sub

set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
private theorem step_init_reencV {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64} (m28 m29 m30 m31 : BitVec 128)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hrbSp : rb0.sp = sp) (hsp : sp.toNat % 16 = 0)
    (hx8 : rb0.x8 = 0#64) (hx9 : rb0.x9 = pl.atomAddr zetasAtom.id + 134#64)
    (hx10 : rb0.x10 = sp + 0x16b0#64) (hx11 : rb0.x11 = 62209#64)
    (hx12 : rb0.x12 = 3329#64) (hx13 : rb0.x13 = sp + 0x5800#64) (hx19 : rb0.x19 = sp + 0x2ed0#64)
    (hv3 : rb0.simd.v3 = m28) (hv4 : rb0.simd.v4 = m29)
    (hv1 : rb0.simd.v1 = m30) (hv2 : rb0.simd.v2 = m31)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0xbdcc#64)
        (Decaps768LoadedCtx pl ∗
          regsOwn (outerRegs rb0 rbS' pl sp 0#64 (sp + 0x16b0#64) (sp + 0x2ed0#64) (PolyVec128 zeroPoly16)) ∗
          ptsTo (sp + 0x4d20#64) .full (leBytes128 m28) ∗ ptsTo (sp + 0x4d30#64) .full (leBytes128 m29) ∗
          ptsTo (sp + 0x4d40#64) .full (leBytes128 m30) ∗ ptsTo (sp + 0x4d50#64) .full (leBytes128 m31) ∗
          accStack13 sp (PolyVec128 zeroPoly16) ∗ poly5160Slots sp .full (PolyVec128 zeroPoly16) ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0xbc84#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb0 ∗
        ptsToUninit (sp + 0x4d20#64) 64 ∗ ptsToUninit (sp + 0x880#64) 208 ∗
        ptsToUninit (sp + 0x5160#64) 512 ∗ R) post := by
  subst hrbSp
  rw [ptsToUninit_eq_uninitSlots rb0.sp 0x4d20 16 4 (by decide),
      ptsToUninit_eq_uninitSlots rb0.sp 0x880 16 13 (by decide),
      ptsToUninit_eq_uninitSlots rb0.sp 0x5160 16 32 (by decide)]
  dsimp only [uninitSlots]; simp only [Nat.reduceAdd, AtomSep.sepConj_emp]
  refine with_decaps_subAtom (len := 0x148) (endOff := 0xbdcc) (hsubZ_cal pl) rfl fun plSub exitSub => ?_
  rw [show subAtom 410 initZeroBytes = initZeroAtom from rfl]
  bal_fast_vd to 0x148
  refine exitSub _ _ (by sep_cancel; exact Entails.refl _) ?_
  apply bind_regs_after_code2; intro rbS' hrb
  have hz0 := polyVec128_zeroPoly16
  have hrg : rbS' = outerRegs rb0 rbS' pl rb0.sp 0#64
      (rb0.sp + 0x16b0#64) (rb0.sp + 0x2ed0#64) (PolyVec128 zeroPoly16) := by
    subst hrb; unfold outerRegs; simp only [hz0, hx8, hx9, hx10, hx11, hx12, hx13, hx19]
  have hnx := hNext rbS'; rw [← hrg] at hnx
  refine Reaches.mono_pre ?_ hnx
  dsimp only [accStack13, poly5160Slots]; simp only [hz0, ← hv3, ← hv4, ← hv1, ← hv2]; sep_perm

/-! ## 2. Inner Iteration (`0x08c .. 0x1b4`) & Outer Iteration (`0x000 .. 0x3ac`) -/

set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
private theorem step_inner_iter_zptr {onExit : ProcessOutcome → Prop} {plSub pl : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp jVal lhsPtr rhsPtr zPtr : BitVec 64}
    {dqL dqR : Dfrac} (lhs rhs : Poly16) (accVecs : Fin 32 → BitVec 128)
    {c : Nat} (hc : c < 16) {R : SepProp} {post : BitVec 64 → SepProp}
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (plSub.atomAddr loopAtom.id + 0x1b4#64)
        (CodeAtomLoaded loopAtom plSub ∗
          regsOwn { innerRegs rb0 rbS' pl sp jVal lhsPtr rhsPtr
              (BitVec.ofNat 64 (32 * c) + 32#64) ((zPtr + 8#64) + 6#64) accVecs with
            pstate := subPState (BitVec.ofNat 64 (32 * c) + 32#64) 0x200#64 } ∗
          vec16PairsFrom lhsPtr dqL (PolyVec128 lhs) 0 16 ∗
          vec16PairsFrom rhsPtr dqR (PolyVec128 rhs) 0 16 ∗
          vec16PairsFrom (sp + 0x5800#64) .full (PolyVec128 (neonPolyNttMul16 lhs rhs)) 0 (c + 1) ∗
          vec16PairsFrom (sp + 0x5800#64) .full (PolyVec128 zeroPoly16) (c + 1) (16 - (c + 1)) ∗ R) post) :
    Reaches onExit (plSub.atomAddr loopAtom.id + 0x08c#64)
      (CodeAtomLoaded loopAtom plSub ∗
        regsOwn (innerRegs rb0 rbS pl sp jVal lhsPtr rhsPtr
          (BitVec.ofNat 64 (32 * c)) (zPtr + 6#64) accVecs) ∗
        ptsTo zPtr .discarded (leBytes16 (zetaTableAt (64 + 4 * c))) ∗
        ptsTo (zPtr + 2#64) .discarded (leBytes16 (zetaTableAt (64 + 4 * c + 1))) ∗
        ptsTo (zPtr + 4#64) .discarded (leBytes16 (zetaTableAt (64 + 4 * c + 2))) ∗
        ptsTo (zPtr + 6#64) .discarded (leBytes16 (zetaTableAt (64 + 4 * c + 3))) ∗
        vec16PairsFrom lhsPtr dqL (PolyVec128 lhs) 0 16 ∗
        vec16PairsFrom rhsPtr dqR (PolyVec128 rhs) 0 16 ∗
        vec16PairsFrom (sp + 0x5800#64) .full (PolyVec128 (neonPolyNttMul16 lhs rhs)) 0 c ∗
        vec16PairsFrom (sp + 0x5800#64) .full (PolyVec128 zeroPoly16) c (16 - c) ∗ R) post := by
  rw [show 16 - c = (16 - (c + 1)) + 1 by omega,
      vec16PairsFrom_succ (sp + 0x5800#64) .full (PolyVec128 zeroPoly16) c (16 - (c + 1)),
      vec16PairsFrom_split_at lhsPtr dqL (PolyVec128 lhs) hc,
      vec16PairsFrom_split_at rhsPtr dqR (PolyVec128 rhs) hc]
  unfold innerRegs outerRegs
  ntt_chunk_vd to 0x094; sym_branch hbr1
  · change (_ == 0x8000#32) = true at hbr1; rw [zetaTableAt_zext32_ne_0x8000 (by omega)] at hbr1; cases hbr1
  · ntt_chunk_vd to 0x0a0; sym_branch hbr2
    · change (_ == 0x8000#32) = true at hbr2; rw [zetaTableAt_zext32_ne_0x8000 (by omega)] at hbr2; cases hbr2
    · ntt_chunk_vd to 0x0ac; sym_branch hbr3
      · change (_ == 0x8000#32) = true at hbr3; rw [zetaTableAt_zext32_ne_0x8000 (by omega)] at hbr3; cases hbr3
      · ntt_chunk_vd to 0x0b8; sym_branch hbr4
        · change (_ == 0x8000#32) = true at hbr4; rw [zetaTableAt_zext32_ne_0x8000 (by omega)] at hbr4; cases hbr4
        · decaps_fast_vd to 0x1b4
          refine drop_discarded4 (zPtr := zPtr) (by sep_cancel; exact Entails.refl _) ?_
          apply bind_regs_after_ctx; intro rbS' hrb
          have hrg : rbS' = { innerRegs rb0 rbS' pl sp jVal lhsPtr rhsPtr
              (BitVec.ofNat 64 (32 * c) + 32#64) ((zPtr + 8#64) + 6#64) accVecs with
            pstate := subPState (BitVec.ofNat 64 (32 * c) + 32#64) 0x200#64 } := by
            subst hrb; unfold innerRegs outerRegs
            rw [show zPtr + BitVec.ofNat 64 (6 + 8) = (zPtr + 8#64) + 6#64 by rw [BitVec.add_assoc]; rfl]; rfl
          have hnx := hNext rbS'; rw [← hrg] at hnx
          refine Reaches.mono_pre ?_ hnx
          rw [vec16PairsFrom_split_at lhsPtr dqL (PolyVec128 lhs) hc,
              vec16PairsFrom_split_at rhsPtr dqR (PolyVec128 rhs) hc]
          change (CodeAtomLoaded loopAtom plSub ∗ regsOwn rbS' ∗
            ptsTo ((sp + 0x5800#64) + BitVec.ofNat 64 (32 * c)) .full
              (leBytes128 (hwNttMulOut0 _ _ _ _ _ _) ++ leBytes128 (hwNttMulOut1 _ _ _ _ _ _)) ∗ _) ⊢ _
          simp only [trunc16_zext64_16, neg32_zext64_trunc16', hwNttZetaVec_fold]
          rw [hwNttMulOut0_eq_mod lhs rhs hc, hwNttMulOut1_eq_mod lhs rhs hc,
              ← vec16PairsFrom_append1 (sp + 0x5800#64) .full (PolyVec128 (neonPolyNttMul16 lhs rhs)) 0 c]
          simp only [Nat.zero_add]; sep_perm

attribute [local irreducible] PolyVec128 neonPolyNttMul16 polyAdd16 zeroPoly16 vec16PairsFrom

set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
private theorem step_outer_iter {onExit : ProcessOutcome → Prop} {plSub pl : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp jVal lhsPtr rhsPtr : BitVec 64}
    {dqL dqR : Dfrac} (lhs rhs acc : Poly16) {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      let nextAcc := polyAdd16 acc (neonPolyNttMul16 lhs rhs)
      Reaches onExit (plSub.atomAddr loopAtom.id + 0x3ac#64)
        (CodeAtomLoaded loopAtom plSub ∗ RODataAtomLoaded zetasAtom pl ∗
          regsOwn { innerRegs rb0 rbS' pl sp (jVal + 1#64) (lhsPtr + 0x200#64) (rhsPtr + 0x200#64)
              0x200#64 ((pl.atomAddr zetasAtom.id + BitVec.ofNat 64 256) + 6#64) (PolyVec128 nextAcc) with
            pstate := subPState (jVal + 1#64) 3#64 } ∗
          ptsTo lhsPtr dqL (poly16ToBytes lhs) ∗ ptsTo rhsPtr dqR (poly16ToBytes rhs) ∗
          accStack13 sp (PolyVec128 nextAcc) ∗ ptsToUninit (sp + 0x5800#64) 512 ∗
          poly5160Slots sp .full (PolyVec128 nextAcc) ∗ R) post) :
    Reaches onExit (plSub.atomAddr loopAtom.id + 0x000#64)
      (CodeAtomLoaded loopAtom plSub ∗ RODataAtomLoaded zetasAtom pl ∗
        regsOwn (outerRegs rb0 rbS pl sp jVal lhsPtr rhsPtr (PolyVec128 acc)) ∗
        ptsTo lhsPtr dqL (poly16ToBytes lhs) ∗ ptsTo rhsPtr dqR (poly16ToBytes rhs) ∗
        accStack13 sp (PolyVec128 acc) ∗ ptsToUninit (sp + 0x5800#64) 512 ∗
        poly5160Slots sp .full (PolyVec128 acc) ∗ R) post := by
  rw [ptsToUninit_eq_uninitSlots sp 0x5800 16 32 (by decide)]
  dsimp only [uninitSlots]; simp only [Nat.reduceAdd, AtomSep.sepConj_emp]
  unfold outerRegs; bal_fast_vd to 0x08c
  have hpL : poly16ToBytes lhs = vec32ToBytes (PolyVec128 lhs) := rfl
  have hpR : poly16ToBytes rhs = vec32ToBytes (PolyVec128 rhs) := rfl
  rw [hpL, hpR, ptsTo_vec32ToBytes_eq_pairs32 lhsPtr dqL (PolyVec128 lhs),
      ptsTo_vec32ToBytes_eq_pairs32 rhsPtr dqR (PolyVec128 rhs)]
  apply bind_regs_after_ctx; intro rbS0 hrb0
  have hrg0 : rbS0 = innerRegs rb0 rbS0 pl sp (jVal + 1#64) lhsPtr rhsPtr 0#64
      ((pl.atomAddr zetasAtom.id + BitVec.ofNat 64 128) + 6#64) (PolyVec128 acc) := by
    subst hrb0; unfold innerRegs outerRegs
    rw [show pl.atomAddr zetasAtom.id + 134#64 = (pl.atomAddr zetasAtom.id + BitVec.ofNat 64 128) + 6#64 by rw [BitVec.add_assoc]; rfl]
  have ht0 := tempZero32_to_pairs (sp + 0x5800#64) (neonPolyNttMul16 lhs rhs)
  simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at ht0
  rw [hrg0]
  refine Reaches.mono_pre (mono_first (by sep_cancel; exact Entails.refl _) ht0 (by sep_perm))
    (step_dot_inner16 (loopAtom := loopAtom) (plSub := plSub) (pl := pl)
      (lhsPtr := lhsPtr) (rhsPtr := rhsPtr) (tmpPtr := sp + 0x5800#64)
      (innerOff := 0x08c#64) (brOff := 0x1b4#64) (exitOff := 0x1b8#64)
      (dqL := dqL) (dqR := dqR)
      lhs rhs (fun r off z => innerRegs rb0 r pl sp (jVal + 1#64) lhsPtr rhsPtr off z (PolyVec128 acc))
      (R := accStack13 sp (PolyVec128 acc) ∗ poly5160Slots sp .full (PolyVec128 acc) ∗ R) rbS0
      (fun c hc zPtr r R' h => step_inner_iter_zptr rb0 r lhs rhs (PolyVec128 acc) hc h)
      (fun c hc r zCur R' h => by
        unfold innerRegs outerRegs at h ⊢; sym_branch hbr
        · exact h
        · rw [bne_0x200_true_of_lt hc] at hbr; cases hbr)
      (fun r zCur R' h => by
        unfold innerRegs outerRegs at h ⊢; sym_branch hbr
        rw [show BitVec.ofNat 64 (32 * 15) + 32#64 = 0x200#64 by decide]; exact h)
      fun rbS1 => ?_)
  rw [← ptsTo_vec32ToBytes_eq_pairs32 lhsPtr dqL (PolyVec128 lhs), ← hpL,
      ← ptsTo_vec32ToBytes_eq_pairs32 rhsPtr dqR (PolyVec128 rhs), ← hpR]
  refine Reaches.mono_pre
    (mono_first (by sep_cancel; exact Entails.refl _) (vec16Pairs_to_vec32Slots (sp + 0x5800#64) _) (Entails.refl _)) ?_
  dsimp only [Decaps768Defs.vec32SlotsFrom, accStack13, poly5160Slots]
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_emp]
  unfold innerRegs outerRegs; bal_fast_vd to 0x3ac
  have hFoldTemp := vec32Slots_to_poly16 (sp + 0x5800#64) (neonPolyNttMul16 lhs rhs)
  dsimp only [Decaps768Defs.vec32SlotsFrom] at hFoldTemp
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_emp] at hFoldTemp
  refine Reaches.mono_pre (mono_first (by sep_cancel; exact Entails.refl _) hFoldTemp (Entails.refl _)) ?_
  refine reaches_forget_ptsTo (addr := sp + 0x5800#64) (bs := poly16ToBytes (neonPolyNttMul16 lhs rhs))
    (by sep_cancel; exact Entails.refl _) ?_
  rw [Decaps768Defs.poly16ToBytes_length]
  apply bind_regs_after_code2; intro rbS2 hrb2
  have hadd := simdAdd8h_comm_polyVec128 acc (neonPolyNttMul16 lhs rhs)
  have hrg2 : rbS2 = { innerRegs rb0 rbS2 pl sp (jVal + 1#64) (lhsPtr + 0x200#64) (rhsPtr + 0x200#64)
      0x200#64 ((pl.atomAddr zetasAtom.id + BitVec.ofNat 64 256) + 6#64)
      (PolyVec128 (polyAdd16 acc (neonPolyNttMul16 lhs rhs))) with pstate := subPState (jVal + 1#64) 3#64 } := by
    subst hrb2; unfold innerRegs outerRegs; simp only [hadd]
    rw [show (pl.atomAddr zetasAtom.id + BitVec.ofNat 64 256) + 6#64 = pl.atomAddr zetasAtom.id + 262#64 by rw [BitVec.add_assoc]; rfl]; rfl
  have hnx := hNext rbS2; dsimp only at hnx; rw [← hrg2] at hnx
  refine Reaches.mono_pre ?_ hnx
  dsimp only [accStack13, poly5160Slots]; simp only [← hadd]; sep_perm

/-! ## 3. Full `ReencV` 3-Way NTT Dot-Product Contract (`+0xbc84` -> `+0xc17c`) -/

set_option maxRecDepth 20000 in
theorem step_reencV_dot {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64}
    {dqT0 dqT1 dqT2 dqR0 dqR1 dqR2 : Dfrac}
    (t0 t1 t2 r0 r1 r2 : Poly16) (m28 m29 m30 m31 : BitVec 128)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hrbSp : rb0.sp = sp) (hsp : sp.toNat % 16 = 0)
    (hx8 : rb0.x8 = 0#64) (hx9 : rb0.x9 = pl.atomAddr zetasAtom.id + 134#64)
    (hx10 : rb0.x10 = sp + 0x16b0#64) (hx11 : rb0.x11 = 62209#64)
    (hx12 : rb0.x12 = 3329#64) (hx13 : rb0.x13 = sp + 0x5800#64) (hx19 : rb0.x19 = sp + 0x2ed0#64)
    (hv3 : rb0.simd.v3 = m28) (hv4 : rb0.simd.v4 = m29)
    (hv1 : rb0.simd.v1 = m30) (hv2 : rb0.simd.v2 = m31)
    (hNext : ∀ rbS' : MachineRegs,
      let dot16 := polyAdd16 (polyAdd16 (neonPolyNttMul16 t0 r0) (neonPolyNttMul16 t1 r1)) (neonPolyNttMul16 t2 r2)
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0xc17c#64)
        (Decaps768LoadedCtx pl ∗ regsOwn (reencVDotExitRegs rb0 rbS' pl sp (PolyVec128 dot16)) ∗
          ptsTo (sp + 0x4d20#64) .full (leBytes128 m28) ∗ ptsTo (sp + 0x4d30#64) .full (leBytes128 m29) ∗
          ptsTo (sp + 0x4d40#64) .full (leBytes128 m30) ∗ ptsTo (sp + 0x4d50#64) .full (leBytes128 m31) ∗
          ptsTo (sp + 0x16b0#64) dqT0 (poly16ToBytes t0) ∗ ptsTo (sp + 0x18b0#64) dqT1 (poly16ToBytes t1) ∗
          ptsTo (sp + 0x1ab0#64) dqT2 (poly16ToBytes t2) ∗
          ptsTo (sp + 0x2ed0#64) dqR0 (poly16ToBytes r0) ∗ ptsTo (sp + 0x30d0#64) dqR1 (poly16ToBytes r1) ∗
          ptsTo (sp + 0x32d0#64) dqR2 (poly16ToBytes r2) ∗
          ptsToUninit (sp + 0x880#64) 96 ∗ invNttScratch7 sp ∗ ptsToUninit (sp + 0x5800#64) 512 ∗
          ptsTo (sp + 0x5160#64) .full (poly16ToBytes dot16) ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0xbc84#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb0 ∗ ptsToUninit (sp + 0x4d20#64) 64 ∗
        ptsTo (sp + 0x16b0#64) dqT0 (poly16ToBytes t0) ∗ ptsTo (sp + 0x18b0#64) dqT1 (poly16ToBytes t1) ∗
        ptsTo (sp + 0x1ab0#64) dqT2 (poly16ToBytes t2) ∗
        ptsTo (sp + 0x2ed0#64) dqR0 (poly16ToBytes r0) ∗ ptsTo (sp + 0x30d0#64) dqR1 (poly16ToBytes r1) ∗
        ptsTo (sp + 0x32d0#64) dqR2 (poly16ToBytes r2) ∗
        ptsToUninit (sp + 0x880#64) 208 ∗ ptsToUninit (sp + 0x5800#64) 512 ∗
        ptsToUninit (sp + 0x5160#64) 512 ∗ R) post := by
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_init_reencV rb0 m28 m29 m30 m31 hrbSp hsp hx8 hx9 hx10 hx11 hx12 hx13 hx19 hv3 hv4 hv1 hv2 fun rbS0 => ?_)
  refine reaches_with_subCtx (subCtx := RODataAtomLoaded zetasAtom pl)
    (by unfold Decaps768LoadedCtx Decaps768RodataCtx; sep_cancel) ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (with_decaps_subAtom (len := 0x3b0) (endOff := 0xc17c) (hsubL_cal pl) rfl fun plSub exitSub => ?_)
  have h18 : (sp + 0x16b0#64) + 0x200#64 = sp + 0x18b0#64 := by rw [BitVec.add_assoc]; rfl
  have h1a : (sp + 0x16b0#64) + 0x400#64 = sp + 0x1ab0#64 := by rw [BitVec.add_assoc]; rfl
  have h30 : (sp + 0x2ed0#64) + 0x200#64 = sp + 0x30d0#64 := by rw [BitVec.add_assoc]; rfl
  have h32 : (sp + 0x2ed0#64) + 0x400#64 = sp + 0x32d0#64 := by rw [BitVec.add_assoc]; rfl
  refine Reaches.mono_pre (by
      rw [ite_eq_left (by decide : 0 < 3), h18, h1a, h30, h32]
      change _ ⊢ _ ∗ _ ∗ regsOwn (outerRegs rb0 rbS0 pl sp 0#64 ((sp + 0x16b0#64) + 0#64) ((sp + 0x2ed0#64) + 0#64) _) ∗ _
      rw [BitVec.add_zero, BitVec.add_zero]; sep_cancel; exact Entails.refl _)
    (step_dot_outer3 (loopAtom := loopAtom) (plSub := plSub) (pl := pl)
      (lhsBase := sp + 0x16b0#64) (rhsBase := sp + 0x2ed0#64) (tmpPtr := sp + 0x5800#64) (exitOff := 0x3b0#64)
      t0 t1 t2 r0 r1 r2
      (fun acc => accStack13 sp (PolyVec128 acc) ∗ poly5160Slots sp .full (PolyVec128 acc))
      (fun j acc r => regsOwn (if j < 3 then
          outerRegs rb0 r pl sp (BitVec.ofNat 64 j)
            ((sp + 0x16b0#64) + BitVec.ofNat 64 (0x200 * j))
            ((sp + 0x2ed0#64) + BitVec.ofNat 64 (0x200 * j)) (PolyVec128 acc)
        else reencVDotExitRegs rb0 r pl sp (PolyVec128 acc)))
      (rbS0 := rbS0)
      (fun j lhs rhs acc dqL dqR rbS R' h => by
        simp only [j.isLt, ↓reduceIte]
        refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (step_outer_iter (plSub := plSub) (pl := pl) rb0 rbS lhs rhs acc hsp fun rbS' => ?_)
        dsimp only; unfold innerRegs outerRegs
        rcases j with ⟨jv, hjv⟩
        rcases (by omega : jv = 0 ∨ jv = 1 ∨ jv = 2) with rfl | rfl | rfl
        · sym_branch hbr
          refine Reaches.mono_pre ?_ (h { rbS' with x14 := 0x200#64, x15 := (pl.atomAddr zetasAtom.id + BitVec.ofNat 64 256) + 6#64, pstate := subPState 1#64 3#64 })
          simp only [Nat.reduceAdd, Nat.reduceLT, Nat.mul_zero, Nat.mul_one, ↓reduceIte,
            BitVec.add_zero, BitVec.zero_add]
          dsimp only [outerRegs]; sep_cancel
        · sym_branch hbr
          refine Reaches.mono_pre ?_ (h { rbS' with x14 := 0x200#64, x15 := (pl.atomAddr zetasAtom.id + BitVec.ofNat 64 256) + 6#64, pstate := subPState 2#64 3#64 })
          simp only [Nat.reduceAdd, Nat.reduceLT, Nat.mul_one, Nat.reduceMul, ↓reduceIte,
            show (1#64 + 1#64 : BitVec 64) = 2#64 from rfl]
          dsimp only [outerRegs]
          rw [show ((sp + 0x16b0#64) + 0x200#64) + 0x200#64 = (sp + 0x16b0#64) + 0x400#64 by rw [BitVec.add_assoc]; rfl,
              show ((sp + 0x2ed0#64) + 0x200#64) + 0x200#64 = (sp + 0x2ed0#64) + 0x400#64 by rw [BitVec.add_assoc]; rfl]; sep_cancel
        · sym_branch hbr
          refine Reaches.mono_pre ?_ (h rbS')
          simp only [Nat.reduceAdd, Nat.reduceLT, Nat.reduceMul, ↓reduceIte,
            show (2#64 + 1#64 : BitVec 64) = 3#64 from rfl]
          dsimp only [reencVDotExitRegs, innerRegs, outerRegs]
          rw [show ((sp + 0x16b0#64) + 0x400#64) + 0x200#64 = sp + 0x1cb0#64 by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl,
              show ((sp + 0x2ed0#64) + 0x400#64) + 0x200#64 = sp + 0x34d0#64 by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]; sep_cancel)
      fun rbS3 => ?_)
  simp only [Nat.reduceLT, ↓reduceIte]
  refine exitSub _ _ (by dsimp only [loopAtom]; sep_cancel; exact Entails.refl _) ?_
  let dot16 := polyAdd16 (polyAdd16 (neonPolyNttMul16 t0 r0) (neonPolyNttMul16 t1 r1)) (neonPolyNttMul16 t2 r2)
  refine Reaches.mono_pre
    (mono_first (by sep_cancel; exact Entails.refl _) (ptsTo_of_poly5160Slots sp .full (PolyVec128 dot16)) (Entails.refl _)) ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (reclaim_accStack13_raw (sp := sp) (PolyVec128 dot16) ?_)
  refine Reaches.mono_pre ?_ (hNext rbS3)
  dsimp only [poly16ToBytes]; unfold invNttScratch7
  rw [h18, h1a, h30, h32]
  refine Entails.trans (by sep_perm : _ ⊢ (Decaps768LoadedCtx pl ∗ RODataAtomLoaded zetasAtom pl) ∗ _) ?_
  exact Entails.trans (AtomSep.sepConj_mono (AtomSep.sepConj_elim_left _ _) (Entails.refl _)) (by sep_perm)

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencVDot
