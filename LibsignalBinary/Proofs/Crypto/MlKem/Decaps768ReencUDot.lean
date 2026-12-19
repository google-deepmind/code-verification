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
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttStep
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DotBase
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUInvNtt12
meta import Lean
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUInvNtt12

/-!
# Per-Row 3-Way NTT Dot Product `[0x9af8 .. 0x9e54]` (`Decaps768ReencUDot`)

Proves `step_reencU_dot_row` (`+0x9af8 -> +0x9e54`) via `Decaps768DotBase` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUDot

open Arm64 (leBytes16 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp Entails MachineRegs Reaches subPState regsOwn ptsTo ptsToUninit)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (Poly16 neonPolyNttMul16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16 PolyVec128)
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
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure (
  hwNttMulOut0 hwNttMulOut1 zeroPoly16 simdAdd8h_comm_polyVec128
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DotBase (
  bind_regs_after_ctx bind_regs_after_code2 drop_discarded4
  zetaTableAt_zext32_ne_0x8000 trunc16_zext64_16 neg32_zext64_trunc16' hwNttZetaVec_fold
  mono_first hwNttMulOut0_eq_mod hwNttMulOut1_eq_mod
  vec16PairsFrom_succ vec16PairsFrom_append1 vec16PairsFrom_split_at
  vec16Pairs_to_vec32Slots vec32Slots_to_poly16 poly16_to_vec32Slots
  bne_0x200_true_of_lt tempZero32_to_pairs step_dot_inner16 step_dot_outer3
)

@[expose] def outerRegs (rb0 rbS : MachineRegs) (pl : LinkPlacement)
    (sp uAddr aRowAddr x11Val jOff aPtr : BitVec 64) : MachineRegs :=
  { rb0 with
    sp := sp, x0 := rbS.x0, x1 := pl.atomAddr zetasAtom.id + 134#64,
    x2 := rbS.x2, x3 := rbS.x3, x4 := rbS.x4, x5 := rbS.x5, x6 := rbS.x6, x7 := rbS.x7,
    x9 := aPtr, x11 := x11Val, x13 := rbS.x13, x14 := sp + 0x4b60#64,
    x15 := 62209#64, x16 := 3329#64, x17 := sp + 0x2ed0#64, x20 := sp + 0x5800#64,
    x26 := uAddr, x27 := jOff, x28 := aRowAddr, x30 := rbS.x30,
    pstate := rbS.pstate, fpsr := rbS.fpsr,
    simd := { rb0.simd with
      v0 := 0#128, v1 := rbS.simd.v1, v2 := rbS.simd.v2, v3 := rbS.simd.v3, v4 := rbS.simd.v4,
      v5 := rbS.simd.v5, v6 := rbS.simd.v6, v7 := rbS.simd.v7, v16 := rbS.simd.v16,
      v17 := rbS.simd.v17, v18 := rbS.simd.v18, v19 := rbS.simd.v19, v20 := rbS.simd.v20, v21 := rbS.simd.v21 } }

@[expose] def innerRegs (rb0 rbS : MachineRegs) (pl : LinkPlacement)
    (sp uAddr aRowAddr x11Val jOffNext aPtr rPtr innerOff zCur : BitVec 64) : MachineRegs :=
  { outerRegs rb0 rbS pl sp uAddr aRowAddr x11Val jOffNext aPtr with
    x0 := rPtr, x13 := zCur, x30 := innerOff,
    simd := { (outerRegs rb0 rbS pl sp uAddr aRowAddr x11Val jOffNext aPtr).simd with
      v16 := if innerOff = 0#64 then rbS.simd.v16 else dup8x16 3329#16,
      v18 := if innerOff = 0#64 then rbS.simd.v18 else dup8x16 62209#16 } }

private inductive VerifyBsUD where
  | err
  | ok (bs : List (BitVec 8))

private noncomputable def fastVerifyNoRelUD :
    AtomSep.ObjLink.CodeWordTree → Nat → List (BitVec 8) → VerifyBsUD :=
  @AtomSep.ObjLink.CodeWordTree.rec (fun _ => Nat → List (BitVec 8) → VerifyBsUD)
    (fun span bs => @Bool.rec (fun _ => VerifyBsUD) .err (.ok bs) (Nat.beq span 0))
    (fun w? span bs =>
      @Bool.rec (fun _ => VerifyBsUD) .err
        (@List.rec (BitVec 8) (fun _ => VerifyBsUD) .err
          (fun b0 bs1 _ => @List.rec (BitVec 8) (fun _ => VerifyBsUD) .err
            (fun b1 bs2 _ => @List.rec (BitVec 8) (fun _ => VerifyBsUD) .err
              (fun b2 bs3 _ => @List.rec (BitVec 8) (fun _ => VerifyBsUD) .err
                (fun b3 bs' _ =>
                  @Option.rec (BitVec 32) (fun _ => VerifyBsUD) .err
                    (fun w =>
                      @Bool.rec (fun _ => VerifyBsUD) .err (.ok bs')
                        (Nat.beq
                          (Nat.add b0.toFin.val
                            (Nat.mul 256 (Nat.add b1.toFin.val
                              (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val))))))
                          w.toFin.val))
                    w?) bs3) bs2) bs1) bs)
        (Nat.beq span 1))
    (fun w span bs =>
      @Bool.rec (fun _ => VerifyBsUD) .err
        (@List.rec (BitVec 8) (fun _ => VerifyBsUD) .err
          (fun b0 bs1 _ => @List.rec (BitVec 8) (fun _ => VerifyBsUD) .err
            (fun b1 bs2 _ => @List.rec (BitVec 8) (fun _ => VerifyBsUD) .err
              (fun b2 bs3 _ => @List.rec (BitVec 8) (fun _ => VerifyBsUD) .err
                (fun b3 bs' _ =>
                  @Bool.rec (fun _ => VerifyBsUD) .err (.ok bs')
                    (Nat.beq
                      (Nat.add b0.toFin.val
                        (Nat.mul 256 (Nat.add b1.toFin.val
                          (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val))))))
                      w.toFin.val)) bs3) bs2) bs1) bs)
        (Nat.beq span 1))
    (fun half _ _ ihl ihr span bs =>
      @Bool.rec (fun _ => VerifyBsUD) .err
        (@VerifyBsUD.rec (fun _ => VerifyBsUD) .err (fun bs1 => ihr (Nat.sub span half) bs1) (ihl half bs))
        (Nat.ble half span))

private theorem shift8_or_eq_add_ud (a b : Nat) (hb : b < 256) :
    a <<< 8 ||| b = a * 256 + b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, show a * 256 + b = 2 ^ 8 * a + b by omega,
      Nat.testBit_two_pow_mul_add a (show b < 2 ^ 8 by omega) i]
  by_cases hi : i < 8
  · simp [hi, show ¬(i ≥ 8) by omega]
  · have hb0 : b.testBit i = false := Nat.testBit_lt_two_pow (by
      have hpow : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      omega)
    simp [hi, show i ≥ 8 by omega, hb0]

private theorem fastWordEq_ud (b0 b1 b2 b3 : BitVec 8) (w : BitVec 32) :
    Nat.beq
      (Nat.add b0.toFin.val (Nat.mul 256 (Nat.add b1.toFin.val
        (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val))))))
      w.toFin.val = ((b3 ++ b2 ++ b1 ++ b0) == w) := by
  have hval : (b3 ++ b2 ++ b1 ++ b0).toNat =
      b0.toFin.val + 256 * (b1.toFin.val + 256 * (b2.toFin.val + 256 * b3.toFin.val)) := by
    simp only [BitVec.toNat_append]
    rw [shift8_or_eq_add_ud _ _ b2.isLt, shift8_or_eq_add_ud _ _ b1.isLt, shift8_or_eq_add_ud _ _ b0.isLt]
    change _ = b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)); omega
  change Nat.beq _ w.toNat = ((b3 ++ b2 ++ b1 ++ b0) == w)
  have hbeq : ((b3 ++ b2 ++ b1 ++ b0) == w) = Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat := by
    cases h : ((b3 ++ b2 ++ b1 ++ b0) == w)
    · symm; cases hb : Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat
      · rfl
      · have heq := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true hb); subst heq; simp at h
    · symm; rw [beq_iff_eq] at h; subst h; exact Nat.beq_refl _
  rw [hbeq, hval]; rfl

private theorem fastVerifyNoRelUD_sound :
    ∀ (t : AtomSep.ObjLink.CodeWordTree) (span off : Nat) (bs bs' : List (BitVec 8)),
      fastVerifyNoRelUD t span bs = .ok bs' →
      AtomSep.ObjLink.verifyCodeWordTreeFor AtomSep.ObjLink.arm64RelocArch t span off bs [] = some (bs', [])
  | .empty, 0, _, _, _, h => by cases h; rfl
  | .empty, _ + 1, _, _, _, h => by cases h
  | .leaf _, 0, _, _, _, h => by cases h
  | .leaf _, _ + 2, _, _, _, h => by cases h
  | .leaf w?, 1, off, bs, bs', h => by
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩ <;> try (cases h)
    cases w? with
    | none => cases h
    | some w =>
      change @Bool.rec (fun _ => VerifyBsUD) .err (.ok rest) (Nat.beq _ w.toFin.val) = .ok bs' at h
      rw [fastWordEq_ud] at h
      cases hq : ((b3 ++ b2 ++ b1 ++ b0) == w) <;> simp [hq] at h
      subst h
      unfold AtomSep.ObjLink.verifyCodeWordTreeFor AtomSep.ObjLink.dropRelocsLtFor AtomSep.ObjLink.noRelocAtHeadFor
      simp [hq]
  | .relocLeaf _, 0, _, _, _, h => by cases h
  | .relocLeaf _, _ + 2, _, _, _, h => by cases h
  | .relocLeaf w, 1, _, bs, bs', h => by
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩ <;> try (cases h)
    change @Bool.rec (fun _ => VerifyBsUD) .err (.ok rest) (Nat.beq _ w.toFin.val) = .ok bs' at h
    rw [fastWordEq_ud] at h
    cases hq : ((b3 ++ b2 ++ b1 ++ b0) == w) <;> simp [hq] at h
    subst h
    unfold AtomSep.ObjLink.verifyCodeWordTreeFor
    simp [hq]
  | .branch half l r, span, off, bs, bs', h => by
    change @Bool.rec (fun _ => VerifyBsUD) .err
      (@VerifyBsUD.rec (fun _ => VerifyBsUD) .err (fun bs1 => fastVerifyNoRelUD r (Nat.sub span half) bs1)
        (fastVerifyNoRelUD l half bs)) (Nat.ble half span) = .ok bs' at h
    cases hle : Nat.ble half span
    · rw [hle] at h; cases h
    · rw [hle] at h
      have hle' : half ≤ span := Nat.ble_eq.mp hle
      cases hl : fastVerifyNoRelUD l half bs with
      | err => rw [hl] at h; cases h
      | ok bs1 =>
        rw [hl] at h
        unfold AtomSep.ObjLink.verifyCodeWordTreeFor
        simp only [hle', ↓reduceIte, fastVerifyNoRelUD_sound l half off bs bs1 hl]
        exact fastVerifyNoRelUD_sound r (span - half) (off + 4 * half) bs1 bs' h

private theorem fastVerifyNoRelUDValid_sound
    (tree : AtomSep.ObjLink.CodeWordTree) (atom : AtomSep.ObjLink.CodeAtom) (nWords : Nat)
    (halign : (Nat.max atom.align 4 % 4 == 0) = true)
    (hnorel : atom.relocs = [])
    (h : (@VerifyBsUD.rec (fun _ => Bool) false (fun _ => true)
           (fastVerifyNoRelUD tree nWords atom.bytes)) = true) :
    tree.Valid atom nWords = true := by
  unfold AtomSep.ObjLink.CodeWordTree.Valid AtomSep.ObjLink.CodeWordTree.ValidFor
  change ((Nat.max atom.align 4 % 4 == 0 &&
      AtomSep.ObjLink.relocsSortedFromFor AtomSep.ObjLink.arm64RelocArch 0 atom.relocs &&
      (AtomSep.ObjLink.verifyCodeWordTreeFor AtomSep.ObjLink.arm64RelocArch tree nWords 0
        atom.bytes atom.relocs).isSome) = true)
  cases hv : fastVerifyNoRelUD tree nWords atom.bytes with
  | err => rw [hv] at h; cases h
  | ok bs' =>
    rw [hnorel, fastVerifyNoRelUD_sound tree nWords 0 atom.bytes bs' hv]
    simp_all [AtomSep.ObjLink.relocsSortedFromFor]

local elab "#derive_wtree_norel_ud" id:ident : command => do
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
  let okPrf := Lean.mkAppN (Lean.mkConst ``fastVerifyNoRelUDValid_sound)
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

private def hdrBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x9af8 0x0010
private def loopBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x9b08 0x034c

private def hdrAtom : CodeAtom := subAtom 640 hdrBytes
private def loopAtom : CodeAtom := subAtom 641 loopBytes
#derive_wtree_norel_ud hdrAtom
#derive_wtree_norel_ud loopAtom

private theorem fast_len_eq_ud {xs : List (BitVec 8)} {n : Nat}
    (h : AtomSep.Process.fastLenBytes xs = n) : xs.length = n := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; exact h

private inductive FastBytePhaseUD where
  | s0 | s1 (b0 : Nat) | s2 (b0 b1 : Nat) | s3 (b0 b1 b2 : Nat)

private noncomputable def fastNttLookupUD :
    LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree → Nat → Nat :=
  @LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.rec (fun _ => Nat → Nat)
    (fun w _ => w.toFin.val)
    (fun _ _ ihE ihO idx =>
      @Bool.rec (fun _ => Nat) (ihO (Nat.div idx 2)) (ihE (Nat.div idx 2)) (Nat.beq (Nat.mod idx 2) 0))

private theorem fastNttLookupUD_eq :
    ∀ (t : LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree) (idx : Nat),
      fastNttLookupUD t idx = (t.lookup idx).toFin.val
  | .leaf _, _ => rfl
  | .node even odd, idx => by
    change @Bool.rec (fun _ => Nat) (fastNttLookupUD odd (Nat.div idx 2)) (fastNttLookupUD even (Nat.div idx 2))
      (Nat.beq (Nat.mod idx 2) 0) = _
    dsimp only [LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.lookup]
    cases h : Nat.beq (Nat.mod idx 2) 0
    · have h' : (idx % 2 == 0) = false := h; rw [h']; exact fastNttLookupUD_eq odd (idx / 2)
    · have h' : (idx % 2 == 0) = true := h; rw [h']; exact fastNttLookupUD_eq even (idx / 2)

private noncomputable def fastCheckNttWTreeUD
    (t : LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree) :
    List (BitVec 8) → FastBytePhaseUD → Nat → Bool :=
  @List.rec (BitVec 8) (fun _ => FastBytePhaseUD → Nat → Bool)
    (fun _ _ => true)
    (fun b _ ih phase base =>
      @FastBytePhaseUD.rec (fun _ => Bool)
        (ih (.s1 b.toFin.val) base)
        (fun b0 => ih (.s2 b0 b.toFin.val) base)
        (fun b0 b1 => ih (.s3 b0 b1 b.toFin.val) base)
        (fun b0 b1 b2 =>
          @Bool.rec (fun _ => Bool) false (ih .s0 (Nat.succ base))
            (Nat.beq (Nat.add b0 (Nat.mul 256 (Nat.add b1 (Nat.mul 256 (Nat.add b2 (Nat.mul 256 b.toFin.val))))))
              (fastNttLookupUD t base)))
        phase)

private theorem fastCheckNttWTreeUD_eq
    (t : LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree) :
    ∀ (bs : List (BitVec 8)) (base : Nat),
      fastCheckNttWTreeUD t bs .s0 base =
        LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.checkWordTree bs base t
  | b0 :: b1 :: b2 :: b3 :: rest, base => by
    change @Bool.rec (fun _ => Bool) false (fastCheckNttWTreeUD t rest .s0 (Nat.succ base))
      (Nat.beq (Nat.add b0.toFin.val (Nat.mul 256 (Nat.add b1.toFin.val
        (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val)))))) (fastNttLookupUD t base)) = _
    dsimp only [LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.checkWordTree]
    rw [fastNttLookupUD_eq, fastWordEq_ud]
    cases ((b3 ++ b2 ++ b1 ++ b0) == t.lookup base)
    · rfl
    · simp only [Bool.true_and]; exact fastCheckNttWTreeUD_eq t rest (base + 1)
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ => rfl

private theorem fastCheckNttWTreeUD_sound
    {t : LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree} {bs : List (BitVec 8)}
    (h : fastCheckNttWTreeUD t bs .s0 0 = true) :
    LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.checkWordTree bs 0 t = true := by
  rw [← fastCheckNttWTreeUD_eq]; exact h

private meta partial def buildNttWTreeExprUD (words : Array Lean.Expr) : Lean.Expr :=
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
      (buildNttWTreeExprUD evens) (buildNttWTreeExprUD odds)

private meta partial def extractWordsFromNttTreeUD (t : Lean.Expr) : Array Lean.Expr :=
  let tc := t.cleanupAnnotations
  if tc.isAppOfArity ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.leaf 1 then #[tc.getArg! 0]
  else if tc.isAppOfArity ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.node 2 then
    let ev := extractWordsFromNttTreeUD (tc.getArg! 0)
    let od := extractWordsFromNttTreeUD (tc.getArg! 1)
    Id.run do
      let mut res : Array Lean.Expr := Array.mkEmpty (ev.size + od.size)
      for i in [0 : ev.size] do
        res := res.push ev[i]!
        if i < od.size then res := res.push od[i]!
      return res
  else #[]

local syntax (name := deriveNttCachedUDSyn) "#derive_ntt_cached_ud " ident : command

@[local command_elab deriveNttCachedUDSyn]
private meta def elabDeriveNttCachedUD : Lean.Elab.Command.CommandElab
  | `(#derive_ntt_cached_ud $id:ident) => do
    let atomDeclName ← Lean.Elab.Command.liftCoreM (Lean.Elab.realizeGlobalConstNoOverloadWithInfo id)
    let atomExpr := Lean.mkConst atomDeclName
    let bytesExpr := Lean.mkApp (Lean.mkConst ``AtomSep.ObjLink.CodeAtom.bytes) atomExpr
    let (n, treeE) ← Lean.Elab.Command.liftCoreM do
      Lean.withoutExporting do
        Lean.Meta.MetaM.run' do
          let mut cur ← Lean.Meta.whnf bytesExpr
          let mut byteVals : Array Nat := #[]
          while cur.isAppOfArity ``List.cons 3 do
            let some b ← AtomSep.SymExecImpl.evalClosedBitVecNat? 8 (cur.getArg! 1)
              | throwError "derive_ntt_cached_ud: non-literal byte"
            byteVals := byteVals.push b.toNat
            cur ← Lean.Meta.whnf (cur.getArg! 2)
          let n := byteVals.size; let nWords := n / 4
          let mut wLits : Array Lean.Expr := Array.mkEmpty nWords
          for k in [0 : nWords] do
            let wNat := byteVals[4 * k]! ||| (byteVals[4 * k + 1]! <<< 8) |||
              (byteVals[4 * k + 2]! <<< 16) ||| (byteVals[4 * k + 3]! <<< 24)
            wLits := wLits.push (Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 32) (Lean.mkNatLit wNat))
          return (n, buildNttWTreeExprUD wLits)
    let env ← Lean.getEnv; let curNs ← Lean.getCurrNamespace
    let userDeclName := (Lean.privateToUserName? atomDeclName).getD atomDeclName
    let baseFull := curNs ++ Lean.Name.mkSimple userDeclName.getString!
    let tNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_wtree")
    let cNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_wtree_ok")
    let lNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_len_symm")
    let aNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_align")
    Lean.Elab.Command.liftCoreM do
      Lean.withExporting (isExporting := false) do
        Lean.addDecl (.defnDecl (Lean.mkDefinitionValEx tNm []
          (Lean.mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree) treeE (.regular 0) .safe [tNm]))
        Lean.enableRealizationsForConst tNm
        let tConst := Lean.mkConst tNm
        let chkTy := Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one]) (Lean.mkConst ``Bool)
          (Lean.mkApp3 (Lean.mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.checkWordTree) bytesExpr (Lean.mkNatLit 0) tConst)
          (Lean.mkConst ``Bool.true)
        let chkPrf := Lean.mkAppN (Lean.mkConst ``fastCheckNttWTreeUD_sound)
          #[tConst, bytesExpr, Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)]
        Lean.addDecl (.thmDecl { name := cNm, levelParams := [], type := chkTy, value := chkPrf })
        Lean.enableRealizationsForConst cNm
        let lenExpr := Lean.mkApp2 (Lean.mkConst ``List.length [Lean.Level.zero])
          (Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 8)) bytesExpr
        let lenSymmTy := Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit n) lenExpr
        let hLenFwd := Lean.mkAppN (Lean.mkConst ``fast_len_eq_ud)
          #[bytesExpr, Lean.mkNatLit n, Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit n)]
        let lenSymmPrf := Lean.mkAppN (Lean.mkConst ``Eq.symm [Lean.Level.one])
          #[Lean.mkConst ``Nat, lenExpr, Lean.mkNatLit n, hLenFwd]
        Lean.addDecl (.thmDecl { name := lNm, levelParams := [], type := lenSymmTy, value := lenSymmPrf })
        Lean.enableRealizationsForConst lNm
        let alignTy ← Lean.Meta.MetaM.run' do
          Lean.Meta.mkEq
            (← Lean.Meta.mkAppM ``HMod.hMod #[
              ← Lean.Meta.mkAppM ``Nat.max #[Lean.mkApp (Lean.mkConst ``AtomSep.ObjLink.CodeAtom.align) atomExpr, Lean.mkNatLit 4],
              Lean.mkNatLit 4])
            (Lean.mkNatLit 0)
        let alignPrf := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit 0)
        Lean.addDecl (.thmDecl { name := aNm, levelParams := [], type := alignTy, value := alignPrf })
        Lean.enableRealizationsForConst aNm
  | _ => Lean.Elab.throwUnsupportedSyntax

set_option maxRecDepth 8192 in #derive_ntt_cached_ud hdrAtom
set_option maxRecDepth 8192 in #derive_ntt_cached_ud loopAtom

private meta def buildCachedAtomUD? (mvarId : Lean.MVarId) :
    Lean.MetaM (Option LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.CachedAtomFacts) :=
  mvarId.withContext do
    let gTy := (← Lean.instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless gTy.isAppOfArity ``AtomSep.Reaches 4 do return none
    let pC := (gTy.getArg! 2).cleanupAnnotations
    unless pC.isAppOfArity ``AtomSep.sepConj 2 do return none
    let ctxC := (pC.getArg! 0).cleanupAnnotations
    unless ctxC.isAppOfArity ``CodeAtomLoaded 2 do return none
    let some atomDeclName := (ctxC.getArg! 0).cleanupAnnotations.constName? | return none
    let env ← Lean.getEnv; let curNs ← Lean.getCurrNamespace
    let userDeclName := (Lean.privateToUserName? atomDeclName).getD atomDeclName
    let baseFull := curNs ++ Lean.Name.mkSimple userDeclName.getString!
    let tNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_wtree")
    let cNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_wtree_ok")
    let lNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_len_symm")
    let aNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_align")
    let some (.defnInfo ti) := env.find? tNm | return none
    unless env.contains cNm && env.contains lNm && env.contains aNm do return none
    let atomExpr := Lean.mkConst atomDeclName
    let bytesExpr := Lean.mkApp (Lean.mkConst ``AtomSep.ObjLink.CodeAtom.bytes) atomExpr
    let wordLits := extractWordsFromNttTreeUD ti.value
    return some {
      atomExpr := atomExpr, bytesExpr := bytesExpr, atomLen := wordLits.size * 4,
      hAtomLenSymm := Lean.mkConst lNm, hAlignAtom := Lean.mkConst aNm,
      wordTree? := some (Lean.mkConst tNm, Lean.mkConst cNm, wordLits)
    }

private meta def rewriteDecodeFastCoreUD? (e : Lean.Expr) : Lean.MetaM (Option Lean.Expr) := do
  let fn := e.getAppFn
  let some nm := fn.constName? | return none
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
  return none

private meta partial def rewriteProofUD (e : Lean.Expr) :
    Lean.MonadCacheT Lean.ExprStructEq Lean.Expr Lean.MetaM Lean.Expr :=
  Lean.checkCache (⟨e⟩ : Lean.ExprStructEq) fun _ => do
    if let some prf ← rewriteDecodeFastCoreUD? e then return prf
    if e.isAppOfArity ``of_decide_eq_true 3 then
      let p := (e.getArg! 0).cleanupAnnotations
      if p.isAppOfArity ``LE.le 4 && (p.getArg! 0).cleanupAnnotations.isConstOf ``Nat then
        let a := p.getArg! 2; let b := p.getArg! 3
        if !a.hasLooseBVars && !b.hasLooseBVars then
          return Lean.mkApp3 (Lean.mkConst ``Nat.le_of_ble_eq_true) a b
            (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
    match e with
    | .app f a => return e.updateApp! (← rewriteProofUD f) (← rewriteProofUD a)
    | .lam _ t b _ => return e.updateLambdaE! t (← rewriteProofUD b)
    | .letE _ t v b _ => return e.updateLetE! t (← rewriteProofUD v) (← rewriteProofUD b)
    | .mdata _ b => return e.updateMData! (← rewriteProofUD b)
    | _ => return e

private meta def gprNamesUD : Array Lean.Name := #[
  ``Arm64.Reg.x0, ``Arm64.Reg.x1, ``Arm64.Reg.x2, ``Arm64.Reg.x3, ``Arm64.Reg.x4,
  ``Arm64.Reg.x5, ``Arm64.Reg.x6, ``Arm64.Reg.x7, ``Arm64.Reg.x8, ``Arm64.Reg.x9,
  ``Arm64.Reg.x10, ``Arm64.Reg.x11, ``Arm64.Reg.x12, ``Arm64.Reg.x13, ``Arm64.Reg.x14,
  ``Arm64.Reg.x15, ``Arm64.Reg.x16, ``Arm64.Reg.x17, ``Arm64.Reg.x18, ``Arm64.Reg.x19,
  ``Arm64.Reg.x20, ``Arm64.Reg.x21, ``Arm64.Reg.x22, ``Arm64.Reg.x23, ``Arm64.Reg.x24,
  ``Arm64.Reg.x25, ``Arm64.Reg.x26, ``Arm64.Reg.x27, ``Arm64.Reg.x28, ``Arm64.Reg.x29,
  ``Arm64.Reg.x30, ``Arm64.Reg.sp]

private meta def resolveGprIdxUD? (r : Lean.Expr) : Lean.MetaM (Option Nat) := do
  let rc := r.cleanupAnnotations
  if rc.isConstOf ``Arm64.Reg.xzr then return some 31
  if let some nm := rc.constName? then
    if let some i := gprNamesUD.idxOf? nm then
      if i < 31 then return some i
  if rc.isAppOfArity ``Arm64.Reg.fromZRBits 1 then
    if let some bv ← AtomSep.SymExecImpl.evalClosedBitVecNat? 5 (rc.getArg! 0) then
      return some bv.toNat
  return none

private meta partial def scrubExprUDM (e : Lean.Expr) :
    Lean.MonadCacheT Lean.ExprStructEq Lean.Expr Lean.MetaM Lean.Expr :=
  Lean.checkCache { val := e : Lean.ExprStructEq } fun _ => do
    let c := e.cleanupAnnotations
    if c.isAppOfArity ``AtomSep.MachineRegs.readReg64 2 then
      let rb ← scrubExprUDM (c.getArg! 0); let reg := c.getArg! 1; let rbc := rb.cleanupAnnotations
      if rbc.isAppOfArity ``AtomSep.MachineRegs.mk 35 then
        if let some idx ← (resolveGprIdxUD? reg : Lean.MetaM _) then
          if idx == 31 then return AtomSep.SymExecImpl.mkBv64OfNat 0
          if idx < 31 then return rbc.getArg! idx
      return Lean.mkApp2 c.getAppFn rb reg
    if c.isAppOfArity ``AtomSep.MachineRegs.readReg32 2 then
      let rb ← scrubExprUDM (c.getArg! 0); let reg := c.getArg! 1; let rbc := rb.cleanupAnnotations
      if rbc.isAppOfArity ``AtomSep.MachineRegs.mk 35 then
        if let some idx ← (resolveGprIdxUD? reg : Lean.MetaM _) then
          if idx == 31 then return Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 32) (Lean.mkNatLit 0)
          if idx < 31 then
            let v64 := rbc.getArg! idx
            if let some bv ← (AtomSep.SymExecImpl.evalClosedBitVecNat? 64 v64 : Lean.MetaM _) then
              return Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 32) (Lean.mkNatLit (bv.toNat % (2 ^ 32)))
            return Lean.mkApp3 (Lean.mkConst ``BitVec.truncate) (Lean.mkNatLit 64) (Lean.mkNatLit 32) v64
      return Lean.mkApp2 c.getAppFn rb reg
    if c.isAppOfArity ``BitVec.truncate 3 || c.isAppOfArity ``BitVec.zeroExtend 3 || c.isAppOfArity ``BitVec.setWidth 3 then
      let wIn := c.getArg! 0; let wOut := c.getArg! 1; let inner ← scrubExprUDM (c.getArg! 2)
      if let (some nIn, some nOut) := (← (AtomSep.SymExecImpl.evalClosedNat? wIn : Lean.MetaM _), ← (AtomSep.SymExecImpl.evalClosedNat? wOut : Lean.MetaM _)) then
        if let some bv ← (AtomSep.SymExecImpl.evalClosedBitVecNat? nIn inner : Lean.MetaM _) then
          let vOut := bv.toNat % (2 ^ nOut)
          if nOut == 64 then return AtomSep.SymExecImpl.mkBv64OfNat vOut
          return Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit nOut) (Lean.mkNatLit vOut)
      return Lean.mkApp3 c.getAppFn wIn wOut inner
    match e with
    | .app fn arg =>
      let fn' ← scrubExprUDM fn; let arg' ← scrubExprUDM arg
      if fn' == fn && arg' == arg then return e else return Lean.mkApp fn' arg'
    | _ => return e

private meta def scrubGoalRegsUD (mvarId : Lean.MVarId) : Lean.MetaM Lean.MVarId :=
  mvarId.withContext do
    let goalTy := (← Lean.instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``AtomSep.Reaches 4 do return mvarId
    let (onExit, pcRaw, preRaw, post) := (goalTy.getArg! 0, goalTy.getArg! 1, (goalTy.getArg! 2).cleanupAnnotations, goalTy.getArg! 3)
    unless preRaw.isAppOfArity ``AtomSep.sepConj 2 do return mvarId
    let ctx := preRaw.getArg! 0; let rest1 := (preRaw.getArg! 1).cleanupAnnotations
    unless rest1.isAppOfArity ``AtomSep.sepConj 2 && (rest1.getArg! 0).cleanupAnnotations.isAppOfArity ``AtomSep.regsOwn 1 do return mvarId
    let rbRaw := (rest1.getArg! 0).cleanupAnnotations.getArg! 0; let rTail := rest1.getArg! 1
    let rbClean ← (scrubExprUDM rbRaw).run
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

local syntax (name := nttChunkUDSyn) "ntt_chunk_ud" " to " num : tactic
local syntax (name := decapsFastUDSyn) "decaps_fast_ud" " to " num : tactic
local syntax (name := uRawUDSyn) "u_raw_ud" " to " num : tactic

@[local tactic nttChunkUDSyn]
private meta def elabNttChunkUD : Lean.Elab.Tactic.Tactic
  | `(tactic| ntt_chunk_ud to $offStx:num) => Lean.Elab.Tactic.withMainContext do
    let stopOff := offStx.getNat
    let g0 ← Lean.Elab.Tactic.getMainGoal
    let gOut ← AtomSep.SymExecImpl.withStepperRecDepth <| AtomSep.SymExecImpl.withDeepSliceMode do
      let cached? ← buildCachedAtomUD? g0
      let initBaseExpr ← g0.withContext do
        let gTy := (← Lean.instantiateMVars (← g0.getType)).cleanupAnnotations
        let some (initPl, initAtomId, _, _) ← AtomSep.SymExecImpl.parseAtomPc? (gTy.getArg! 1)
          | throwError "ntt_chunk_ud: bad PC"
        Pure.pure (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.LinkPlacement.atomAddr) initPl initAtomId)
      let mSeg ← g0.withContext do Lean.Meta.mkFreshExprSyntheticOpaqueMVar (← g0.getType) (← g0.getTag)
      let (gNext, _, _, _) ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.runNtt768ChunkCut
        mSeg.mvarId! initBaseExpr (some stopOff) 4 .never cached?
      g0.withContext do
        let prf ← Lean.instantiateMVars mSeg
        g0.assign (← (rewriteProofUD prf).run)
      Pure.pure gNext
    Lean.Elab.Tactic.replaceMainGoal [gOut]
  | _ => Lean.Elab.throwUnsupportedSyntax

@[local tactic decapsFastUDSyn]
private meta def elabDecapsFastUD : Lean.Elab.Tactic.Tactic
  | `(tactic| decaps_fast_ud to $offStx:num) => Lean.Elab.Tactic.withMainContext do
    let stopOff := offStx.getNat
    let g0 ← Lean.Elab.Tactic.getMainGoal
    let gOut ← AtomSep.SymExecImpl.withStepperRecDepth <| AtomSep.SymExecImpl.withDeepSliceMode do
      let cached? ← buildCachedAtomUD? g0
      let initBaseExpr ← g0.withContext do
        let gTy := (← Lean.instantiateMVars (← g0.getType)).cleanupAnnotations
        let some (initPl, initAtomId, _, _) ← AtomSep.SymExecImpl.parseAtomPc? (gTy.getArg! 1)
          | throwError "decaps_fast_ud: bad PC"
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
        g ← scrubGoalRegsUD gNext
      g0.withContext do
        let prf ← Lean.instantiateMVars mSeg
        g0.assign (← (rewriteProofUD prf).run)
      Pure.pure g
    Lean.Elab.Tactic.replaceMainGoal [gOut]
  | _ => Lean.Elab.throwUnsupportedSyntax

@[local tactic uRawUDSyn]
private meta def elabURawUD : Lean.Elab.Tactic.Tactic
  | `(tactic| u_raw_ud to $offStx:num) => Lean.Elab.Tactic.withMainContext do
    let stopOff := offStx.getNat
    let g0 ← Lean.Elab.Tactic.getMainGoal
    let gOut ← AtomSep.SymExecImpl.withStepperRecDepth <| AtomSep.SymExecImpl.withDeepSliceMode do
      let curGoal ← AtomSep.SymExecImpl.normGoalRegsInPlace g0 (etaBareFVar := false)
      let cached? ← buildCachedAtomUD? curGoal
      let initBaseExpr ← curGoal.withContext do
        let gTy := (← Lean.instantiateMVars (← curGoal.getType)).cleanupAnnotations
        let some (initPl, initAtomId, _, _) ← AtomSep.SymExecImpl.parseAtomPc? (gTy.getArg! 1)
          | throwError "u_raw_ud: bad PC"
        Pure.pure (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.LinkPlacement.atomAddr) initPl initAtomId)
      let mSeg ← curGoal.withContext do Lean.Meta.mkFreshExprSyntheticOpaqueMVar (← curGoal.getType) (← curGoal.getTag)
      let (gNext, _, _, _) ← LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttStep.runInvNttChunkCut
        mSeg.mvarId! initBaseExpr (some stopOff) 64 .never cached?
      curGoal.withContext do
        let prf ← Lean.instantiateMVars mSeg
        curGoal.assign (← (rewriteProofUD prf).run)
      Pure.pure gNext
    Lean.Elab.Tactic.replaceMainGoal [gOut]
  | _ => Lean.Elab.throwUnsupportedSyntax

private noncomputable def fastMatchAllUD : List (List (BitVec 8)) → List (BitVec 8) → Bool
  | [], _ => true
  | s :: ss, rest =>
    match AtomSep.Process.fastMatchBytes s rest with
    | none => false
    | some rem => fastMatchAllUD ss rem

private theorem fastMatchAllUD_sound :
    ∀ (ss : List (List (BitVec 8))) (rest : List (BitVec 8)),
      fastMatchAllUD ss rest = true → ∃ tail, rest = ss.flatten ++ tail
  | [], rest, _ => ⟨rest, rfl⟩
  | s :: ss, rest, h => by
    unfold fastMatchAllUD at h
    cases hm : AtomSep.Process.fastMatchBytes s rest with
    | none => rw [hm] at h; cases h
    | some rem =>
      rw [hm] at h
      have hs := AtomSep.Process.fastMatchBytes_sound s hm
      rcases fastMatchAllUD_sound ss rem h with ⟨tail, ht⟩
      exact ⟨tail, by rw [hs, ht, List.flatten_cons, List.append_assoc]⟩

private theorem ud_all_slices :
    hdrBytes = (decapsulateNeonAtom.bytes.drop 0x9af8).take 0x0010 ∧
    loopBytes = (decapsulateNeonAtom.bytes.drop 0x9b08).take 0x034c := by
  have hm : fastMatchAllUD [hdrBytes, loopBytes]
      (AtomSep.Process.fastDropBytes 0x9af8 decapsulateNeonAtom.bytes) = true := rfl
  rcases fastMatchAllUD_sound _ _ hm with ⟨tail, htail⟩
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
  obtain ⟨h0, r0⟩ := step htail (len := 0x0010) rfl
  obtain ⟨h1, _⟩ := step r0 (len := 0x034c) rfl
  exact ⟨h0, h1⟩

private theorem ud_norel_win :
    decapsulateNeonAtom.relocs.all (fun r => decide (r.offset < 0x9af8 ∨ 0x9e54 ≤ r.offset)) = true := by
  decide

private theorem ud_norel {start len : Nat}
    (hge : 0x9af8 ≤ start := by decide) (hle : start + len ≤ 0x9e54 := by decide) :
    decapsulateNeonAtom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true := by
  have hwin := List.all_eq_true.mp ud_norel_win
  rw [List.all_eq_true]
  intro r hr
  have h := of_decide_eq_true (hwin r hr)
  exact decide_eq_true (by omega)

/-! ## 1. Inner Iteration (`0x090 .. 0x1bc`) & Outer Iteration (`0x000 .. 0x348`) -/

set_option maxHeartbeats 400000 in
set_option maxRecDepth 200000 in
private theorem step_inner_iter_zptr {onExit : ProcessOutcome → Prop} {plSub pl : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp uAddr aRowAddr x11Val jOffNext aPtr rPtr zPtr : BitVec 64}
    {dqA dqR : Dfrac} (lhs rhs : Poly16) {c : Nat} (hc : c < 16)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (plSub.atomAddr loopAtom.id + 0x1bc#64)
        (CodeAtomLoaded loopAtom plSub ∗
          regsOwn { innerRegs rb0 rbS' pl sp uAddr aRowAddr x11Val jOffNext aPtr rPtr
              (BitVec.ofNat 64 (32 * c) + 32#64) ((zPtr + 8#64) + 6#64) with
            pstate := subPState (BitVec.ofNat 64 (32 * c) + 32#64) 0x200#64 } ∗
          vec16PairsFrom aPtr dqA (PolyVec128 lhs) 0 16 ∗
          vec16PairsFrom rPtr dqR (PolyVec128 rhs) 0 16 ∗
          vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 (neonPolyNttMul16 lhs rhs)) 0 (c + 1) ∗
          vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 zeroPoly16) (c + 1) (16 - (c + 1)) ∗ R) post) :
    Reaches onExit (plSub.atomAddr loopAtom.id + 0x090#64)
      (CodeAtomLoaded loopAtom plSub ∗
        regsOwn (innerRegs rb0 rbS pl sp uAddr aRowAddr x11Val jOffNext aPtr rPtr
          (BitVec.ofNat 64 (32 * c)) (zPtr + 6#64)) ∗
        ptsTo zPtr .discarded (leBytes16 (zetaTableAt (64 + 4 * c))) ∗
        ptsTo (zPtr + 2#64) .discarded (leBytes16 (zetaTableAt (64 + 4 * c + 1))) ∗
        ptsTo (zPtr + 4#64) .discarded (leBytes16 (zetaTableAt (64 + 4 * c + 2))) ∗
        ptsTo (zPtr + 6#64) .discarded (leBytes16 (zetaTableAt (64 + 4 * c + 3))) ∗
        vec16PairsFrom aPtr dqA (PolyVec128 lhs) 0 16 ∗
        vec16PairsFrom rPtr dqR (PolyVec128 rhs) 0 16 ∗
        vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 (neonPolyNttMul16 lhs rhs)) 0 c ∗
        vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 zeroPoly16) c (16 - c) ∗ R) post := by
  have hc_ne0 : BitVec.ofNat 64 (32 * c) + 32#64 ≠ 0#64 :=
    (by decide : ∀ k : Fin 16, BitVec.ofNat 64 (32 * k.1) + 32#64 ≠ 0#64) ⟨c, hc⟩
  rw [show 16 - c = (16 - (c + 1)) + 1 by omega,
      vec16PairsFrom_succ (sp + 0x2ed0#64) .full (PolyVec128 zeroPoly16) c (16 - (c + 1)),
      vec16PairsFrom_split_at aPtr dqA (PolyVec128 lhs) hc,
      vec16PairsFrom_split_at rPtr dqR (PolyVec128 rhs) hc]
  unfold innerRegs outerRegs
  ntt_chunk_ud to 0x098; sym_branch hbr1
  · change (_ == 0x8000#32) = true at hbr1; rw [zetaTableAt_zext32_ne_0x8000 (by omega)] at hbr1; cases hbr1
  · ntt_chunk_ud to 0x0a4; sym_branch hbr2
    · change (_ == 0x8000#32) = true at hbr2; rw [zetaTableAt_zext32_ne_0x8000 (by omega)] at hbr2; cases hbr2
    · ntt_chunk_ud to 0x0b0; sym_branch hbr3
      · change (_ == 0x8000#32) = true at hbr3; rw [zetaTableAt_zext32_ne_0x8000 (by omega)] at hbr3; cases hbr3
      · ntt_chunk_ud to 0x0bc; sym_branch hbr4
        · change (_ == 0x8000#32) = true at hbr4; rw [zetaTableAt_zext32_ne_0x8000 (by omega)] at hbr4; cases hbr4
        · decaps_fast_ud to 0x1bc
          refine drop_discarded4 (zPtr := zPtr) (by sep_cancel; exact Entails.refl _) ?_
          apply bind_regs_after_ctx; intro rbS' hrb
          have hrg : rbS' = { innerRegs rb0 rbS' pl sp uAddr aRowAddr x11Val jOffNext aPtr rPtr
              (BitVec.ofNat 64 (32 * c) + 32#64) ((zPtr + 8#64) + 6#64) with
            pstate := subPState (BitVec.ofNat 64 (32 * c) + 32#64) 0x200#64 } := by
            subst hrb; unfold innerRegs outerRegs
            simp only [hc_ne0, ↓reduceIte, show zPtr + BitVec.ofNat 64 (6 + 8) = (zPtr + 8#64) + 6#64 by rw [BitVec.add_assoc]; rfl]; rfl
          have hnx := hNext rbS'; rw [← hrg] at hnx
          refine Reaches.mono_pre ?_ hnx
          rw [vec16PairsFrom_split_at aPtr dqA (PolyVec128 lhs) hc,
              vec16PairsFrom_split_at rPtr dqR (PolyVec128 rhs) hc]
          change (CodeAtomLoaded loopAtom plSub ∗ regsOwn rbS' ∗
            ptsTo ((sp + 0x2ed0#64) + BitVec.ofNat 64 (32 * c)) .full
              (leBytes128 (hwNttMulOut0 _ _ _ _ _ _) ++ leBytes128 (hwNttMulOut1 _ _ _ _ _ _)) ∗ _) ⊢ _
          simp only [trunc16_zext64_16, neg32_zext64_trunc16', hwNttZetaVec_fold]
          rw [hwNttMulOut0_eq_mod lhs rhs hc, hwNttMulOut1_eq_mod lhs rhs hc,
              ← vec16PairsFrom_append1 (sp + 0x2ed0#64) .full (PolyVec128 (neonPolyNttMul16 lhs rhs)) 0 c]
          simp only [Nat.zero_add]; sep_perm

private theorem poly16ToBytes_eq_vec32 (p : Poly16) : poly16ToBytes p = vec32ToBytes (PolyVec128 p) := rfl

section OuterAddIrred
attribute [local irreducible] poly16ToBytes vec32ToBytes PolyVec128 neonPolyNttMul16 polyAdd16 zeroPoly16 vec16PairsFrom

set_option maxHeartbeats 800000 in
set_option maxRecDepth 200000 in
private theorem step_outer_iter_add {onExit : ProcessOutcome → Prop} {plSub pl : LinkPlacement}
    (rb0 rbS1 : MachineRegs) {sp uAddr aRowAddr x11Val jOff aPtr : BitVec 64}
    (mulOut acc : Poly16) {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (plSub.atomAddr loopAtom.id + 0x348#64)
        (CodeAtomLoaded loopAtom plSub ∗
          regsOwn { innerRegs rb0 rbS' pl sp uAddr aRowAddr x11Val (jOff + 0x200#64)
              (aPtr + 0x200#64) ((sp + 0x4b60#64) + jOff) 0x200#64
              ((pl.atomAddr zetasAtom.id + BitVec.ofNat 64 256) + 6#64) with
            pstate := subPState (jOff + 0x200#64) 0x600#64 } ∗
          ptsToUninit (sp + 0x2ed0#64) 512 ∗
          ptsTo uAddr .full (poly16ToBytes (polyAdd16 acc mulOut)) ∗ R) post) :
    Reaches onExit (plSub.atomAddr loopAtom.id + 0x1c0#64)
      (CodeAtomLoaded loopAtom plSub ∗
        regsOwn (innerRegs rb0 rbS1 pl sp uAddr aRowAddr x11Val (jOff + 0x200#64) aPtr
          ((sp + 0x4b60#64) + jOff) 0x200#64
          ((pl.atomAddr zetasAtom.id + BitVec.ofNat 64 256) + 6#64)) ∗
        vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 mulOut) 0 16 ∗
        ptsTo uAddr .full (poly16ToBytes acc) ∗ R) post := by
  refine Reaches.mono_pre
    (mono_first (by sep_cancel; exact Entails.refl _) (vec16Pairs_to_vec32Slots (sp + 0x2ed0#64) mulOut)
      (mono_first (by sep_cancel; exact Entails.refl _) (poly16_to_vec32Slots uAddr acc) (Entails.refl _))) ?_
  dsimp only [Decaps768Defs.vec32SlotsFrom]
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_emp]
  unfold innerRegs outerRegs; u_raw_ud to 0x2c0; u_raw_ud to 0x348
  simp only [BitVec.add_zero]
  have hFoldTemp := vec32Slots_to_poly16 (sp + 0x2ed0#64) mulOut
  dsimp only [Decaps768Defs.vec32SlotsFrom] at hFoldTemp
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_emp] at hFoldTemp
  refine Reaches.mono_pre (mono_first (by sep_cancel; exact Entails.refl _) hFoldTemp (Entails.refl _)) ?_
  refine reaches_forget_ptsTo (addr := sp + 0x2ed0#64) (bs := poly16ToBytes mulOut)
    (by sep_cancel; exact Entails.refl _) ?_
  rw [Decaps768Defs.poly16ToBytes_length]
  apply bind_regs_after_code2; intro rbS2 hrb2
  have hadd := simdAdd8h_comm_polyVec128 acc mulOut
  have hFoldU := vec32Slots_to_poly16 uAddr (polyAdd16 acc mulOut)
  dsimp only [Decaps768Defs.vec32SlotsFrom] at hFoldU
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, BitVec.add_zero, AtomSep.sepConj_emp, ← hadd] at hFoldU
  have h200_ne0 : (0x200#64 : BitVec 64) ≠ 0#64 := by decide
  have hrg2 : rbS2 = { innerRegs rb0 rbS2 pl sp uAddr aRowAddr x11Val (jOff + 0x200#64)
      (aPtr + 0x200#64) ((sp + 0x4b60#64) + jOff) 0x200#64
      ((pl.atomAddr zetasAtom.id + BitVec.ofNat 64 256) + 6#64) with
    pstate := subPState (jOff + 0x200#64) 0x600#64 } := by
    subst hrb2; unfold innerRegs outerRegs; simp only [h200_ne0, ↓reduceIte]
    rw [BitVec.add_assoc sp 0x4b60#64 jOff,
        show (pl.atomAddr zetasAtom.id + BitVec.ofNat 64 256) + 6#64 = pl.atomAddr zetasAtom.id + 262#64 by rw [BitVec.add_assoc]; rfl]; rfl
  have hnx := hNext rbS2; rw [← hrg2] at hnx
  exact Reaches.mono_pre (mono_first (by sep_cancel; exact Entails.refl _) hFoldU (by sep_cancel)) hnx

end OuterAddIrred

section OuterIrred
attribute [local irreducible] poly16ToBytes vec32ToBytes PolyVec128 neonPolyNttMul16 polyAdd16 zeroPoly16 vec16PairsFrom

set_option maxHeartbeats 800000 in
set_option maxRecDepth 200000 in
private theorem step_outer_iter {onExit : ProcessOutcome → Prop} {plSub pl : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp uAddr aRowAddr x11Val jOff aPtr : BitVec 64}
    {dqA dqR : Dfrac} (lhs rhs acc : Poly16) {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      let nextAcc := polyAdd16 acc (neonPolyNttMul16 lhs rhs)
      Reaches onExit (plSub.atomAddr loopAtom.id + 0x348#64)
        (CodeAtomLoaded loopAtom plSub ∗ RODataAtomLoaded zetasAtom pl ∗
          regsOwn { innerRegs rb0 rbS' pl sp uAddr aRowAddr x11Val (jOff + 0x200#64)
              (aPtr + 0x200#64) ((sp + 0x4b60#64) + jOff) 0x200#64
              ((pl.atomAddr zetasAtom.id + BitVec.ofNat 64 256) + 6#64) with
            pstate := subPState (jOff + 0x200#64) 0x600#64 } ∗
          ptsTo aPtr dqA (poly16ToBytes lhs) ∗ ptsTo ((sp + 0x4b60#64) + jOff) dqR (poly16ToBytes rhs) ∗
          ptsToUninit (sp + 0x2ed0#64) 512 ∗ ptsTo uAddr .full (poly16ToBytes nextAcc) ∗ R) post) :
    Reaches onExit (plSub.atomAddr loopAtom.id + 0x000#64)
      (CodeAtomLoaded loopAtom plSub ∗ RODataAtomLoaded zetasAtom pl ∗
        regsOwn (outerRegs rb0 rbS pl sp uAddr aRowAddr x11Val jOff aPtr) ∗
        ptsTo aPtr dqA (poly16ToBytes lhs) ∗ ptsTo ((sp + 0x4b60#64) + jOff) dqR (poly16ToBytes rhs) ∗
        ptsToUninit (sp + 0x2ed0#64) 512 ∗ ptsTo uAddr .full (poly16ToBytes acc) ∗ R) post := by
  have huTemp : ptsToUninit (sp + 0x2ed0#64) 512 = uninitSlots (sp + 0x2ed0#64) 0 16 32 := by
    simpa [BitVec.add_zero] using ptsToUninit_eq_uninitSlots (sp + 0x2ed0#64) 0 16 32 (by decide)
  dsimp only [uninitSlots] at huTemp
  simp only [Nat.reduceAdd, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_emp] at huTemp
  rw [huTemp]; unfold outerRegs; decaps_fast_ud to 0x090
  have hpL := poly16ToBytes_eq_vec32 lhs; have hpR := poly16ToBytes_eq_vec32 rhs
  rw [hpL, hpR, ptsTo_vec32ToBytes_eq_pairs32 aPtr dqA (PolyVec128 lhs),
      ptsTo_vec32ToBytes_eq_pairs32 ((sp + 0x4b60#64) + jOff) dqR (PolyVec128 rhs)]
  apply bind_regs_after_ctx; intro rbS0 hrb0
  have hrg0 : rbS0 = innerRegs rb0 rbS0 pl sp uAddr aRowAddr x11Val (jOff + 0x200#64) aPtr
      ((sp + 0x4b60#64) + jOff) 0#64 ((pl.atomAddr zetasAtom.id + BitVec.ofNat 64 128) + 6#64) := by
    subst hrb0; unfold innerRegs outerRegs
    rw [show pl.atomAddr zetasAtom.id + 134#64 = (pl.atomAddr zetasAtom.id + BitVec.ofNat 64 128) + 6#64 by rw [BitVec.add_assoc]; rfl]; rfl
  have ht0 := tempZero32_to_pairs (sp + 0x2ed0#64) (neonPolyNttMul16 lhs rhs)
  simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at ht0
  rw [hrg0]
  refine Reaches.mono_pre (mono_first (by sep_cancel; exact Entails.refl _) ht0 (by sep_cancel))
    (step_dot_inner16 (loopAtom := loopAtom) (plSub := plSub) (pl := pl)
      (lhsPtr := aPtr) (rhsPtr := (sp + 0x4b60#64) + jOff) (tmpPtr := sp + 0x2ed0#64)
      (innerOff := 0x090#64) (brOff := 0x1bc#64) (exitOff := 0x1c0#64)
      (dqL := dqA) (dqR := dqR)
      lhs rhs (fun r off z => innerRegs rb0 r pl sp uAddr aRowAddr x11Val (jOff + 0x200#64) aPtr ((sp + 0x4b60#64) + jOff) off z)
      (R := ptsTo uAddr .full (poly16ToBytes acc) ∗ R) rbS0
      (fun c hc zPtr r R' h => step_inner_iter_zptr rb0 r lhs rhs hc h)
      (fun c hc r zCur R' h => by
        unfold innerRegs outerRegs at h ⊢; sym_branch hbr
        · exact h
        · rw [bne_0x200_true_of_lt hc] at hbr; cases hbr)
      (fun r zCur R' h => by
        unfold innerRegs outerRegs at h ⊢; sym_branch hbr
        rw [show BitVec.ofNat 64 (32 * 15) + 32#64 = 0x200#64 by decide]; exact h)
      fun rbS1 => ?_)
  rw [← ptsTo_vec32ToBytes_eq_pairs32 aPtr dqA (PolyVec128 lhs), ← hpL,
      ← ptsTo_vec32ToBytes_eq_pairs32 ((sp + 0x4b60#64) + jOff) dqR (PolyVec128 rhs), ← hpR]
  refine Reaches.mono_pre (by sep_perm)
    (step_outer_iter_add (plSub := plSub) (pl := pl) (uAddr := uAddr) (aRowAddr := aRowAddr)
      (x11Val := x11Val) (jOff := jOff) (aPtr := aPtr) rb0 rbS1 (neonPolyNttMul16 lhs rhs) acc hsp
      (R := RODataAtomLoaded zetasAtom pl ∗ ptsTo aPtr dqA (poly16ToBytes lhs) ∗
        ptsTo ((sp + 0x4b60#64) + jOff) dqR (poly16ToBytes rhs) ∗ R)
      fun rbS' => Reaches.mono_pre (by sep_perm) (hNext rbS'))

private theorem bind_regs_any {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {pl : LinkPlacement} {P : SepProp} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hpull : P ⊢ Decaps768LoadedCtx pl ∗ regsOwn rb ∗ R)
    (h : ∀ rb' : MachineRegs, rb' = rb → Reaches onExit pc (Decaps768LoadedCtx pl ∗ regsOwn rb' ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hpull (h rb rfl)

/-! ## 2. Per-Row 3-Way NTT Dot Product (`+0x9af8` -> `+0x9e54`) -/

set_option maxHeartbeats 400000 in
theorem step_reencU_dot_row {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {sp uAddr aRowAddr : BitVec 64} {i : Nat}
    {dqA0 dqA1 dqA2 dqR0 dqR1 dqR2 : Dfrac} (a0 a1 a2 r0 r1 r2 : Poly16)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hi : i < 3) (hrbSp : rb0.sp = sp) (hsp : sp.toNat % 16 = 0)
    (huAddr : uAddr = sp + BitVec.ofNat 64 (0x5800 + 0x200 * i))
    (hx1 : rb0.x1 = pl.atomAddr zetasAtom.id + 134#64) (hx11 : rb0.x11 = BitVec.ofNat 64 i)
    (hx14 : rb0.x14 = sp + 0x4b60#64) (hx15 : rb0.x15 = 62209#64) (hx16 : rb0.x16 = 3329#64)
    (hx17 : rb0.x17 = sp + 0x2ed0#64) (hx20 : rb0.x20 = sp + 0x5800#64)
    (hx28 : rb0.x28 = aRowAddr) (hv0 : rb0.simd.v0 = 0#128)
    (hNext : ∀ rbOut : MachineRegs,
      let dot16 := polyAdd16 (polyAdd16 (neonPolyNttMul16 a0 r0) (neonPolyNttMul16 a1 r1)) (neonPolyNttMul16 a2 r2)
      rbOut.sp = sp → rbOut.x1 = pl.atomAddr zetasAtom.id + 134#64 →
      rbOut.x8 = rb0.x8 → rbOut.x10 = rb0.x10 →
      rbOut.x11 = BitVec.ofNat 64 (i + 1) → rbOut.x12 = rb0.x12 →
      rbOut.x14 = sp + 0x4b60#64 → rbOut.x15 = 62209#64 →
      rbOut.x16 = 3329#64 → rbOut.x17 = sp + 0x2ed0#64 →
      rbOut.x18 = rb0.x18 → rbOut.x19 = rb0.x19 →
      rbOut.x20 = sp + 0x5800#64 → rbOut.x21 = rb0.x21 → rbOut.x22 = rb0.x22 →
      rbOut.x23 = rb0.x23 → rbOut.x24 = rb0.x24 → rbOut.x25 = rb0.x25 →
      rbOut.x26 = uAddr → rbOut.x28 = aRowAddr → rbOut.x29 = rb0.x29 →
      rbOut.simd.v0 = 0#128 → rbOut.simd.v11 = rb0.simd.v11 →
      rbOut.simd.v16 = dup8x16 3329#16 → rbOut.simd.v18 = dup8x16 62209#16 →
      rbOut.simd.v22 = rb0.simd.v22 → rbOut.simd.v23 = rb0.simd.v23 →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x9e54#64)
        (Decaps768LoadedCtx pl ∗ regsOwn rbOut ∗
          ptsTo aRowAddr dqA0 (poly16ToBytes a0) ∗ ptsTo (aRowAddr + 0x200#64) dqA1 (poly16ToBytes a1) ∗
          ptsTo (aRowAddr + 0x400#64) dqA2 (poly16ToBytes a2) ∗
          ptsTo (sp + 0x4b60#64) dqR0 (poly16ToBytes r0) ∗ ptsTo (sp + 0x4d60#64) dqR1 (poly16ToBytes r1) ∗
          ptsTo (sp + 0x4f60#64) dqR2 (poly16ToBytes r2) ∗
          ptsToUninit (sp + 0x2ed0#64) 512 ∗ ptsTo uAddr .full (poly16ToBytes dot16) ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x9af8#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb0 ∗
        ptsTo aRowAddr dqA0 (poly16ToBytes a0) ∗ ptsTo (aRowAddr + 0x200#64) dqA1 (poly16ToBytes a1) ∗
        ptsTo (aRowAddr + 0x400#64) dqA2 (poly16ToBytes a2) ∗
        ptsTo (sp + 0x4b60#64) dqR0 (poly16ToBytes r0) ∗ ptsTo (sp + 0x4d60#64) dqR1 (poly16ToBytes r1) ∗
        ptsTo (sp + 0x4f60#64) dqR2 (poly16ToBytes r2) ∗
        ptsToUninit (sp + 0x2ed0#64) 512 ∗ ptsTo uAddr .full (poly16ToBytes zeroPoly16) ∗ R) post := by
  have hsubH : CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded hdrAtom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0x9af8)) :=
    codeAtomLoaded_subslice_noRelocs (idx := 640) (len := 0x0010) ud_all_slices.1 (by decide) (by decide) (by decide)
      (by rw [decapsNeon_len]; omega) ud_norel
  have hsubL : CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded loopAtom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0x9b08)) :=
    codeAtomLoaded_subslice_noRelocs (idx := 641) (len := 0x034c) ud_all_slices.2 (by decide) (by decide) (by decide)
      (by rw [decapsNeon_len]; omega) ud_norel
  refine with_decaps_subAtom (idx := 640) (start := 0x9af8) (len := 0x0010) (endOff := 0x9b08)
    hsubH (by decide) fun plSubH exitSubH => ?_
  have hu_shl : (sp + 0x5800#64) + (BitVec.ofNat 64 i <<< 9) = uAddr := by
    rw [huAddr, BitVec.add_assoc]; congr 1
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> rfl
  have hx11_inc : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> rfl
  generalize hrbEq : rb0 = rbOrig; rw [← hrbEq]
  cases rb0; rename_i simd0; cases simd0
  dsimp only at hrbSp hx1 hx11 hx14 hx15 hx16 hx17 hx20 hx28 hv0
  rw [hrbSp, hx1, hx11, hx14, hx15, hx16, hx17, hx20, hx28, hv0]
  decaps_fast_ud to 0x0010
  refine exitSubH _ _ (by sep_cancel; exact Entails.refl _) ?_
  refine bind_regs_any (by sep_cancel; exact Entails.refl _) fun rbS0 hrbS0 => ?_
  have hrgS0 : rbS0 = outerRegs rbOrig rbS0 pl sp uAddr aRowAddr (BitVec.ofNat 64 (i + 1)) 0#64 aRowAddr := by
    subst hrbS0; subst hrbEq; unfold outerRegs; dsimp only
    change MachineRegs.mk _ _ _ _ _ _ _ _ _ _ _ (BitVec.ofNat 64 i + 1#64) _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ((sp + 0x5800#64) + (BitVec.ofNat 64 i <<< 9)) _ _ _ _ _ _ _ _ = _
    rw [hx11_inc, hu_shl]
  rw [hrgS0]
  refine reaches_with_subCtx (subCtx := RODataAtomLoaded zetasAtom pl)
    (by unfold Decaps768LoadedCtx Decaps768RodataCtx; sep_cancel) ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (with_decaps_subAtom (len := 0x034c) (endOff := 0x9e54) hsubL rfl fun plSub exitSub => ?_)
  have h4d : (sp + 0x4b60#64) + 0x200#64 = sp + 0x4d60#64 := by rw [BitVec.add_assoc]; rfl
  have h4f : (sp + 0x4b60#64) + 0x400#64 = sp + 0x4f60#64 := by rw [BitVec.add_assoc]; rfl
  refine Reaches.mono_pre (by
      rw [ite_eq_left (by decide : 0 < 3), h4d, h4f]
      change _ ⊢ _ ∗ _ ∗ regsOwn (outerRegs rbOrig rbS0 pl sp uAddr aRowAddr (BitVec.ofNat 64 (i + 1)) 0#64 (aRowAddr + 0#64)) ∗ _
      rw [BitVec.add_zero]; sep_cancel; exact Entails.refl _)
    (step_dot_outer3 (loopAtom := loopAtom) (plSub := plSub) (pl := pl)
      (lhsBase := aRowAddr) (rhsBase := sp + 0x4b60#64) (tmpPtr := sp + 0x2ed0#64) (exitOff := 0x34c#64)
      a0 a1 a2 r0 r1 r2
      (fun acc => ptsTo uAddr .full (poly16ToBytes acc))
      (fun j _ r => regsOwn (if j < 3 then
          outerRegs rbOrig r pl sp uAddr aRowAddr (BitVec.ofNat 64 (i + 1))
            (BitVec.ofNat 64 (0x200 * j)) (aRowAddr + BitVec.ofNat 64 (0x200 * j))
        else { innerRegs rbOrig r pl sp uAddr aRowAddr (BitVec.ofNat 64 (i + 1)) 0x600#64
            (aRowAddr + 0x600#64) ((sp + 0x4b60#64) + 0x400#64) 0x200#64
            ((pl.atomAddr zetasAtom.id + BitVec.ofNat 64 256) + 6#64) with pstate := subPState 0x600#64 0x600#64 }))
      (rbS0 := rbS0)
      (fun j lhs rhs acc dqL dqR rbS R' h => by
        simp only [j.isLt, ↓reduceIte]
        refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (step_outer_iter (plSub := plSub) (pl := pl) rbOrig rbS lhs rhs acc hsp fun rbS' => ?_)
        dsimp only; unfold innerRegs outerRegs
        rcases j with ⟨jv, hjv⟩
        rcases (by omega : jv = 0 ∨ jv = 1 ∨ jv = 2) with rfl | rfl | rfl
        · sym_branch hbr
          refine Reaches.mono_pre ?_ (h { rbS' with x0 := sp + 0x4b60#64, x13 := (pl.atomAddr zetasAtom.id + BitVec.ofNat 64 256) + 6#64, x30 := 0x200#64, pstate := subPState 0x200#64 0x600#64, simd := { rbS'.simd with v16 := dup8x16 3329#16, v18 := dup8x16 62209#16 } })
          simp only [Nat.reduceAdd, Nat.reduceLT, Nat.mul_zero, Nat.mul_one, ↓reduceIte,
            show (0x200#64 = 0#64) = False by decide, BitVec.add_zero, BitVec.zero_add]
          dsimp only [outerRegs]; sep_cancel
        · sym_branch hbr
          refine Reaches.mono_pre ?_ (h { rbS' with x0 := (sp + 0x4b60#64) + 0x200#64, x13 := (pl.atomAddr zetasAtom.id + BitVec.ofNat 64 256) + 6#64, x30 := 0x200#64, pstate := subPState 0x400#64 0x600#64, simd := { rbS'.simd with v16 := dup8x16 3329#16, v18 := dup8x16 62209#16 } })
          simp only [Nat.reduceAdd, Nat.reduceLT, Nat.mul_one, Nat.reduceMul, ↓reduceIte,
            show (0x200#64 = 0#64) = False by decide, show (0x200#64 + 0x200#64 : BitVec 64) = 0x400#64 from rfl]
          dsimp only [outerRegs]
          rw [show (aRowAddr + 0x200#64) + 0x200#64 = aRowAddr + 0x400#64 by rw [BitVec.add_assoc]; rfl]; sep_cancel
        · sym_branch hbr
          refine Reaches.mono_pre ?_ (h rbS')
          simp only [Nat.reduceAdd, Nat.reduceLT, Nat.reduceMul, ↓reduceIte,
            show (0x400#64 + 0x200#64 : BitVec 64) = 0x600#64 from rfl]
          dsimp only [innerRegs, outerRegs]
          rw [show (aRowAddr + 0x400#64) + 0x200#64 = aRowAddr + 0x600#64 by rw [BitVec.add_assoc]; rfl]; sep_cancel)
      fun rbS3 => ?_)
  rw [ite_eq_right (by decide : ¬ (3 < 3))]
  refine exitSub _ _ (by sep_cancel; exact Entails.refl _) ?_
  refine bind_regs_any (by sep_cancel; exact Entails.refl _) fun rbOut hrbOut => ?_
  refine Reaches.mono_pre (by
      rw [h4d, h4f]
      refine Entails.trans (by sep_perm : _ ⊢ (Decaps768LoadedCtx pl ∗ RODataAtomLoaded zetasAtom pl) ∗ _) ?_
      exact Entails.trans (AtomSep.sepConj_mono (AtomSep.sepConj_elim_left _ _) (Entails.refl _)) (by sep_perm))
    (hNext rbOut
      (by subst hrbOut; rfl) (by subst hrbOut; rfl) (by subst hrbOut hrbEq; rfl) (by subst hrbOut hrbEq; rfl)
      (by subst hrbOut; rfl) (by subst hrbOut hrbEq; rfl) (by subst hrbOut; rfl) (by subst hrbOut; rfl)
      (by subst hrbOut; rfl) (by subst hrbOut; rfl) (by subst hrbOut hrbEq; rfl) (by subst hrbOut hrbEq; rfl)
      (by subst hrbOut; rfl) (by subst hrbOut hrbEq; rfl) (by subst hrbOut hrbEq; rfl) (by subst hrbOut hrbEq; rfl)
      (by subst hrbOut hrbEq; rfl) (by subst hrbOut hrbEq; rfl) (by subst hrbOut; rfl) (by subst hrbOut; rfl)
      (by subst hrbOut hrbEq; rfl) (by subst hrbOut; rfl) (by subst hrbOut hrbEq; rfl) (by subst hrbOut; rfl)
      (by subst hrbOut; rfl) (by subst hrbOut hrbEq; rfl) (by subst hrbOut hrbEq; rfl))

end OuterIrred

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUDot
