/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.PolyNeon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Layer0.EncapsStateToBytes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemEncaps2Fips -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec -- proof-setup: allow-public-import
meta import ProofLib

/-!
# Placement, Persistent Context, & Polynomial Slot Bridges for `encapsulate1` (`Encaps1Defs`)

Shared static placement (`Encaps1Placement`), persistent code/`.rodata` context (`Encaps1LoadedCtx`),
`.rodata` constant extraction lemmas, and `32 × 16`-byte NEON polynomial slot bridges (`poly16VecBytes`,
`polySlots128`) for `libcrux_ml_kem::mlkem768::incremental::encapsulate1` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs

open Arm64 (leBytes128 word32OfBytesLE word64OfBytesLE word128OfBytesLE)
open AtomSep (SepProp SepPersistent Dfrac Entails emp ptsTo ptsToUninit ptsTo_append)
open AtomSep.ObjLink (
  CodeAtom ObjDataAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded
  roDataAtomLoaded_noRelocs roDataAtomLoaded_bounds
)
open VerifiedLibraries.MuslRust (memcpyAtom memsetAtom)
open LibsignalBinary.Proofs.Crypto.Spec (mlkemEncaps1Sym)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  KeccakNeonPlacement KeccakNeonLoadedCtx keccakRcAtom
  keccak2_72_06Atom keccak2_136_1fAtom word64OfBytesLE_eq_packLane64
)
open LibsignalBinary.Proofs.Crypto.MlKem.PolyNeon (EncapsStateToBytesCtx)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  mlkemQ Poly Poly16 bytesToPoly16 polyToCenteredI16Bytes packLane64
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Layer0.EncapsStateToBytes (
  polyToCenteredI16Bytes_length
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemEncaps2Fips (
  bytesToPoly16_polyToCenteredI16Bytes_eq
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  PolyVec128 readLE polyVec128_bytesToPoly16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents
)
open LibsignalBinary.Generated.Crypto (
  rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate1Atom
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom
  rNvMs5_NtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental5typesINtB5_11EncapsStateKj3_NtNtNtNtBb_6vector4neon11vector_type13SIMD128VectorE8to_bytesBbAtom
  lanon_20fd3809e27370e8d94213001821c248_0Atom
  libcrux_ml_kem_cst16_off0Atom
  libcrux_ml_kem_cst16_off10Atom
  libcrux_ml_kem_cst16_off20Atom
  libcrux_ml_kem_cst16_off30Atom
  libcrux_ml_kem_cst16_off40Atom
  libcrux_ml_kem_cst16_off50Atom
  libcrux_ml_kem_cst16_off60Atom
  libcrux_ml_kem_cst16_off70Atom
  libcrux_ml_kem_cst16_off80Atom
  libcrux_ml_kem_cst16_off90Atom
  libcrux_ml_kem_cst16_offa0Atom
  libcrux_ml_kem_cst16_offb0Atom
  libcrux_ml_kem_cst16_offc0Atom
  libcrux_ml_kem_cst16_offd0Atom
  libcrux_ml_kem_cst16_offe0Atom
  libcrux_ml_kem_cst16_offf0Atom
  libcrux_ml_kem_cst16_off100Atom
  libcrux_ml_kem_cst16_off110Atom
  libcrux_ml_kem_cst16_off120Atom
  libcrux_ml_kem_cst16_off130Atom
  libcrux_ml_kem_cst16_off140Atom
  libcrux_ml_kem_cst16_off150Atom
  libcrux_ml_kem_cst16_off160Atom
  libcrux_ml_kem_cst16_off170Atom
  libcrux_ml_kem_cst16_off180Atom
  libcrux_ml_kem_cst16_off190Atom
  libcrux_ml_kem_cst16_off1a0Atom
  libcrux_ml_kem_cst16_off1b0Atom
  libcrux_ml_kem_cst16_off1c0Atom
)

/-! ## 1. Atom Aliases, Static Placement, & Persistent Loaded Context -/

abbrev encapsulate1Atom : CodeAtom :=
  rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate1Atom

abbrev encapsulate1SerializedAtom : CodeAtom :=
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom

private def fastDropRelocs (off : Nat) :
    List AtomSep.ObjLink.RelocSite → List AtomSep.ObjLink.RelocSite :=
  @List.rec AtomSep.ObjLink.RelocSite (fun _ => List AtomSep.ObjLink.RelocSite)
    []
    (fun r rs ih =>
      @Bool.rec (fun _ => List AtomSep.ObjLink.RelocSite)
        (r :: rs) ih (Nat.ble (Nat.succ r.offset) off))

private def fastNoRelocAtHead (off : Nat) : List AtomSep.ObjLink.RelocSite → Bool :=
  @List.rec AtomSep.ObjLink.RelocSite (fun _ => Bool)
    true
    (fun r0 _ _ => Nat.ble (Nat.succ off) r0.offset)

private inductive VerifyRes where
  | err
  | ok (bs : List (BitVec 8)) (rels : List AtomSep.ObjLink.RelocSite)

private noncomputable def fastVerifyCodeWordTree :
    AtomSep.ObjLink.CodeWordTree → Nat → Nat → List (BitVec 8) → List AtomSep.ObjLink.RelocSite →
      VerifyRes :=
  @AtomSep.ObjLink.CodeWordTree.rec
    (fun _ => Nat → Nat → List (BitVec 8) → List AtomSep.ObjLink.RelocSite → VerifyRes)
    (fun span _ bs rels =>
      @Bool.rec (fun _ => VerifyRes) .err (.ok bs rels) (Nat.beq span 0))
    (fun w? span off bs rels =>
      @Bool.rec (fun _ => VerifyRes) .err
        (@List.rec (BitVec 8) (fun _ => VerifyRes) .err
          (fun b0 bs1 _ =>
            @List.rec (BitVec 8) (fun _ => VerifyRes) .err
              (fun b1 bs2 _ =>
                @List.rec (BitVec 8) (fun _ => VerifyRes) .err
                  (fun b2 bs3 _ =>
                    @List.rec (BitVec 8) (fun _ => VerifyRes) .err
                      (fun b3 bs' _ =>
                        @Option.rec (BitVec 32) (fun _ => VerifyRes)
                          (.ok bs' rels)
                          (fun w =>
                            let rels' := fastDropRelocs off rels
                            @Bool.rec (fun _ => VerifyRes) .err
                              (@Bool.rec (fun _ => VerifyRes) .err
                                (.ok bs' rels')
                                (Nat.beq
                                  (Nat.add b0.toFin.val
                                    (Nat.mul 256 (Nat.add b1.toFin.val
                                      (Nat.mul 256 (Nat.add b2.toFin.val
                                        (Nat.mul 256 b3.toFin.val))))))
                                  w.toFin.val))
                              (fastNoRelocAtHead off rels'))
                          w?)
                      bs3)
                  bs2)
              bs1)
          bs)
        (Nat.beq span 1))
    (fun w span _ bs rels =>
      @Bool.rec (fun _ => VerifyRes) .err
        (@List.rec (BitVec 8) (fun _ => VerifyRes) .err
          (fun b0 bs1 _ =>
            @List.rec (BitVec 8) (fun _ => VerifyRes) .err
              (fun b1 bs2 _ =>
                @List.rec (BitVec 8) (fun _ => VerifyRes) .err
                  (fun b2 bs3 _ =>
                    @List.rec (BitVec 8) (fun _ => VerifyRes) .err
                      (fun b3 bs' _ =>
                        @Bool.rec (fun _ => VerifyRes) .err
                          (.ok bs' rels)
                          (Nat.beq
                            (Nat.add b0.toFin.val
                              (Nat.mul 256 (Nat.add b1.toFin.val
                                (Nat.mul 256 (Nat.add b2.toFin.val
                                  (Nat.mul 256 b3.toFin.val))))))
                            w.toFin.val))
                      bs3)
                  bs2)
              bs1)
          bs)
        (Nat.beq span 1))
    (fun half _ _ ihl ihr span off bs rels =>
      @Bool.rec (fun _ => VerifyRes) .err
        (@VerifyRes.rec (fun _ => VerifyRes) .err
          (fun bs1 rels1 => ihr (Nat.sub span half) (Nat.add off (Nat.mul 4 half)) bs1 rels1)
          (ihl half off bs rels))
        (Nat.ble half span))

private theorem fastDropRelocs_eq (off : Nat) :
    ∀ rels, fastDropRelocs off rels =
      AtomSep.ObjLink.dropRelocsLtFor AtomSep.ObjLink.arm64RelocArch off rels
  | [] => rfl
  | r :: rs => by
    change @Bool.rec (fun _ => List AtomSep.ObjLink.RelocSite)
      (r :: rs) (fastDropRelocs off rs) (Nat.ble (Nat.succ r.offset) off) =
      if r.offset < off then AtomSep.ObjLink.dropRelocsLtFor AtomSep.ObjLink.arm64RelocArch off rs else r :: rs
    rw [fastDropRelocs_eq off rs]
    by_cases h : r.offset < off
    · have hble : Nat.ble (Nat.succ r.offset) off = true := Nat.ble_eq.mpr h
      simp [hble, h]
    · have hble : Nat.ble (Nat.succ r.offset) off = false := by
        cases hb : Nat.ble (Nat.succ r.offset) off
        · rfl
        · exact absurd (Nat.ble_eq.mp hb) h
      simp [hble, h]

private theorem fastNoRelocAtHead_eq (off : Nat) :
    ∀ rels, fastNoRelocAtHead off rels =
      AtomSep.ObjLink.noRelocAtHeadFor AtomSep.ObjLink.arm64RelocArch off rels
  | [] => rfl
  | r0 :: rs => by
    change Nat.ble (Nat.succ off) r0.offset = decide (off < r0.offset)
    by_cases h : off < r0.offset
    · rw [Nat.ble_eq.mpr h, decide_eq_true h]
    · rw [decide_eq_false h]
      cases hb : Nat.ble (Nat.succ off) r0.offset
      · rfl
      · exact absurd (Nat.ble_eq.mp hb) h

private theorem shift8_or_eq_add (a b : Nat) (hb : b < 256) :
    a <<< 8 ||| b = a * 256 + b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, show a * 256 + b = 2 ^ 8 * a + b by omega,
      Nat.testBit_two_pow_mul_add a (show b < 2 ^ 8 by omega) i]
  by_cases hi : i < 8
  · have hge : ¬(i ≥ 8) := by omega
    simp [hi, hge]
  · have hge : i ≥ 8 := by omega
    have hb0 : b.testBit i = false := Nat.testBit_lt_two_pow (by
      have hpow : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge
      omega)
    simp [hi, hge, hb0]

private theorem fastWordEq_eq (b0 b1 b2 b3 : BitVec 8) (w : BitVec 32) :
    Nat.beq
      (Nat.add b0.toFin.val
        (Nat.mul 256 (Nat.add b1.toFin.val
          (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val))))))
      w.toFin.val =
    ((b3 ++ b2 ++ b1 ++ b0) == w) := by
  have hval : (b3 ++ b2 ++ b1 ++ b0).toNat =
      b0.toFin.val + 256 * (b1.toFin.val + 256 * (b2.toFin.val + 256 * b3.toFin.val)) := by
    simp only [BitVec.toNat_append]
    rw [shift8_or_eq_add _ _ b2.isLt, shift8_or_eq_add _ _ b1.isLt, shift8_or_eq_add _ _ b0.isLt]
    change _ = b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))
    omega
  change Nat.beq _ w.toNat = ((b3 ++ b2 ++ b1 ++ b0) == w)
  have hbeq : ((b3 ++ b2 ++ b1 ++ b0) == w) = Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat := by
    cases h : ((b3 ++ b2 ++ b1 ++ b0) == w)
    · symm; cases hb : Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat
      · rfl
      · have heq := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true hb)
        subst heq; simp at h
    · symm; rw [beq_iff_eq] at h; subst h; exact Nat.beq_refl _
  rw [hbeq, hval]; rfl

private def VerifyRes.toOption : VerifyRes → Option (List (BitVec 8) × List AtomSep.ObjLink.RelocSite)
  | .err => none
  | .ok bs rels => some (bs, rels)

private theorem fastVerifyCodeWordTree_eq :
    ∀ (t : AtomSep.ObjLink.CodeWordTree) (span off : Nat)
      (bs : List (BitVec 8)) (rels : List AtomSep.ObjLink.RelocSite),
      (fastVerifyCodeWordTree t span off bs rels).toOption =
      AtomSep.ObjLink.verifyCodeWordTreeFor AtomSep.ObjLink.arm64RelocArch t span off bs rels
  | .empty, span, off, bs, rels => by
    cases span with
    | zero => rfl
    | succ _ => rfl
  | .leaf w?, span, off, bs, rels => by
    cases span with
    | zero => cases w? <;> rfl
    | succ s =>
      cases s with
      | succ s' => cases w? <;> rfl
      | zero =>
        cases bs with
        | nil => cases w? <;> rfl
        | cons b0 bs1 => cases bs1 with
          | nil => cases w? <;> rfl
          | cons b1 bs2 => cases bs2 with
            | nil => cases w? <;> rfl
            | cons b2 bs3 => cases bs3 with
              | nil => cases w? <;> rfl
              | cons b3 bs' =>
                cases w? with
                | none => rfl
                | some w =>
                  change (@Bool.rec (fun _ => VerifyRes) .err
                    (@Bool.rec (fun _ => VerifyRes) .err
                      (.ok bs' (fastDropRelocs off rels))
                      (Nat.beq _ w.toFin.val))
                    (fastNoRelocAtHead off (fastDropRelocs off rels))).toOption = _
                  rw [fastWordEq_eq, fastDropRelocs_eq, fastNoRelocAtHead_eq]
                  unfold AtomSep.ObjLink.verifyCodeWordTreeFor
                  simp only
                  cases AtomSep.ObjLink.noRelocAtHeadFor AtomSep.ObjLink.arm64RelocArch off
                    (AtomSep.ObjLink.dropRelocsLtFor AtomSep.ObjLink.arm64RelocArch off rels) <;>
                  cases ((b3 ++ b2 ++ b1 ++ b0) == w) <;> simp [VerifyRes.toOption]
  | .relocLeaf w, span, off, bs, rels => by
    cases span with
    | zero => rfl
    | succ s =>
      cases s with
      | succ _ => rfl
      | zero =>
        cases bs with
        | nil => rfl
        | cons b0 bs1 => cases bs1 with
          | nil => rfl
          | cons b1 bs2 => cases bs2 with
            | nil => rfl
            | cons b2 bs3 => cases bs3 with
              | nil => rfl
              | cons b3 bs' =>
                change (@Bool.rec (fun _ => VerifyRes) .err (.ok bs' rels) (Nat.beq _ w.toFin.val)).toOption = _
                rw [fastWordEq_eq]
                unfold AtomSep.ObjLink.verifyCodeWordTreeFor
                simp only
                cases ((b3 ++ b2 ++ b1 ++ b0) == w) <;> simp [VerifyRes.toOption]
  | .branch half l r, span, off, bs, rels => by
    change (@Bool.rec (fun _ => VerifyRes) .err
      (@VerifyRes.rec (fun _ => VerifyRes) .err
        (fun bs1 rels1 => fastVerifyCodeWordTree r (Nat.sub span half) (Nat.add off (Nat.mul 4 half)) bs1 rels1)
        (fastVerifyCodeWordTree l half off bs rels))
      (Nat.ble half span)).toOption = _
    unfold AtomSep.ObjLink.verifyCodeWordTreeFor
    by_cases hle : half ≤ span
    · have hbt : Nat.ble half span = true := Nat.ble_eq.mpr hle
      rw [hbt]
      have hl := fastVerifyCodeWordTree_eq l half off bs rels
      simp only [hle, ↓reduceIte]
      cases hv : fastVerifyCodeWordTree l half off bs rels with
      | err =>
        rw [hv] at hl
        rw [← hl]; rfl
      | ok bs1 rels1 =>
        rw [hv] at hl
        rw [← hl]
        exact fastVerifyCodeWordTree_eq r (span - half) (off + 4 * half) bs1 rels1
    · have hbf : Nat.ble half span = false := by
        cases hb : Nat.ble half span
        · rfl
        · exact absurd (Nat.ble_eq.mp hb) hle
      rw [hbf]
      simp [hle, VerifyRes.toOption]

private theorem fastCodeWordTreeValid_sound
    (tree : AtomSep.ObjLink.CodeWordTree) (atom : AtomSep.ObjLink.CodeAtom) (nWords : Nat)
    (h : (Nat.max atom.align 4 % 4 == 0 &&
          AtomSep.ObjLink.relocsSortedFromFor AtomSep.ObjLink.arm64RelocArch 0 atom.relocs &&
          @VerifyRes.rec (fun _ => Bool) false (fun _ _ => true)
            (fastVerifyCodeWordTree tree nWords 0 atom.bytes atom.relocs)) = true) :
    tree.Valid atom nWords = true := by
  unfold AtomSep.ObjLink.CodeWordTree.Valid AtomSep.ObjLink.CodeWordTree.ValidFor
  rw [← fastVerifyCodeWordTree_eq]
  cases hv : fastVerifyCodeWordTree tree nWords 0 atom.bytes atom.relocs <;> simp_all [VerifyRes.toOption]

local elab "#derive_code_word_tree_fast" id:ident : command => do
  let atomDeclName ← Lean.Elab.Command.liftCoreM (Lean.Elab.realizeGlobalConstNoOverloadWithInfo id)
  let atomExpr := Lean.mkConst atomDeclName
  let (words, rawWords, tExpr, nWords) ← Lean.Elab.Command.liftCoreM do
    Lean.withoutExporting do
      Lean.Meta.MetaM.run' do
        let some res ← AtomSep.SymExecImpl.computeAtomWordTreeFromAtom? atomExpr (minWords := 1)
          | throwError "failed to compute CodeWordTree for `{atomDeclName}`"
        return res
  let curNs ← Lean.getCurrNamespace
  let userDeclName := (Lean.privateToUserName? atomDeclName).getD atomDeclName
  let baseFull := curNs ++ Lean.Name.mkSimple userDeclName.getString!
  let defName := baseFull.appendAfter "_wtree"
  let okName := baseFull.appendAfter "_wtree_ok"
  let validCall := Lean.mkApp3 (Lean.mkConst ``AtomSep.ObjLink.CodeWordTree.Valid)
    (Lean.mkConst defName) atomExpr (Lean.mkNatLit nWords)
  let okTy := Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one])
    (Lean.mkConst ``Bool) validCall (Lean.mkConst ``Bool.true)
  let okPrf := Lean.mkAppN (Lean.mkConst ``fastCodeWordTreeValid_sound)
    #[Lean.mkConst defName, atomExpr, Lean.mkNatLit nWords,
      Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one])
        (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)]
  Lean.Elab.Command.liftCoreM do
    Lean.withExporting (isExporting := true) do
      Lean.addDecl (.defnDecl (Lean.mkDefinitionValEx defName []
        (Lean.mkConst ``AtomSep.ObjLink.CodeWordTree) tExpr (.regular 0) .safe [defName]))
        (forceExpose := true)
      Lean.enableRealizationsForConst defName
      Lean.Meta.MetaM.run' (Lean.Meta.check okTy)
      Lean.addDecl (.thmDecl {
        name := okName
        levelParams := []
        type := okTy
        value := okPrf
      })
      Lean.enableRealizationsForConst okName
      AtomSep.registerCodeWordTreeDecl {
        atomName := atomDeclName
        treeDef := defName
        treeOk := okName
        nWords := nWords
        isPublic := true
      }
    AtomSep.atomWordTreeDataCache.modify fun m =>
      m.insert atomDeclName (some (words, tExpr, nWords))
    AtomSep.SymExecImpl.atomRawWordsCache.modify fun m =>
      m.insert atomDeclName (some rawWords)

#derive_code_word_tree_fast encapsulate1SerializedAtom

abbrev encapsStateToBytesAtom : CodeAtom :=
  rNvMs5_NtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental5typesINtB5_11EncapsStateKj3_NtNtNtNtBb_6vector4neon11vector_type13SIMD128VectorE8to_bytesBbAtom

abbrev zetaAtom : ObjDataAtom :=
  lanon_20fd3809e27370e8d94213001821c248_0Atom

/-- Static placement, symbol-binding, veneer-absence, and `.rodata` bounds invariants for
`mlkem768::incremental::encapsulate1` and `encapsulate1_serialized`. -/
structure Encaps1Placement (pl : LinkPlacement) : Prop where
  sym_encaps1 : pl.symAddr mlkemEncaps1Sym = pl.atomAddr encapsulate1Atom.id := by decide
  sym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id := by decide
  sym_memset : pl.symAddr "memset" = pl.atomAddr memsetAtom.id := by decide
  -- KeccakNeonPlacement fields:
  ven_k88_06_load : pl.veneerAt KeccakNeonDefs.keccak2_136_06Atom.id 0xac = none := by decide
  ven_k88_06_mc0 : pl.veneerAt KeccakNeonDefs.keccak2_136_06Atom.id 0x464 = none := by decide
  ven_k88_06_mc1 : pl.veneerAt KeccakNeonDefs.keccak2_136_06Atom.id 0x4b4 = none := by decide
  ven_k88_1f_load : pl.veneerAt keccak2_136_1fAtom.id 0xb4 = none := by decide
  ven_k88_1f_mc0 : pl.veneerAt keccak2_136_1fAtom.id 0x46c = none := by decide
  ven_k88_1f_mc1 : pl.veneerAt keccak2_136_1fAtom.id 0x4bc = none := by decide
  ven_k88_1f_sqz : pl.veneerAt keccak2_136_1fAtom.id 0x91c = none := by decide
  ven_k48_06_mc0 : pl.veneerAt keccak2_72_06Atom.id 0x5b4 = none := by decide
  ven_k48_06_mc1 : pl.veneerAt keccak2_72_06Atom.id 0x5fc = none := by decide
  rc_align : (pl.atomAddr keccakRcAtom.id).toNat % 8 = 0 := by decide
  rc_bound : (pl.atomAddr keccakRcAtom.id).toNat + 192 ≤ 2 ^ 64 := by decide
  -- Wrapper & inner `bl` veneer-absence invariants:
  ven_wrap_ser : pl.veneerAt encapsulate1Atom.id 0x60 = none := by decide
  ven_00f8 : pl.veneerAt encapsulate1SerializedAtom.id 0x00f8 = none := by decide
  ven_01b0 : pl.veneerAt encapsulate1SerializedAtom.id 0x01b0 = none := by decide
  ven_01c8 : pl.veneerAt encapsulate1SerializedAtom.id 0x01c8 = none := by decide
  ven_01dc : pl.veneerAt encapsulate1SerializedAtom.id 0x01dc = none := by decide
  ven_01f0 : pl.veneerAt encapsulate1SerializedAtom.id 0x01f0 = none := by decide
  ven_0524 : pl.veneerAt encapsulate1SerializedAtom.id 0x0524 = none := by decide
  ven_3290 : pl.veneerAt encapsulate1SerializedAtom.id 0x3290 = none := by decide
  ven_32cc : pl.veneerAt encapsulate1SerializedAtom.id 0x32cc = none := by decide
  ven_33bc : pl.veneerAt encapsulate1SerializedAtom.id 0x33bc = none := by decide
  ven_33ec : pl.veneerAt encapsulate1SerializedAtom.id 0x33ec = none := by decide
  ven_4c14 : pl.veneerAt encapsulate1SerializedAtom.id 0x4c14 = none := by decide
  ven_4d08 : pl.veneerAt encapsulate1SerializedAtom.id 0x4d08 = none := by decide
  ven_4d38 : pl.veneerAt encapsulate1SerializedAtom.id 0x4d38 = none := by decide
  ven_5520 : pl.veneerAt encapsulate1SerializedAtom.id 0x5520 = none := by decide
  ven_5c48 : pl.veneerAt encapsulate1SerializedAtom.id 0x5c48 = none := by decide
  ven_7760 : pl.veneerAt encapsulate1SerializedAtom.id 0x7760 = none := by decide
  ven_77cc : pl.veneerAt encapsulate1SerializedAtom.id 0x77cc = none := by decide
  ven_77e0 : pl.veneerAt encapsulate1SerializedAtom.id 0x77e0 = none := by decide
  ven_77f0 : pl.veneerAt encapsulate1SerializedAtom.id 0x77f0 = none := by decide
  ven_7984 : pl.veneerAt encapsulate1SerializedAtom.id 0x7984 = none := by decide
  ven_7998 : pl.veneerAt encapsulate1SerializedAtom.id 0x7998 = none := by decide
  ven_79bc : pl.veneerAt encapsulate1SerializedAtom.id 0x79bc = none := by decide
  ven_79e4 : pl.veneerAt encapsulate1SerializedAtom.id 0x79e4 = none := by decide
  ven_7a0c : pl.veneerAt encapsulate1SerializedAtom.id 0x7a0c = none := by decide
  ven_7a1c : pl.veneerAt encapsulate1SerializedAtom.id 0x7a1c = none := by decide
  ven_7b28 : pl.veneerAt encapsulate1SerializedAtom.id 0x7b28 = none := by decide
  ven_7b6c : pl.veneerAt encapsulate1SerializedAtom.id 0x7b6c = none := by decide
  -- `.rodata` zeta-table bounds:
  zeta_align : (pl.atomAddr zetaAtom.id).toNat % 2 = 0 := by decide
  zeta_bound : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64 := by decide

theorem Encaps1Placement.toKeccak {pl : LinkPlacement} (h : Encaps1Placement pl) :
    KeccakNeonPlacement pl :=
  { sym_memcpy := h.sym_memcpy
    ven_k88_06_load := h.ven_k88_06_load
    ven_k88_06_mc0 := h.ven_k88_06_mc0
    ven_k88_06_mc1 := h.ven_k88_06_mc1
    ven_k88_1f_load := h.ven_k88_1f_load
    ven_k88_1f_mc0 := h.ven_k88_1f_mc0
    ven_k88_1f_mc1 := h.ven_k88_1f_mc1
    ven_k88_1f_sqz := h.ven_k88_1f_sqz
    ven_k48_06_mc0 := h.ven_k48_06_mc0
    ven_k48_06_mc1 := h.ven_k48_06_mc1
    rc_align := h.rc_align
    rc_bound := h.rc_bound }

/-- `.rodata` context (`SampleNTT` masks `cst16_off0..20`, `cbd2`/shuffle tables `cst16_off30..1c0`,
and `ZETAS_TIMES_MONTGOMERY_R` `zetaAtom`) read by `encapsulate1_serialized`. -/
@[expose] def Encaps1SampleRoCtx (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded libcrux_ml_kem_cst16_off0Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off10Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off20Atom pl

@[expose] def Encaps1CbdRoCtxA (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded libcrux_ml_kem_cst16_off30Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off40Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off50Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off60Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off70Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off80Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off90Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_offa0Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_offb0Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_offc0Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_offd0Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_offe0Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_offf0Atom pl

@[expose] def Encaps1CbdRoCtxB (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded libcrux_ml_kem_cst16_off100Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off110Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off120Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off130Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off140Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off150Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off160Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off170Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off180Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off190Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off1a0Atom pl

@[expose] def Encaps1InvRoCtx (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded zetaAtom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off1b0Atom pl ∗
  RODataAtomLoaded libcrux_ml_kem_cst16_off1c0Atom pl

@[expose] def Encaps1RoDataCtx (pl : LinkPlacement) : SepProp :=
  Encaps1SampleRoCtx pl ∗
  Encaps1CbdRoCtxA pl ∗
  Encaps1CbdRoCtxB pl ∗
  Encaps1InvRoCtx pl

instance instSepPersistentEncaps1SampleRoCtx (pl : LinkPlacement) :
    SepPersistent (Encaps1SampleRoCtx pl) := by
  unfold Encaps1SampleRoCtx; infer_instance

instance instSepPersistentEncaps1CbdRoCtxA (pl : LinkPlacement) :
    SepPersistent (Encaps1CbdRoCtxA pl) := by
  unfold Encaps1CbdRoCtxA; infer_instance

instance instSepPersistentEncaps1CbdRoCtxB (pl : LinkPlacement) :
    SepPersistent (Encaps1CbdRoCtxB pl) := by
  unfold Encaps1CbdRoCtxB; infer_instance

instance instSepPersistentEncaps1InvRoCtx (pl : LinkPlacement) :
    SepPersistent (Encaps1InvRoCtx pl) := by
  unfold Encaps1InvRoCtx; infer_instance

instance instSepPersistentEncaps1RoDataCtx (pl : LinkPlacement) :
    SepPersistent (Encaps1RoDataCtx pl) := by
  unfold Encaps1RoDataCtx; infer_instance

/-- Persistent loaded code and `.rodata` context for `mlkem768::incremental::encapsulate1`. -/
@[expose] def Encaps1LoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded encapsulate1Atom pl ∗
  CodeAtomLoaded encapsulate1SerializedAtom pl ∗
  EncapsStateToBytesCtx pl ∗
  CodeAtomLoaded memsetAtom pl ∗
  KeccakNeonLoadedCtx pl ∗
  Encaps1RoDataCtx pl

instance instSepPersistentEncaps1LoadedCtx (pl : LinkPlacement) :
    SepPersistent (Encaps1LoadedCtx pl) := by
  unfold Encaps1LoadedCtx; infer_instance

/-! ## 2. Context Projections & `.rodata` `leBytes128` Extraction Helpers -/

theorem ctx_encaps1 (pl : LinkPlacement) :
    Encaps1LoadedCtx pl ⊢ CodeAtomLoaded encapsulate1Atom pl := by
  unfold Encaps1LoadedCtx; exact AtomSep.sepConj_elim_left _ _

theorem ctx_ser (pl : LinkPlacement) :
    Encaps1LoadedCtx pl ⊢ CodeAtomLoaded encapsulate1SerializedAtom pl := by
  unfold Encaps1LoadedCtx
  exact (AtomSep.sepConj_elim_right _ _).trans (AtomSep.sepConj_elim_left _ _)

theorem ctx_toBytes (pl : LinkPlacement) :
    Encaps1LoadedCtx pl ⊢ EncapsStateToBytesCtx pl := by
  unfold Encaps1LoadedCtx
  exact (AtomSep.sepConj_elim_right _ _).trans
    ((AtomSep.sepConj_elim_right _ _).trans (AtomSep.sepConj_elim_left _ _))

theorem ctx_memset (pl : LinkPlacement) :
    Encaps1LoadedCtx pl ⊢ CodeAtomLoaded memsetAtom pl := by
  unfold Encaps1LoadedCtx
  exact (AtomSep.sepConj_elim_right _ _).trans ((AtomSep.sepConj_elim_right _ _).trans
    ((AtomSep.sepConj_elim_right _ _).trans (AtomSep.sepConj_elim_left _ _)))

theorem ctx_keccak (pl : LinkPlacement) :
    Encaps1LoadedCtx pl ⊢ KeccakNeonLoadedCtx pl := by
  unfold Encaps1LoadedCtx
  exact (AtomSep.sepConj_elim_right _ _).trans ((AtomSep.sepConj_elim_right _ _).trans
    ((AtomSep.sepConj_elim_right _ _).trans ((AtomSep.sepConj_elim_right _ _).trans
      (AtomSep.sepConj_elim_left _ _))))

theorem ctx_memcpy (pl : LinkPlacement) :
    Encaps1LoadedCtx pl ⊢ CodeAtomLoaded memcpyAtom pl := by
  refine (ctx_keccak pl).trans ?_
  unfold KeccakNeonLoadedCtx
  exact (AtomSep.sepConj_elim_right _ _).trans ((AtomSep.sepConj_elim_right _ _).trans
    ((AtomSep.sepConj_elim_right _ _).trans ((AtomSep.sepConj_elim_right _ _).trans
      ((AtomSep.sepConj_elim_right _ _).trans (AtomSep.sepConj_elim_left _ _)))))

theorem ctx_keccakRc (pl : LinkPlacement) :
    Encaps1LoadedCtx pl ⊢ RODataAtomLoaded keccakRcAtom pl := by
  refine (ctx_keccak pl).trans ?_
  unfold KeccakNeonLoadedCtx
  exact (AtomSep.sepConj_elim_right _ _).trans ((AtomSep.sepConj_elim_right _ _).trans
    ((AtomSep.sepConj_elim_right _ _).trans ((AtomSep.sepConj_elim_right _ _).trans
      ((AtomSep.sepConj_elim_right _ _).trans (AtomSep.sepConj_elim_right _ _)))))

theorem ctx_roData (pl : LinkPlacement) :
    Encaps1LoadedCtx pl ⊢ Encaps1RoDataCtx pl := by
  unfold Encaps1LoadedCtx
  exact (AtomSep.sepConj_elim_right _ _).trans ((AtomSep.sepConj_elim_right _ _).trans
    ((AtomSep.sepConj_elim_right _ _).trans ((AtomSep.sepConj_elim_right _ _).trans
      (AtomSep.sepConj_elim_right _ _))))

theorem ctx_sampleRo (pl : LinkPlacement) :
    Encaps1LoadedCtx pl ⊢ Encaps1SampleRoCtx pl :=
  (ctx_roData pl).trans (AtomSep.sepConj_elim_left _ _)

theorem ctx_cbdRoA (pl : LinkPlacement) :
    Encaps1LoadedCtx pl ⊢ Encaps1CbdRoCtxA pl :=
  (ctx_roData pl).trans ((AtomSep.sepConj_elim_right _ _).trans (AtomSep.sepConj_elim_left _ _))

theorem ctx_cbdRoB (pl : LinkPlacement) :
    Encaps1LoadedCtx pl ⊢ Encaps1CbdRoCtxB pl :=
  (ctx_roData pl).trans ((AtomSep.sepConj_elim_right _ _).trans
    ((AtomSep.sepConj_elim_right _ _).trans (AtomSep.sepConj_elim_left _ _)))

theorem ctx_invRo (pl : LinkPlacement) :
    Encaps1LoadedCtx pl ⊢ Encaps1InvRoCtx pl :=
  (ctx_roData pl).trans ((AtomSep.sepConj_elim_right _ _).trans
    ((AtomSep.sepConj_elim_right _ _).trans (AtomSep.sepConj_elim_right _ _)))

/-- Extract a 16-byte `.rodata` constant as `ptsTo addr .discarded (leBytes128 val)`. -/
theorem roData_cst16_ptsTo {atom : ObjDataAtom} {pl : LinkPlacement} {val : BitVec 128}
    (hnorel : atom.relocs = [] := by rfl)
    (hlen : atom.bytes.length = atom.size := by decide)
    (hval : atom.bytes = leBytes128 val := by decide) :
    RODataAtomLoaded atom pl ⊢ ptsTo (pl.atomAddr atom.id) .discarded (leBytes128 val) := by
  rw [← hval]
  exact roDataAtomLoaded_noRelocs hnorel hlen

/-- Duplicate a persistent context `ctx` to materialize any `.rodata` `ptsTo` alongside `ctx`. -/
theorem dup_ctx_roData {ctx ro : SepProp} [SepPersistent ctx]
    (h : ctx ⊢ ro) :
    ctx ⊢ ctx ∗ ro := by
  conv => lhs; rw [AtomSep.pers_dup ctx]
  exact AtomSep.sepConj_mono_right ctx h

/-! ## 3. `32 × 16`-Byte Polynomial Representation & Slot Decomposition (`poly16VecBytes`, `polySlots128`) -/

/-- `512`-byte little-endian serialization of `vecs : Fin 32 → BitVec 128` (`32 × 16` bytes). -/
@[expose] def vecs128BytesFrom (vecs : Fin 32 → BitVec 128) (k : Nat) : Nat → List (BitVec 8)
  | 0 => []
  | n + 1 =>
    leBytes128 (vecs ⟨k % 32, Nat.mod_lt _ (by decide)⟩) ++ vecs128BytesFrom vecs (k + 1) n

@[expose] def vecs128Bytes (vecs : Fin 32 → BitVec 128) : List (BitVec 8) :=
  vecs128BytesFrom vecs 0 32

/-- `512`-byte little-endian serialization of a `Poly16` (`256 × i16`). -/
@[expose] def poly16VecBytes (p : Poly16) : List (BitVec 8) :=
  vecs128Bytes (PolyVec128 p)

@[simp] theorem vecs128BytesFrom_length (vecs : Fin 32 → BitVec 128) (k n : Nat) :
    (vecs128BytesFrom vecs k n).length = 16 * n := by
  induction n generalizing k with
  | zero => rfl
  | succ m ih =>
    simp only [vecs128BytesFrom, List.length_append, AtomSep.length_leBytes128, ih (k + 1)]
    omega

@[simp] theorem vecs128Bytes_length (vecs : Fin 32 → BitVec 128) :
    (vecs128Bytes vecs).length = 512 :=
  vecs128BytesFrom_length vecs 0 32

@[simp] theorem poly16VecBytes_length (p : Poly16) :
    (poly16VecBytes p).length = 512 :=
  vecs128Bytes_length (PolyVec128 p)

/-- Recursive `16`-byte-aligned `leBytes128` slot chain starting at `base + startOff`. -/
@[expose] def vecSlotsFrom (base : BitVec 64) (dq : Dfrac) (vecs : Fin 32 → BitVec 128)
    (startOff k : Nat) : Nat → SepProp
  | 0 => emp
  | n + 1 =>
    ptsTo (base + BitVec.ofNat 64 startOff) dq
      (leBytes128 (vecs ⟨k % 32, Nat.mod_lt _ (by decide)⟩)) ∗
      vecSlotsFrom base dq vecs (startOff + 16) (k + 1) n

/-- `32` consecutive `16`-byte `leBytes128` cells representing `vecs : Fin 32 → BitVec 128` at `base`. -/
@[expose] def polySlots128 (base : BitVec 64) (dq : Dfrac) (vecs : Fin 32 → BitVec 128) : SepProp :=
  vecSlotsFrom base dq vecs 0 0 32

theorem vecSlotsFrom_eq_ptsTo (base : BitVec 64) (dq : Dfrac) (vecs : Fin 32 → BitVec 128)
    (startOff k n : Nat) (hbnd : startOff + 16 * n ≤ 2 ^ 64) :
    vecSlotsFrom base dq vecs startOff k n =
      ptsTo (base + BitVec.ofNat 64 startOff) dq (vecs128BytesFrom vecs k n) := by
  induction n generalizing startOff k with
  | zero => simp [vecSlotsFrom, vecs128BytesFrom]
  | succ m ih =>
    dsimp only [vecSlotsFrom, vecs128BytesFrom]
    rw [ih (startOff + 16) (k + 1) (by omega)]
    have hadd : base + BitVec.ofNat 64 (startOff + 16) =
        (base + BitVec.ofNat 64 startOff) +
          BitVec.ofNat 64 (leBytes128 (vecs ⟨k % 32, Nat.mod_lt _ (by decide)⟩)).length := by
      rw [AtomSep.length_leBytes128, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hadd, ← ptsTo_append (by simp only [AtomSep.length_leBytes128, vecs128BytesFrom_length]; omega)]

theorem polySlots128_eq_ptsTo (base : BitVec 64) (dq : Dfrac) (vecs : Fin 32 → BitVec 128) :
    polySlots128 base dq vecs = ptsTo base dq (vecs128Bytes vecs) := by
  unfold polySlots128 vecs128Bytes
  rw [vecSlotsFrom_eq_ptsTo base dq vecs 0 0 32 (by decide)]
  simp

/-- Recursive `16`-byte `ptsToUninit` slot chain (`n × 16` bytes starting at `base + startOff`). -/
@[expose] def uninitSlots16 (base : BitVec 64) (startOff : Nat) : Nat → SepProp
  | 0 => emp
  | n + 1 =>
    ptsToUninit (base + BitVec.ofNat 64 startOff) 16 ∗
      uninitSlots16 base (startOff + 16) n

theorem ptsToUninit_eq_uninitSlots16 (base : BitVec 64) (startOff n : Nat)
    (hbnd : startOff + 16 * n ≤ 2 ^ 64) :
    ptsToUninit (base + BitVec.ofNat 64 startOff) (16 * n) =
      uninitSlots16 base startOff n := by
  induction n generalizing startOff with
  | zero => simp [uninitSlots16]
  | succ m ih =>
    have hmul : 16 * (m + 1) = 16 + 16 * m := by omega
    rw [hmul, AtomSep.ptsToUninit_add (by omega)]
    have hadd : (base + BitVec.ofNat 64 startOff) + BitVec.ofNat 64 16 =
        base + BitVec.ofNat 64 (startOff + 16) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hadd, ih (startOff + 16) (by omega)]
    rfl

/-! ## 4. Byte-Level Equivalences (`bytesToPoly16`, `polyToCenteredI16Bytes`, `PolyBounded16`) -/

private theorem readLE8_eq_word64OfBytesLE (bs : List (BitVec 8)) (off : Nat) :
    readLE bs off 8 = word64OfBytesLE bs off := by
  rw [word64OfBytesLE_eq_packLane64]
  dsimp only [readLE, packLane64]
  rw [show off + 0 = off by omega, show 8 * 0 = 0 by rfl, BitVec.shiftLeft_zero, BitVec.zero_or]

theorem leBytes128_polyVec128_bytesToPoly16 {bs : List (BitVec 8)} (vIdx : Fin 32)
    (hbs : 16 * vIdx.val + 16 ≤ bs.length) :
    leBytes128 (PolyVec128 (bytesToPoly16 bs) vIdx) = (bs.drop (16 * vIdx.val)).take 16 := by
  rw [polyVec128_bytesToPoly16, readLE8_eq_word64OfBytesLE, readLE8_eq_word64OfBytesLE]
  have hw128 : word64OfBytesLE bs (16 * vIdx.val + 8) ++ word64OfBytesLE bs (16 * vIdx.val) =
      word128OfBytesLE (bs.drop (16 * vIdx.val)) 0 := by
    dsimp only [word128OfBytesLE, word64OfBytesLE, word32OfBytesLE]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero]
  rw [hw128, AtomSep.Pure.leBytes128_word128OfBytesLE (by simp only [List.length_drop]; omega),
    List.drop_zero]

private theorem vecs128BytesFrom_bytesToPoly16 {bs : List (BitVec 8)} (k n : Nat)
    (hkn : k + n ≤ 32) (hbs : bs.length = 512) :
    vecs128BytesFrom (PolyVec128 (bytesToPoly16 bs)) k n =
      (bs.drop (16 * k)).take (16 * n) := by
  induction n generalizing k with
  | zero => simp [vecs128BytesFrom]
  | succ m ih =>
    dsimp only [vecs128BytesFrom]
    have hk : k % 32 = k := Nat.mod_eq_of_lt (by omega)
    have hfin : (⟨k % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨k, by omega⟩ := by
      ext; exact hk
    rw [hfin, leBytes128_polyVec128_bytesToPoly16 ⟨k, by omega⟩ (by omega),
      ih (k + 1) (by omega)]
    have hmul : 16 * (m + 1) = 16 + 16 * m := by omega
    rw [hmul]
    have h1 : ((bs.drop (16 * k)).take (16 + 16 * m)).take 16 = (bs.drop (16 * k)).take 16 := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    have h2 : ((bs.drop (16 * k)).take (16 + 16 * m)).drop 16 =
        (bs.drop (16 * (k + 1))).take (16 * m) := by
      rw [List.drop_take, List.drop_drop, show 16 * k + 16 = 16 * (k + 1) by omega,
        Nat.add_sub_cancel_left]
    rw [← h1, ← h2, List.take_append_drop]

theorem poly16VecBytes_bytesToPoly16 {bs : List (BitVec 8)} (hbs : bs.length = 512) :
    poly16VecBytes (bytesToPoly16 bs) = bs := by
  unfold poly16VecBytes vecs128Bytes
  rw [vecs128BytesFrom_bytesToPoly16 0 32 (by omega) hbs]
  simp [hbs]

theorem polyBounded16_mono {b1 b2 : Int} {p : Poly16} (hle : b1 ≤ b2) (h : PolyBounded16 b1 p) :
    PolyBounded16 b2 p :=
  ⟨h.1, fun i hi => ⟨by have := (h.2 i hi).1; omega, by have := (h.2 i hi).2; omega⟩⟩

theorem poly16_eq_centered_of_bounded {p : Poly16} {f : Poly}
    (hbnd : PolyBounded16 1664 p) (hrep : PolyRepresents p f) :
    p = bytesToPoly16 (polyToCenteredI16Bytes f) := by
  rw [bytesToPoly16_polyToCenteredI16Bytes_eq]
  apply Array.ext
  · rw [hbnd.1]; simp
  · intro i h1 h2
    simp only [Array.getElem_ofFn]
    have hi : i < 256 := by simp at h2; exact h2
    have hb := hbnd.2 i hi
    have hr := hrep.2 i hi
    have hget : p.getD i 0#16 = p[i]'h1 := by simp [Array.getD, h1]
    rw [hget] at hb hr
    let c := f.getD i 0 % mlkemQ
    have hc_lt : c < 3329 := Nat.mod_lt _ (by decide)
    let s : Int := if c ≤ 1664 then (c : Int) else (c : Int) - 3329
    have hs_bnd : -1664 ≤ s ∧ s ≤ 1664 := by dsimp [s]; split_ifs <;> omega
    have hs_mod : s % 3329 = ((f.getD i 0 : Nat) : Int) % 3329 := by
      dsimp [s, c, mlkemQ]
      split_ifs <;> omega
    have heq_int : (p[i]'h1).toInt = s := by omega
    apply BitVec.eq_of_toInt_eq
    have hs_lo : -2 ^ (16 - 1) ≤ s := by
      change -32768 ≤ s
      omega
    have hs_hi : s < 2 ^ (16 - 1) := by
      change s < 32768
      omega
    rw [heq_int, BitVec.toInt_ofInt_eq_self (by decide) hs_lo hs_hi]

theorem poly16VecBytes_eq_centered {p : Poly16} {f : Poly}
    (hbnd : PolyBounded16 1664 p) (hrep : PolyRepresents p f) :
    poly16VecBytes p = polyToCenteredI16Bytes f := by
  rw [poly16_eq_centered_of_bounded hbnd hrep,
    poly16VecBytes_bytesToPoly16 (polyToCenteredI16Bytes_length f)]

/-! ## 5. Shared Cross-Phase Stack Slot Bundles (`cbd2CstSlots`, `e2SpillSlots`) -/

/-- The `22` `.rodata` `cbd2` constant vectors spilled at `[sp + 0x750 .. sp + 0x8b0]` (`352` B)
in Phase 2 (`rHat`) and reused in Phase 3 (`e1`, `e2`). -/
@[expose] def cbd2CstSlots (sp : BitVec 64) : SepProp :=
  ptsTo (sp + 0x750#64) .full libcrux_ml_kem_cst16_off180Atom.bytes ∗
  ptsTo (sp + 0x760#64) .full libcrux_ml_kem_cst16_off170Atom.bytes ∗
  ptsTo (sp + 0x770#64) .full libcrux_ml_kem_cst16_off160Atom.bytes ∗
  ptsTo (sp + 0x780#64) .full libcrux_ml_kem_cst16_off150Atom.bytes ∗
  ptsTo (sp + 0x790#64) .full libcrux_ml_kem_cst16_off140Atom.bytes ∗
  ptsTo (sp + 0x7a0#64) .full libcrux_ml_kem_cst16_off130Atom.bytes ∗
  ptsTo (sp + 0x7b0#64) .full libcrux_ml_kem_cst16_off120Atom.bytes ∗
  ptsTo (sp + 0x7c0#64) .full libcrux_ml_kem_cst16_off110Atom.bytes ∗
  ptsTo (sp + 0x7d0#64) .full libcrux_ml_kem_cst16_off100Atom.bytes ∗
  ptsTo (sp + 0x7e0#64) .full libcrux_ml_kem_cst16_offf0Atom.bytes ∗
  ptsTo (sp + 0x7f0#64) .full libcrux_ml_kem_cst16_offe0Atom.bytes ∗
  ptsTo (sp + 0x800#64) .full libcrux_ml_kem_cst16_offd0Atom.bytes ∗
  ptsTo (sp + 0x810#64) .full libcrux_ml_kem_cst16_offc0Atom.bytes ∗
  ptsTo (sp + 0x820#64) .full libcrux_ml_kem_cst16_offb0Atom.bytes ∗
  ptsTo (sp + 0x830#64) .full libcrux_ml_kem_cst16_offa0Atom.bytes ∗
  ptsTo (sp + 0x840#64) .full libcrux_ml_kem_cst16_off70Atom.bytes ∗
  ptsTo (sp + 0x850#64) .full libcrux_ml_kem_cst16_off60Atom.bytes ∗
  ptsTo (sp + 0x860#64) .full libcrux_ml_kem_cst16_off50Atom.bytes ∗
  ptsTo (sp + 0x870#64) .full libcrux_ml_kem_cst16_off40Atom.bytes ∗
  ptsTo (sp + 0x880#64) .full libcrux_ml_kem_cst16_off30Atom.bytes ∗
  ptsTo (sp + 0x890#64) .full libcrux_ml_kem_cst16_off90Atom.bytes ∗
  ptsTo (sp + 0x8a0#64) .full libcrux_ml_kem_cst16_off80Atom.bytes

/-- Byte-list counterpart of `e2RevSlotsFrom` (`16 * n` bytes). -/
@[expose] def e2RevBytesFrom (vecs : Fin 32 → BitVec 128) : Nat → List (BitVec 8)
  | 0 => []
  | n + 1 =>
    leBytes128 (vecs ⟨(3 + n) % 32, Nat.mod_lt _ (by decide)⟩) ++ e2RevBytesFrom vecs n

@[simp] theorem e2RevBytesFrom_length (vecs : Fin 32 → BitVec 128) (n : Nat) :
    (e2RevBytesFrom vecs n).length = 16 * n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [e2RevBytesFrom, List.length_append, AtomSep.length_leBytes128, ih]
    omega

/-- Recursive helper for `e2` vectors `3 + n` down to `3` stored in ascending address order at
`sp + startOff` (`[sp + 0x500 .. sp + 0x6d0)` holds `vecs 31` down to `vecs 3`). -/
@[expose] def e2RevSlotsFrom (sp : BitVec 64) (vecs : Fin 32 → BitVec 128)
    (startOff : Nat) : Nat → SepProp
  | 0 => emp
  | n + 1 =>
    ptsTo (sp + BitVec.ofNat 64 startOff) .full
      (leBytes128 (vecs ⟨(3 + n) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
      e2RevSlotsFrom sp vecs (startOff + 16) n

theorem e2RevSlotsFrom_eq_ptsTo (sp : BitVec 64) (vecs : Fin 32 → BitVec 128)
    (startOff n : Nat) (hbnd : startOff + 16 * n ≤ 2 ^ 64) :
    e2RevSlotsFrom sp vecs startOff n =
      ptsTo (sp + BitVec.ofNat 64 startOff) .full (e2RevBytesFrom vecs n) := by
  induction n generalizing startOff with
  | zero => simp [e2RevSlotsFrom, e2RevBytesFrom]
  | succ m ih =>
    dsimp only [e2RevSlotsFrom, e2RevBytesFrom]
    rw [ih (startOff + 16) (by omega)]
    have hadd : sp + BitVec.ofNat 64 (startOff + 16) =
        (sp + BitVec.ofNat 64 startOff) +
          BitVec.ofNat 64 (leBytes128 (vecs ⟨(3 + m) % 32, Nat.mod_lt _ (by decide)⟩)).length := by
      rw [AtomSep.length_leBytes128, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hadd, ← ptsTo_append (by simp only [AtomSep.length_leBytes128, e2RevBytesFrom_length]; omega)]

/-- The `32` `16`-byte vectors of `e2` spilled across `[sp + 0x500 .. sp + 0x720]` (`544` B,
including the two untouched `16`-byte gaps at `sp + 0x6e0` and `sp + 0x700`). -/
@[expose] def e2SpillSlots (sp : BitVec 64) (vecs : Fin 32 → BitVec 128) : SepProp :=
  e2RevSlotsFrom sp vecs 0x500 29 ∗
  ptsTo (sp + 0x6d0#64) .full (leBytes128 (vecs ⟨2, by decide⟩)) ∗
  ptsToUninit (sp + 0x6e0#64) 16 ∗
  ptsTo (sp + 0x6f0#64) .full (leBytes128 (vecs ⟨1, by decide⟩)) ∗
  ptsToUninit (sp + 0x700#64) 16 ∗
  ptsTo (sp + 0x710#64) .full (leBytes128 (vecs ⟨0, by decide⟩))

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs

