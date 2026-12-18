/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.AutoKeccakEngine -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
import LibsignalBinary.Proofs.Crypto.MlKem.AutoKyberKeccakEngine
meta import Lean
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoMlKemEngine
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoKyberKeccakEngine

/-!
# Encaps Inline `Keccak-f[1600]` Loops `encK0..encK7` (`KyberSampleKeccakEnc`)

Unified `AutoKyberKeccakEngine` proofs for all 8 inline dual-lane NEON `Keccak-f[1600]` loops
in `kyber_encapsulate` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccakEnc

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp MachineRegs Reaches regsOwn ptsTo ptsToUninit)
open AtomSep.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakRoundConstants keccakF1600Round keccakF1600
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoKeccakEngine (
  KeccakKeepX8X9 KeccakKeepX8X9_refl KeccakKeepX8X9_trans
  KeccakKeepX10X11 KeccakKeepX10X11_refl KeccakKeepX10X11_trans
)

attribute [local irreducible] keccakF1600 keccakF1600Round

private inductive VerifyBsKE where
  | err
  | ok (bs : List (BitVec 8))

private noncomputable def fastVerifyNoRelKE :
    AtomSep.ObjLink.CodeWordTree → Nat → List (BitVec 8) → VerifyBsKE :=
  @AtomSep.ObjLink.CodeWordTree.rec (fun _ => Nat → List (BitVec 8) → VerifyBsKE)
    (fun span bs => @Bool.rec (fun _ => VerifyBsKE) .err (.ok bs) (Nat.beq span 0))
    (fun w? span bs =>
      @Bool.rec (fun _ => VerifyBsKE) .err
        (@List.rec (BitVec 8) (fun _ => VerifyBsKE) .err
          (fun b0 bs1 _ => @List.rec (BitVec 8) (fun _ => VerifyBsKE) .err
            (fun b1 bs2 _ => @List.rec (BitVec 8) (fun _ => VerifyBsKE) .err
              (fun b2 bs3 _ => @List.rec (BitVec 8) (fun _ => VerifyBsKE) .err
                (fun b3 bs' _ =>
                  @Option.rec (BitVec 32) (fun _ => VerifyBsKE) .err
                    (fun w =>
                      @Bool.rec (fun _ => VerifyBsKE) .err (.ok bs')
                        (Nat.beq
                          (Nat.add b0.toFin.val
                            (Nat.mul 256 (Nat.add b1.toFin.val
                              (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val))))))
                          w.toFin.val))
                    w?) bs3) bs2) bs1) bs)
        (Nat.beq span 1))
    (fun w span bs =>
      @Bool.rec (fun _ => VerifyBsKE) .err
        (@List.rec (BitVec 8) (fun _ => VerifyBsKE) .err
          (fun b0 bs1 _ => @List.rec (BitVec 8) (fun _ => VerifyBsKE) .err
            (fun b1 bs2 _ => @List.rec (BitVec 8) (fun _ => VerifyBsKE) .err
              (fun b2 bs3 _ => @List.rec (BitVec 8) (fun _ => VerifyBsKE) .err
                (fun b3 bs' _ =>
                  @Bool.rec (fun _ => VerifyBsKE) .err (.ok bs')
                    (Nat.beq
                      (Nat.add b0.toFin.val
                        (Nat.mul 256 (Nat.add b1.toFin.val
                          (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val))))))
                      w.toFin.val)) bs3) bs2) bs1) bs)
        (Nat.beq span 1))
    (fun half _ _ ihl ihr span bs =>
      @Bool.rec (fun _ => VerifyBsKE) .err
        (@VerifyBsKE.rec (fun _ => VerifyBsKE) .err (fun bs1 => ihr (Nat.sub span half) bs1) (ihl half bs))
        (Nat.ble half span))

private theorem shift8_or_eq_add_ke (a b : Nat) (hb : b < 256) :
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

private theorem fastWordEq_ke (b0 b1 b2 b3 : BitVec 8) (w : BitVec 32) :
    Nat.beq
      (Nat.add b0.toFin.val (Nat.mul 256 (Nat.add b1.toFin.val
        (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val))))))
      w.toFin.val = ((b3 ++ b2 ++ b1 ++ b0) == w) := by
  have hval : (b3 ++ b2 ++ b1 ++ b0).toNat =
      b0.toFin.val + 256 * (b1.toFin.val + 256 * (b2.toFin.val + 256 * b3.toFin.val)) := by
    simp only [BitVec.toNat_append]
    rw [shift8_or_eq_add_ke _ _ b2.isLt, shift8_or_eq_add_ke _ _ b1.isLt, shift8_or_eq_add_ke _ _ b0.isLt]
    change _ = b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)); omega
  change Nat.beq _ w.toNat = ((b3 ++ b2 ++ b1 ++ b0) == w)
  have hbeq : ((b3 ++ b2 ++ b1 ++ b0) == w) = Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat := by
    cases h : ((b3 ++ b2 ++ b1 ++ b0) == w)
    · symm; cases hb : Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat
      · rfl
      · have heq := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true hb); subst heq; simp at h
    · symm; rw [beq_iff_eq] at h; subst h; exact Nat.beq_refl _
  rw [hbeq, hval]; rfl

private theorem fastVerifyNoRelKE_sound :
    ∀ (t : AtomSep.ObjLink.CodeWordTree) (span off : Nat) (bs bs' : List (BitVec 8)),
      fastVerifyNoRelKE t span bs = .ok bs' →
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
      change @Bool.rec (fun _ => VerifyBsKE) .err (.ok rest) (Nat.beq _ w.toFin.val) = .ok bs' at h
      rw [fastWordEq_ke] at h
      cases hq : ((b3 ++ b2 ++ b1 ++ b0) == w) <;> simp [hq] at h
      subst h
      unfold AtomSep.ObjLink.verifyCodeWordTreeFor AtomSep.ObjLink.dropRelocsLtFor AtomSep.ObjLink.noRelocAtHeadFor
      simp [hq]
  | .relocLeaf _, 0, _, _, _, h => by cases h
  | .relocLeaf _, _ + 2, _, _, _, h => by cases h
  | .relocLeaf w, 1, _, bs, bs', h => by
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩ <;> try (cases h)
    change @Bool.rec (fun _ => VerifyBsKE) .err (.ok rest) (Nat.beq _ w.toFin.val) = .ok bs' at h
    rw [fastWordEq_ke] at h
    cases hq : ((b3 ++ b2 ++ b1 ++ b0) == w) <;> simp [hq] at h
    subst h
    unfold AtomSep.ObjLink.verifyCodeWordTreeFor
    simp [hq]
  | .branch half l r, span, off, bs, bs', h => by
    change @Bool.rec (fun _ => VerifyBsKE) .err
      (@VerifyBsKE.rec (fun _ => VerifyBsKE) .err (fun bs1 => fastVerifyNoRelKE r (Nat.sub span half) bs1)
        (fastVerifyNoRelKE l half bs)) (Nat.ble half span) = .ok bs' at h
    cases hle : Nat.ble half span
    · rw [hle] at h; cases h
    · rw [hle] at h
      have hle' : half ≤ span := Nat.ble_eq.mp hle
      cases hl : fastVerifyNoRelKE l half bs with
      | err => rw [hl] at h; cases h
      | ok bs1 =>
        rw [hl] at h
        unfold AtomSep.ObjLink.verifyCodeWordTreeFor
        simp only [hle', ↓reduceIte, fastVerifyNoRelKE_sound l half off bs bs1 hl]
        exact fastVerifyNoRelKE_sound r (span - half) (off + 4 * half) bs1 bs' h

private theorem fastVerifyNoRelKEValid_sound
    (tree : AtomSep.ObjLink.CodeWordTree) (atom : AtomSep.ObjLink.CodeAtom) (nWords : Nat)
    (halign : (Nat.max atom.align 4 % 4 == 0) = true)
    (hnorel : atom.relocs = [])
    (h : (@VerifyBsKE.rec (fun _ => Bool) false (fun _ => true)
           (fastVerifyNoRelKE tree nWords atom.bytes)) = true) :
    tree.Valid atom nWords = true := by
  unfold AtomSep.ObjLink.CodeWordTree.Valid AtomSep.ObjLink.CodeWordTree.ValidFor
  change ((Nat.max atom.align 4 % 4 == 0 &&
      AtomSep.ObjLink.relocsSortedFromFor AtomSep.ObjLink.arm64RelocArch 0 atom.relocs &&
      (AtomSep.ObjLink.verifyCodeWordTreeFor AtomSep.ObjLink.arm64RelocArch tree nWords 0
        atom.bytes atom.relocs).isSome) = true)
  cases hv : fastVerifyNoRelKE tree nWords atom.bytes with
  | err => rw [hv] at h; cases h
  | ok bs' =>
    rw [hnorel, fastVerifyNoRelKE_sound tree nWords 0 atom.bytes bs' hv]
    simp_all [AtomSep.ObjLink.relocsSortedFromFor]

local elab "#derive_wtree_norel_ke" id:ident : command => do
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
  let okPrf := Lean.mkAppN (Lean.mkConst ``fastVerifyNoRelKEValid_sound)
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

private noncomputable def checkSlicesKE (xs : List (BitVec 8)) (pos : Nat) :
    List (Nat × List (BitVec 8)) → Bool
  | [] => true
  | (off, sub) :: rest =>
    if off < pos then false
    else
      let xs' := AtomSep.Process.fastDropBytes (off - pos) xs
      match AtomSep.Process.fastMatchBytes sub xs' with
      | none => false
      | some rem => checkSlicesKE rem (off + AtomSep.Process.fastLenBytes sub) rest

private theorem checkSlicesKE_sound :
    ∀ (specs : List (Nat × List (BitVec 8))) (full xs : List (BitVec 8)) (pos : Nat),
      xs = full.drop pos →
      checkSlicesKE xs pos specs = true →
      ∀ p ∈ specs, p.2 = (full.drop p.1).take p.2.length
  | [], _, _, _, _, _, _, hmem => by cases hmem
  | (off, sub) :: rest, full, xs, pos, hxs, hchk, p, hmem => by
    unfold checkSlicesKE at hchk
    by_cases hlt : off < pos
    · simp [hlt] at hchk
    · simp only [hlt, ↓reduceIte] at hchk
      cases hm : AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes (off - pos) xs) with
      | none => rw [hm] at hchk; cases hchk
      | some rem =>
        rw [hm] at hchk
        have hdrop : full.drop off = sub ++ rem := by
          have h1 := AtomSep.Process.fastMatchBytes_sound sub hm
          rw [AtomSep.Process.fastDropBytes_eq_drop, hxs, List.drop_drop] at h1
          have hadd : pos + (off - pos) = off := by omega
          rw [hadd] at h1
          exact h1
        have hrem : rem = full.drop (off + AtomSep.Process.fastLenBytes sub) := by
          rw [AtomSep.Process.fastLenBytes_eq_length, ← List.drop_drop, hdrop, List.drop_left]
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · rw [hdrop, List.take_left]
        · exact checkSlicesKE_sound rest full rem (off + AtomSep.Process.fastLenBytes sub) hrem hchk p hmem'

@[expose] def encK0Atom : CodeAtom := subAtom 1010 (slice_atom_bytes% kyberEncapsNeonAtom 0x88c 0x318)
@[expose] def encK1Atom : CodeAtom := subAtom 1011 (slice_atom_bytes% kyberEncapsNeonAtom 0xc68 0x2fc)
@[expose] def encK2Atom : CodeAtom := subAtom 1012 (slice_atom_bytes% kyberEncapsNeonAtom 0x1018 0x318)
@[expose] def encK3Atom : CodeAtom := subAtom 1013 (slice_atom_bytes% kyberEncapsNeonAtom 0x13a4 0x344)
@[expose] def encK4Atom : CodeAtom := subAtom 1014 (slice_atom_bytes% kyberEncapsNeonAtom 0x1798 0x32c)
@[expose] def encK5Atom : CodeAtom := subAtom 1015 (slice_atom_bytes% kyberEncapsNeonAtom 0x1b5c 0x334)
@[expose] def encK6Atom : CodeAtom := subAtom 1016 (slice_atom_bytes% kyberEncapsNeonAtom 0x2a08 0x338)
@[expose] def encK7Atom : CodeAtom := subAtom 1017 (slice_atom_bytes% kyberEncapsNeonAtom 0x2e8c 0x33c)

#derive_wtree_norel_ke encK0Atom
#derive_wtree_norel_ke encK1Atom
#derive_wtree_norel_ke encK2Atom
#derive_wtree_norel_ke encK3Atom
#derive_wtree_norel_ke encK4Atom
#derive_wtree_norel_ke encK5Atom
#derive_wtree_norel_ke encK6Atom
#derive_wtree_norel_ke encK7Atom

private theorem encK_all_slices :
    ∀ p ∈ [(0x88c, encK0Atom.bytes), (0xc68, encK1Atom.bytes), (0x1018, encK2Atom.bytes),
           (0x13a4, encK3Atom.bytes), (0x1798, encK4Atom.bytes), (0x1b5c, encK5Atom.bytes),
           (0x2a08, encK6Atom.bytes), (0x2e8c, encK7Atom.bytes)],
      p.2 = (kyberEncapsNeonAtom.bytes.drop p.1).take p.2.length :=
  checkSlicesKE_sound _ kyberEncapsNeonAtom.bytes kyberEncapsNeonAtom.bytes 0 (List.drop_zero.symm) rfl

private theorem encK_norel_all :
    kyberEncapsNeonAtom.relocs.all (fun r =>
      decide ((r.offset < 0x88c ∨ 0x88c + 0x318 ≤ r.offset) ∧
              (r.offset < 0xc68 ∨ 0xc68 + 0x2fc ≤ r.offset) ∧
              (r.offset < 0x1018 ∨ 0x1018 + 0x318 ≤ r.offset) ∧
              (r.offset < 0x13a4 ∨ 0x13a4 + 0x344 ≤ r.offset) ∧
              (r.offset < 0x1798 ∨ 0x1798 + 0x32c ≤ r.offset) ∧
              (r.offset < 0x1b5c ∨ 0x1b5c + 0x334 ≤ r.offset) ∧
              (r.offset < 0x2a08 ∨ 0x2a08 + 0x338 ≤ r.offset) ∧
              (r.offset < 0x2e8c ∨ 0x2e8c + 0x33c ≤ r.offset))) = true := by
  decide

private theorem encK_norel_of_all {start len : Nat}
    (himp : ∀ o : Nat,
      ((o < 0x88c ∨ 0x88c + 0x318 ≤ o) ∧ (o < 0xc68 ∨ 0xc68 + 0x2fc ≤ o) ∧
       (o < 0x1018 ∨ 0x1018 + 0x318 ≤ o) ∧ (o < 0x13a4 ∨ 0x13a4 + 0x344 ≤ o) ∧
       (o < 0x1798 ∨ 0x1798 + 0x32c ≤ o) ∧ (o < 0x1b5c ∨ 0x1b5c + 0x334 ≤ o) ∧
       (o < 0x2a08 ∨ 0x2a08 + 0x338 ≤ o) ∧ (o < 0x2e8c ∨ 0x2e8c + 0x33c ≤ o)) →
      o < start ∨ start + len ≤ o) :
    kyberEncapsNeonAtom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true := by
  have hall := List.all_eq_true.mp encK_norel_all
  rw [List.all_eq_true]
  intro r hr
  exact decide_eq_true (himp r.offset (of_decide_eq_true (hall r hr)))

local macro "def_encK_atom " nm:ident nmLen:ident nmNorel:ident nmAlign:ident nmSub:ident
    idx:num off:num len:num keep:ident kRefl:ident kTrans:ident kBase:ident kBaseR:ident kBaseT:ident : command => `(
  theorem $nmLen : ($nm).bytes.length = $len := by rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl
  theorem $nmNorel : ($nm).relocs = [] := rfl
  theorem $nmAlign : Nat.max ($nm).align 4 % 4 = 0 := rfl
  theorem $nmSub (pl : LinkPlacement) :
      CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
        CodeAtomLoaded $nm (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + BitVec.ofNat 64 $off)) := by
    rw [show $nm = subAtom $idx ($nm).bytes from rfl]
    exact codeAtomLoaded_subslice_noRelocs (start := $off) (len := $len)
      kyberEncapsNeonAtom_bytes_len
      (by rw [← $nmLen]; exact encK_all_slices ($off, ($nm).bytes) (by simp))
      (by decide) (by decide) rfl (by decide)
      (encK_norel_of_all (fun _ h => by omega))
  abbrev $keep := $kBase
  abbrev $kRefl := @$kBaseR
  abbrev $kTrans := @$kBaseT)

def_encK_atom encK0Atom encK0Atom_len encK0Atom_norel encK0Atom_align encK0Atom_sub
  1010 0x88c 0x318 encK0Keep encK0Keep_refl encK0Keep_trans KeccakKeepX8X9 KeccakKeepX8X9_refl KeccakKeepX8X9_trans

@[expose] def encK0Mem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x690#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
  ptsToUninit (sp + 0x610#64) 16 ∗ ptsToUninit (sp + 0x620#64) 16 ∗ ptsToUninit (sp + 0x630#64) 16 ∗
  ptsToUninit (sp + 0x640#64) 16 ∗ ptsToUninit (sp + 0x6a0#64) 16 ∗ ptsToUninit (sp + 0x6b0#64) 16 ∗
  ptsToUninit (sp + 0x6c0#64) 16 ∗ ptsToUninit (sp + 0x830#64) 16 ∗ ptsToUninit (sp + 0x9a0#64) 16

@[expose] def encK0ExitMem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x610#64) .full (leBytes128 (dualLane s0 s1 1)) ∗ ptsTo (sp + 0x620#64) .full (leBytes128 (dualLane s0 s1 2)) ∗
  ptsTo (sp + 0x690#64) .full (leBytes128 (dualLane s0 s1 7)) ∗ ptsTo (sp + 0x830#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsToUninit (sp + 0x630#64) 16 ∗ ptsToUninit (sp + 0x640#64) 16 ∗ ptsToUninit (sp + 0x6a0#64) 16 ∗
  ptsToUninit (sp + 0x6b0#64) 16 ∗ ptsToUninit (sp + 0x6c0#64) 16 ∗ ptsToUninit (sp + 0x9a0#64) 16

@[expose] def encK0VState (rb : MachineRegs) (s0 s1 : KeccakState) : Prop :=
  rb.simd.v0 = dualLane s0 s1 0 ∧ rb.simd.v24 = dualLane s0 s1 1 ∧ rb.simd.v29 = dualLane s0 s1 2 ∧
  rb.simd.v5 = dualLane s0 s1 3 ∧ rb.simd.v14 = dualLane s0 s1 4 ∧ rb.simd.v19 = dualLane s0 s1 5 ∧
  rb.simd.v23 = dualLane s0 s1 6 ∧ rb.simd.v12 = dualLane s0 s1 8 ∧ rb.simd.v11 = dualLane s0 s1 9 ∧
  rb.simd.v21 = dualLane s0 s1 10 ∧ rb.simd.v22 = dualLane s0 s1 11 ∧ rb.simd.v27 = dualLane s0 s1 12 ∧
  rb.simd.v9 = dualLane s0 s1 13 ∧ rb.simd.v15 = dualLane s0 s1 14 ∧ rb.simd.v13 = dualLane s0 s1 15 ∧
  rb.simd.v31 = dualLane s0 s1 16 ∧ rb.simd.v30 = dualLane s0 s1 17 ∧ rb.simd.v26 = dualLane s0 s1 18 ∧
  rb.simd.v7 = dualLane s0 s1 19 ∧ rb.simd.v25 = dualLane s0 s1 20 ∧ rb.simd.v28 = dualLane s0 s1 21 ∧
  rb.simd.v8 = dualLane s0 s1 22 ∧ rb.simd.v17 = dualLane s0 s1 23 ∧ rb.simd.v20 = dualLane s0 s1 24

set_option maxHeartbeats 400000 in
theorem encK0_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x9b0 ≤ 2 ^ 64)
    (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x21 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x8 = 0#64) (hv : encK0VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, encK0Keep rb rb' → rb'.x8 = 0xc0#64 →
      encK0VState rb' (keccakF1600 s0) (keccakF1600 s1) →
      Reaches onExit (pl.atomAddr encK0Atom.id + 0x318#64)
        (CodeAtomLoaded encK0Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          encK0ExitMem sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl.atomAddr encK0Atom.id)
      (CodeAtomLoaded encK0Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
        encK0Mem sp s0 s1 ∗ R) post := by
  let _ := hspBnd
  prove_kyber_keccak24 encK0Atom encK0Atom_len encK0Atom_norel encK0Atom_align
    encK0Mem encK0ExitMem encK0VState hsp16 0x298 0x314 0x318 9 0 4

def_encK_atom encK1Atom encK1Atom_len encK1Atom_norel encK1Atom_align encK1Atom_sub
  1011 0xc68 0x2fc encK1Keep encK1Keep_refl encK1Keep_trans KeccakKeepX8X9 KeccakKeepX8X9_refl KeccakKeepX8X9_trans

@[expose] def encK1Mem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x5e0#64) .full (leBytes128 (dualLane s0 s1 7)) ∗ ptsTo (sp + 0x600#64) .full (leBytes128 (dualLane s0 s1 9)) ∗
  ptsTo (sp + 0x780#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x5d0#64) 16 ∗ ptsToUninit (sp + 0x5f0#64) 16 ∗ ptsToUninit (sp + 0x670#64) 16 ∗
  ptsToUninit (sp + 0x680#64) 16 ∗ ptsToUninit (sp + 0x810#64) 16 ∗ ptsToUninit (sp + 0x940#64) 16 ∗
  ptsToUninit (sp + 0x9a0#64) 16

@[expose] def encK1ExitMem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x5d0#64) .full (leBytes128 (dualLane s0 s1 1)) ∗ ptsTo (sp + 0x5e0#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
  ptsTo (sp + 0x600#64) .full (leBytes128 (dualLane s0 s1 9)) ∗ ptsTo (sp + 0x780#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x5f0#64) 16 ∗ ptsToUninit (sp + 0x670#64) 16 ∗ ptsToUninit (sp + 0x680#64) 16 ∗
  ptsToUninit (sp + 0x810#64) 16 ∗ ptsToUninit (sp + 0x940#64) 16 ∗ ptsToUninit (sp + 0x9a0#64) 16

@[expose] def encK1VState (rb : MachineRegs) (s0 s1 : KeccakState) : Prop :=
  rb.simd.v6 = dualLane s0 s1 0 ∧ rb.simd.v23 = dualLane s0 s1 1 ∧ rb.simd.v28 = dualLane s0 s1 2 ∧
  rb.simd.v8 = dualLane s0 s1 3 ∧ rb.simd.v20 = dualLane s0 s1 5 ∧ rb.simd.v22 = dualLane s0 s1 6 ∧
  rb.simd.v9 = dualLane s0 s1 8 ∧ rb.simd.v15 = dualLane s0 s1 10 ∧ rb.simd.v14 = dualLane s0 s1 11 ∧
  rb.simd.v30 = dualLane s0 s1 12 ∧ rb.simd.v26 = dualLane s0 s1 13 ∧ rb.simd.v12 = dualLane s0 s1 14 ∧
  rb.simd.v25 = dualLane s0 s1 15 ∧ rb.simd.v29 = dualLane s0 s1 16 ∧ rb.simd.v4 = dualLane s0 s1 17 ∧
  rb.simd.v11 = dualLane s0 s1 18 ∧ rb.simd.v17 = dualLane s0 s1 19 ∧ rb.simd.v16 = dualLane s0 s1 20 ∧
  rb.simd.v27 = dualLane s0 s1 21 ∧ rb.simd.v31 = dualLane s0 s1 22 ∧ rb.simd.v18 = dualLane s0 s1 23 ∧
  rb.simd.v19 = dualLane s0 s1 24

set_option maxHeartbeats 400000 in
theorem encK1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x9b0 ≤ 2 ^ 64)
    (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x21 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x8 = 0#64) (hv : encK1VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, encK1Keep rb rb' → rb'.x8 = 0xc0#64 →
      encK1VState rb' (keccakF1600 s0) (keccakF1600 s1) →
      Reaches onExit (pl.atomAddr encK1Atom.id + 0x2fc#64)
        (CodeAtomLoaded encK1Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          encK1ExitMem sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl.atomAddr encK1Atom.id)
      (CodeAtomLoaded encK1Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
        encK1Mem sp s0 s1 ∗ R) post := by
  let _ := hspBnd
  prove_kyber_keccak24 encK1Atom encK1Atom_len encK1Atom_norel encK1Atom_align
    encK1Mem encK1ExitMem encK1VState hsp16 0x2a0 0x2f8 0x2fc 9 0 6

def_encK_atom encK2Atom encK2Atom_len encK2Atom_norel encK2Atom_align encK2Atom_sub
  1012 0x1018 0x318 encK2Keep encK2Keep_refl encK2Keep_trans KeccakKeepX8X9 KeccakKeepX8X9_refl KeccakKeepX8X9_trans

@[expose] def encK2Mem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x660#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x510#64) 16 ∗ ptsToUninit (sp + 0x520#64) 16 ∗ ptsToUninit (sp + 0x530#64) 16 ∗
  ptsToUninit (sp + 0x540#64) 16 ∗ ptsToUninit (sp + 0x550#64) 16 ∗ ptsToUninit (sp + 0x5b0#64) 16 ∗
  ptsToUninit (sp + 0x5c0#64) 16 ∗ ptsToUninit (sp + 0x820#64) 16 ∗ ptsToUninit (sp + 0x960#64) 16 ∗
  ptsToUninit (sp + 0x9a0#64) 16

@[expose] def encK2ExitMem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x510#64) .full (leBytes128 (dualLane s0 s1 1)) ∗ ptsTo (sp + 0x520#64) .full (leBytes128 (dualLane s0 s1 2)) ∗
  ptsTo (sp + 0x530#64) .full (leBytes128 (dualLane s0 s1 3)) ∗ ptsTo (sp + 0x660#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x540#64) 16 ∗ ptsToUninit (sp + 0x550#64) 16 ∗ ptsToUninit (sp + 0x5b0#64) 16 ∗
  ptsToUninit (sp + 0x5c0#64) 16 ∗ ptsToUninit (sp + 0x820#64) 16 ∗ ptsToUninit (sp + 0x960#64) 16 ∗
  ptsToUninit (sp + 0x9a0#64) 16

@[expose] def encK2VState (rb : MachineRegs) (s0 s1 : KeccakState) : Prop :=
  rb.simd.v14 = dualLane s0 s1 0 ∧ rb.simd.v2 = dualLane s0 s1 1 ∧ rb.simd.v7 = dualLane s0 s1 2 ∧
  rb.simd.v31 = dualLane s0 s1 3 ∧ rb.simd.v18 = dualLane s0 s1 5 ∧ rb.simd.v23 = dualLane s0 s1 6 ∧
  rb.simd.v29 = dualLane s0 s1 7 ∧ rb.simd.v8 = dualLane s0 s1 8 ∧ rb.simd.v9 = dualLane s0 s1 9 ∧
  rb.simd.v20 = dualLane s0 s1 10 ∧ rb.simd.v26 = dualLane s0 s1 11 ∧ rb.simd.v30 = dualLane s0 s1 12 ∧
  rb.simd.v15 = dualLane s0 s1 13 ∧ rb.simd.v12 = dualLane s0 s1 14 ∧ rb.simd.v11 = dualLane s0 s1 15 ∧
  rb.simd.v25 = dualLane s0 s1 16 ∧ rb.simd.v13 = dualLane s0 s1 17 ∧ rb.simd.v10 = dualLane s0 s1 18 ∧
  rb.simd.v6 = dualLane s0 s1 19 ∧ rb.simd.v24 = dualLane s0 s1 20 ∧ rb.simd.v27 = dualLane s0 s1 21 ∧
  rb.simd.v19 = dualLane s0 s1 22 ∧ rb.simd.v16 = dualLane s0 s1 23 ∧ rb.simd.v17 = dualLane s0 s1 24

set_option maxHeartbeats 400000 in
theorem encK2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x9b0 ≤ 2 ^ 64)
    (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x21 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x8 = 0#64) (hv : encK2VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, encK2Keep rb rb' → rb'.x8 = 0xc0#64 →
      encK2VState rb' (keccakF1600 s0) (keccakF1600 s1) →
      Reaches onExit (pl.atomAddr encK2Atom.id + 0x318#64)
        (CodeAtomLoaded encK2Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          encK2ExitMem sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl.atomAddr encK2Atom.id)
      (CodeAtomLoaded encK2Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
        encK2Mem sp s0 s1 ∗ R) post := by
  let _ := hspBnd
  prove_kyber_keccak24 encK2Atom encK2Atom_len encK2Atom_norel encK2Atom_align
    encK2Mem encK2ExitMem encK2VState hsp16 0x2c4 0x314 0x318 9 0 6

def_encK_atom encK3Atom encK3Atom_len encK3Atom_norel encK3Atom_align encK3Atom_sub
  1013 0x13a4 0x344 encK3Keep encK3Keep_refl encK3Keep_trans KeccakKeepX8X9 KeccakKeepX8X9_refl KeccakKeepX8X9_trans

@[expose] def encK3Mem (sp : BitVec 64) (_s0 _s1 : KeccakState) : SepProp :=
  ptsToUninit (sp + 0x6e0#64) 16 ∗ ptsToUninit (sp + 0x720#64) 16 ∗ ptsToUninit (sp + 0x730#64) 16 ∗
  ptsToUninit (sp + 0x740#64) 16 ∗ ptsToUninit (sp + 0x750#64) 16 ∗ ptsToUninit (sp + 0x760#64) 16 ∗
  ptsToUninit (sp + 0x820#64) 16 ∗ ptsToUninit (sp + 0x930#64) 16 ∗ ptsToUninit (sp + 0x950#64) 16 ∗
  ptsToUninit (sp + 0x960#64) 16 ∗ ptsToUninit (sp + 0x970#64) 16 ∗ ptsToUninit (sp + 0x980#64) 16 ∗
  ptsToUninit (sp + 0x990#64) 16 ∗ ptsToUninit (sp + 0x9a0#64) 16

@[expose] def encK3ExitMem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x6e0#64) .full (leBytes128 (dualLane s0 s1 5)) ∗ ptsTo (sp + 0x730#64) .full (leBytes128 (dualLane s0 s1 6)) ∗
  ptsTo (sp + 0x950#64) .full (leBytes128 (dualLane s0 s1 3)) ∗ ptsTo (sp + 0x990#64) .full (leBytes128 (dualLane s0 s1 2)) ∗
  ptsTo (sp + 0x9a0#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x720#64) 16 ∗ ptsToUninit (sp + 0x740#64) 16 ∗ ptsToUninit (sp + 0x750#64) 16 ∗
  ptsToUninit (sp + 0x760#64) 16 ∗ ptsToUninit (sp + 0x820#64) 16 ∗ ptsToUninit (sp + 0x930#64) 16 ∗
  ptsToUninit (sp + 0x960#64) 16 ∗ ptsToUninit (sp + 0x970#64) 16 ∗ ptsToUninit (sp + 0x980#64) 16

@[expose] def encK3VState (rb : MachineRegs) (s0 s1 : KeccakState) : Prop :=
  rb.simd.v6 = dualLane s0 s1 0 ∧ rb.simd.v8 = dualLane s0 s1 1 ∧ rb.simd.v7 = dualLane s0 s1 2 ∧
  rb.simd.v4 = dualLane s0 s1 3 ∧ rb.simd.v23 = dualLane s0 s1 4 ∧ rb.simd.v18 = dualLane s0 s1 5 ∧
  rb.simd.v14 = dualLane s0 s1 6 ∧ rb.simd.v22 = dualLane s0 s1 7 ∧ rb.simd.v29 = dualLane s0 s1 8 ∧
  rb.simd.v9 = dualLane s0 s1 9 ∧ rb.simd.v11 = dualLane s0 s1 10 ∧ rb.simd.v10 = dualLane s0 s1 11 ∧
  rb.simd.v24 = dualLane s0 s1 12 ∧ rb.simd.v15 = dualLane s0 s1 13 ∧ rb.simd.v12 = dualLane s0 s1 14 ∧
  rb.simd.v30 = dualLane s0 s1 15 ∧ rb.simd.v25 = dualLane s0 s1 16 ∧ rb.simd.v13 = dualLane s0 s1 17 ∧
  rb.simd.v21 = dualLane s0 s1 18 ∧ rb.simd.v26 = dualLane s0 s1 19 ∧ rb.simd.v28 = dualLane s0 s1 20 ∧
  rb.simd.v27 = dualLane s0 s1 21 ∧ rb.simd.v19 = dualLane s0 s1 22 ∧ rb.simd.v16 = dualLane s0 s1 23 ∧
  rb.simd.v17 = dualLane s0 s1 24

set_option maxHeartbeats 400000 in
theorem encK3_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x9b0 ≤ 2 ^ 64)
    (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x21 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x8 = 0#64) (hv : encK3VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, encK3Keep rb rb' → rb'.x8 = 0xc0#64 →
      encK3VState rb' (keccakF1600 s0) (keccakF1600 s1) →
      Reaches onExit (pl.atomAddr encK3Atom.id + 0x344#64)
        (CodeAtomLoaded encK3Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          encK3ExitMem sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl.atomAddr encK3Atom.id)
      (CodeAtomLoaded encK3Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
        encK3Mem sp s0 s1 ∗ R) post := by
  let _ := hspBnd
  prove_kyber_keccak24 encK3Atom encK3Atom_len encK3Atom_norel encK3Atom_align
    encK3Mem encK3ExitMem encK3VState hsp16 0x2e0 0x340 0x344 9 0 3

def_encK_atom encK4Atom encK4Atom_len encK4Atom_norel encK4Atom_align encK4Atom_sub
  1014 0x1798 0x32c encK4Keep encK4Keep_refl encK4Keep_trans KeccakKeepX8X9 KeccakKeepX8X9_refl KeccakKeepX8X9_trans

@[expose] def encK4Mem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x650#64) .full (leBytes128 (dualLane s0 s1 3)) ∗ ptsTo (sp + 0x770#64) .full (leBytes128 (dualLane s0 s1 8)) ∗
  ptsTo (sp + 0x7d0#64) .full (leBytes128 (dualLane s0 s1 9)) ∗ ptsTo (sp + 0x7f0#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x500#64) 16 ∗ ptsToUninit (sp + 0x560#64) 16 ∗ ptsToUninit (sp + 0x570#64) 16 ∗
  ptsToUninit (sp + 0x580#64) 16 ∗ ptsToUninit (sp + 0x590#64) 16 ∗ ptsToUninit (sp + 0x5a0#64) 16 ∗
  ptsToUninit (sp + 0x940#64) 16 ∗ ptsToUninit (sp + 0x970#64) 16 ∗ ptsToUninit (sp + 0x980#64) 16

@[expose] def encK4ExitMem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x500#64) .full (leBytes128 (dualLane s0 s1 1)) ∗ ptsTo (sp + 0x650#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x770#64) .full (leBytes128 (dualLane s0 s1 8)) ∗ ptsTo (sp + 0x7d0#64) .full (leBytes128 (dualLane s0 s1 9)) ∗
  ptsTo (sp + 0x7f0#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x560#64) 16 ∗ ptsToUninit (sp + 0x570#64) 16 ∗ ptsToUninit (sp + 0x580#64) 16 ∗
  ptsToUninit (sp + 0x590#64) 16 ∗ ptsToUninit (sp + 0x5a0#64) 16 ∗ ptsToUninit (sp + 0x940#64) 16 ∗
  ptsToUninit (sp + 0x970#64) 16 ∗ ptsToUninit (sp + 0x980#64) 16

@[expose] def encK4VState (rb : MachineRegs) (s0 s1 : KeccakState) : Prop :=
  rb.simd.v14 = dualLane s0 s1 0 ∧ rb.simd.v15 = dualLane s0 s1 1 ∧ rb.simd.v9 = dualLane s0 s1 2 ∧
  rb.simd.v18 = dualLane s0 s1 5 ∧ rb.simd.v22 = dualLane s0 s1 6 ∧ rb.simd.v11 = dualLane s0 s1 7 ∧
  rb.simd.v29 = dualLane s0 s1 10 ∧ rb.simd.v13 = dualLane s0 s1 11 ∧ rb.simd.v12 = dualLane s0 s1 12 ∧
  rb.simd.v25 = dualLane s0 s1 13 ∧ rb.simd.v10 = dualLane s0 s1 14 ∧ rb.simd.v31 = dualLane s0 s1 15 ∧
  rb.simd.v20 = dualLane s0 s1 16 ∧ rb.simd.v28 = dualLane s0 s1 17 ∧ rb.simd.v27 = dualLane s0 s1 18 ∧
  rb.simd.v17 = dualLane s0 s1 19 ∧ rb.simd.v30 = dualLane s0 s1 20 ∧ rb.simd.v23 = dualLane s0 s1 21 ∧
  rb.simd.v21 = dualLane s0 s1 22 ∧ rb.simd.v26 = dualLane s0 s1 23 ∧ rb.simd.v16 = dualLane s0 s1 24

set_option maxHeartbeats 400000 in
theorem encK4_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x990 ≤ 2 ^ 64)
    (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x21 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x8 = 0#64) (hv : encK4VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, encK4Keep rb rb' → rb'.x8 = 0xc0#64 →
      encK4VState rb' (keccakF1600 s0) (keccakF1600 s1) →
      Reaches onExit (pl.atomAddr encK4Atom.id + 0x32c#64)
        (CodeAtomLoaded encK4Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          encK4ExitMem sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl.atomAddr encK4Atom.id)
      (CodeAtomLoaded encK4Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
        encK4Mem sp s0 s1 ∗ R) post := by
  let _ := hspBnd
  prove_kyber_keccak24 encK4Atom encK4Atom_len encK4Atom_norel encK4Atom_align
    encK4Mem encK4ExitMem encK4VState hsp16 0x2a4 0x328 0x32c 9 0 1

def_encK_atom encK5Atom encK5Atom_len encK5Atom_norel encK5Atom_align encK5Atom_sub
  1015 0x1b5c 0x334 encK5Keep encK5Keep_refl encK5Keep_trans KeccakKeepX8X9 KeccakKeepX8X9_refl KeccakKeepX8X9_trans

@[expose] def encK5Mem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x700#64) .full (leBytes128 (dualLane s0 s1 12)) ∗ ptsTo (sp + 0x790#64) .full (leBytes128 (dualLane s0 s1 15)) ∗
  ptsTo (sp + 0x7b0#64) .full (leBytes128 (dualLane s0 s1 7)) ∗ ptsTo (sp + 0x8d0#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x8e0#64) .full (leBytes128 (dualLane s0 s1 5)) ∗ ptsTo (sp + 0x8f0#64) .full (leBytes128 (dualLane s0 s1 13)) ∗
  ptsTo (sp + 0x910#64) .full (leBytes128 (dualLane s0 s1 6)) ∗ ptsTo (sp + 0x980#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x6f0#64) 16 ∗ ptsToUninit (sp + 0x710#64) 16 ∗ ptsToUninit (sp + 0x7a0#64) 16 ∗
  ptsToUninit (sp + 0x7c0#64) 16 ∗ ptsToUninit (sp + 0x810#64) 16 ∗ ptsToUninit (sp + 0x900#64) 16 ∗
  ptsToUninit (sp + 0x920#64) 16 ∗ ptsToUninit (sp + 0x940#64) 16 ∗ ptsToUninit (sp + 0x970#64) 16

abbrev encK5ExitMem := encK5Mem

@[expose] def encK5VState (rb : MachineRegs) (s0 s1 : KeccakState) : Prop :=
  rb.simd.v2 = dualLane s0 s1 0 ∧ rb.simd.v5 = dualLane s0 s1 1 ∧ rb.simd.v11 = dualLane s0 s1 2 ∧
  rb.simd.v8 = dualLane s0 s1 8 ∧ rb.simd.v1 = dualLane s0 s1 9 ∧ rb.simd.v12 = dualLane s0 s1 10 ∧
  rb.simd.v14 = dualLane s0 s1 11 ∧ rb.simd.v7 = dualLane s0 s1 14 ∧ rb.simd.v3 = dualLane s0 s1 16 ∧
  rb.simd.v6 = dualLane s0 s1 17 ∧ rb.simd.v24 = dualLane s0 s1 18 ∧ rb.simd.v29 = dualLane s0 s1 19 ∧
  rb.simd.v31 = dualLane s0 s1 20 ∧ rb.simd.v15 = dualLane s0 s1 21 ∧ rb.simd.v4 = dualLane s0 s1 22 ∧
  rb.simd.v26 = dualLane s0 s1 23 ∧ rb.simd.v16 = dualLane s0 s1 24

set_option maxHeartbeats 400000 in
theorem encK5_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x990 ≤ 2 ^ 64)
    (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x21 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x8 = 0#64) (hv : encK5VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, encK5Keep rb rb' → rb'.x8 = 0xc0#64 →
      encK5VState rb' (keccakF1600 s0) (keccakF1600 s1) →
      Reaches onExit (pl.atomAddr encK5Atom.id + 0x334#64)
        (CodeAtomLoaded encK5Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          encK5ExitMem sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl.atomAddr encK5Atom.id)
      (CodeAtomLoaded encK5Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
        encK5Mem sp s0 s1 ∗ R) post := by
  let _ := hspBnd
  prove_kyber_keccak24 encK5Atom encK5Atom_len encK5Atom_norel encK5Atom_align
    encK5Mem encK5Mem encK5VState hsp16 0x290 0x330 0x334 9 0 21

def_encK_atom encK6Atom encK6Atom_len encK6Atom_norel encK6Atom_align encK6Atom_sub
  1016 0x2a08 0x338 encK6Keep encK6Keep_refl encK6Keep_trans KeccakKeepX8X9 KeccakKeepX8X9_refl KeccakKeepX8X9_trans

@[expose] def encK6Mem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x850#64) .full (leBytes128 (dualLane s0 s1 15)) ∗
  ptsToUninit (sp + 0x830#64) 16 ∗ ptsToUninit (sp + 0x860#64) 16 ∗ ptsToUninit (sp + 0x890#64) 16 ∗
  ptsToUninit (sp + 0x8a0#64) 16 ∗ ptsToUninit (sp + 0x8b0#64) 16 ∗ ptsToUninit (sp + 0x8c0#64) 16 ∗
  ptsToUninit (sp + 0x930#64) 16 ∗ ptsToUninit (sp + 0x950#64) 16 ∗ ptsToUninit (sp + 0x960#64) 16 ∗
  ptsToUninit (sp + 0x990#64) 16 ∗ ptsToUninit (sp + 0x9a0#64) 16

@[expose] def encK6ExitMem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x850#64) .full (leBytes128 (dualLane s0 s1 15)) ∗ ptsTo (sp + 0x860#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
  ptsTo (sp + 0x990#64) .full (leBytes128 (dualLane s0 s1 2)) ∗ ptsTo (sp + 0x9a0#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x830#64) 16 ∗ ptsToUninit (sp + 0x890#64) 16 ∗ ptsToUninit (sp + 0x8a0#64) 16 ∗
  ptsToUninit (sp + 0x8b0#64) 16 ∗ ptsToUninit (sp + 0x8c0#64) 16 ∗ ptsToUninit (sp + 0x930#64) 16 ∗
  ptsToUninit (sp + 0x950#64) 16 ∗ ptsToUninit (sp + 0x960#64) 16

@[expose] def encK6VState (rb : MachineRegs) (s0 s1 : KeccakState) : Prop :=
  rb.simd.v1 = dualLane s0 s1 0 ∧ rb.simd.v5 = dualLane s0 s1 1 ∧ rb.simd.v15 = dualLane s0 s1 2 ∧
  rb.simd.v11 = dualLane s0 s1 3 ∧ rb.simd.v3 = dualLane s0 s1 4 ∧ rb.simd.v2 = dualLane s0 s1 5 ∧
  rb.simd.v27 = dualLane s0 s1 6 ∧ rb.simd.v22 = dualLane s0 s1 7 ∧ rb.simd.v9 = dualLane s0 s1 8 ∧
  rb.simd.v31 = dualLane s0 s1 9 ∧ rb.simd.v4 = dualLane s0 s1 10 ∧ rb.simd.v25 = dualLane s0 s1 11 ∧
  rb.simd.v26 = dualLane s0 s1 12 ∧ rb.simd.v14 = dualLane s0 s1 13 ∧ rb.simd.v17 = dualLane s0 s1 14 ∧
  rb.simd.v12 = dualLane s0 s1 16 ∧ rb.simd.v16 = dualLane s0 s1 17 ∧ rb.simd.v28 = dualLane s0 s1 18 ∧
  rb.simd.v23 = dualLane s0 s1 19 ∧ rb.simd.v10 = dualLane s0 s1 20 ∧ rb.simd.v29 = dualLane s0 s1 21 ∧
  rb.simd.v24 = dualLane s0 s1 22 ∧ rb.simd.v6 = dualLane s0 s1 23 ∧ rb.simd.v13 = dualLane s0 s1 24

set_option maxHeartbeats 400000 in
theorem encK6_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x9b0 ≤ 2 ^ 64)
    (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x21 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x8 = 0#64) (hv : encK6VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, encK6Keep rb rb' → rb'.x8 = 0xc0#64 →
      encK6VState rb' (keccakF1600 s0) (keccakF1600 s1) →
      Reaches onExit (pl.atomAddr encK6Atom.id + 0x338#64)
        (CodeAtomLoaded encK6Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          encK6ExitMem sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl.atomAddr encK6Atom.id)
      (CodeAtomLoaded encK6Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
        encK6Mem sp s0 s1 ∗ R) post := by
  let _ := hspBnd
  prove_kyber_keccak24 encK6Atom encK6Atom_len encK6Atom_norel encK6Atom_align
    encK6Mem encK6ExitMem encK6VState hsp16 0x2ac 0x334 0x338 9 0 1

def_encK_atom encK7Atom encK7Atom_len encK7Atom_norel encK7Atom_align encK7Atom_sub
  1017 0x2e8c 0x33c encK7Keep encK7Keep_refl encK7Keep_trans KeccakKeepX10X11 KeccakKeepX10X11_refl KeccakKeepX10X11_trans

@[expose] def encK7Mem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x840#64) .full (leBytes128 (dualLane s0 s1 2)) ∗ ptsTo (sp + 0x870#64) .full (leBytes128 (dualLane s0 s1 10)) ∗
  ptsTo (sp + 0x880#64) .full (leBytes128 (dualLane s0 s1 1)) ∗ ptsTo (sp + 0x8d0#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x8e0#64) .full (leBytes128 (dualLane s0 s1 5)) ∗ ptsTo (sp + 0x970#64) .full (leBytes128 (dualLane s0 s1 9)) ∗
  ptsTo (sp + 0x980#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x830#64) 16 ∗ ptsToUninit (sp + 0x8f0#64) 16 ∗ ptsToUninit (sp + 0x900#64) 16 ∗
  ptsToUninit (sp + 0x910#64) 16 ∗ ptsToUninit (sp + 0x920#64) 16 ∗ ptsToUninit (sp + 0x940#64) 16

abbrev encK7ExitMem := encK7Mem

@[expose] def encK7VState (rb : MachineRegs) (s0 s1 : KeccakState) : Prop :=
  rb.simd.v21 = dualLane s0 s1 0 ∧ rb.simd.v28 = dualLane s0 s1 6 ∧ rb.simd.v15 = dualLane s0 s1 7 ∧
  rb.simd.v16 = dualLane s0 s1 8 ∧ rb.simd.v27 = dualLane s0 s1 11 ∧ rb.simd.v22 = dualLane s0 s1 12 ∧
  rb.simd.v26 = dualLane s0 s1 13 ∧ rb.simd.v7 = dualLane s0 s1 14 ∧ rb.simd.v24 = dualLane s0 s1 15 ∧
  rb.simd.v17 = dualLane s0 s1 16 ∧ rb.simd.v10 = dualLane s0 s1 17 ∧ rb.simd.v14 = dualLane s0 s1 18 ∧
  rb.simd.v25 = dualLane s0 s1 19 ∧ rb.simd.v18 = dualLane s0 s1 20 ∧ rb.simd.v9 = dualLane s0 s1 21 ∧
  rb.simd.v23 = dualLane s0 s1 22 ∧ rb.simd.v19 = dualLane s0 s1 23 ∧ rb.simd.v20 = dualLane s0 s1 24

set_option maxHeartbeats 400000 in
theorem encK7_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x990 ≤ 2 ^ 64)
    (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x21 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x10 = 0#64) (hv : encK7VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, encK7Keep rb rb' → rb'.x10 = 0xc0#64 →
      encK7VState rb' (keccakF1600 s0) (keccakF1600 s1) →
      Reaches onExit (pl.atomAddr encK7Atom.id + 0x33c#64)
        (CodeAtomLoaded encK7Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          encK7ExitMem sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl.atomAddr encK7Atom.id)
      (CodeAtomLoaded encK7Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
        encK7Mem sp s0 s1 ∗ R) post := by
  let _ := hspBnd
  prove_kyber_keccak24 encK7Atom encK7Atom_len encK7Atom_norel encK7Atom_align
    encK7Mem encK7Mem encK7VState hsp16 0x2e4 0x338 0x33c 11 0 1

end LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccakEnc
