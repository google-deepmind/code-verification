/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DotCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBinom0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBinom1 -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
import LibsignalBinary.Proofs.Crypto.MlKem.AutoMlKemEngine
meta import Lean
meta import ProofLib
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdExit
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoMlKemEngine

/-!
# Kyber-1024 Binomial Forward NTT Top-Level Proofs (`Ntt1024FwdBinom`)

Proves the `len = 4`, `len = 2`, and unrolled Barrett phases and composes the full binomial NEON
forward NTT kernels:
- `kyber_encaps_fwd_binom_ok` (`neon::kyber_encapsulate` `+0x4748..+0x5714`)
- `kyber_decaps_fwd_binom_ok` (`neon::kyber_decapsulate` `+0x8088..+0x9070`)
connected to `neonPolyNttBinomial16_spec` (`PolyBounded16 1664` and `PolyRepresents · (polyNtt f)`)
for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBinom

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac SepProp Reaches regsOwn MachineRegs ptsTo ptsToUninit subPState
  bv64_aligned16_iff_mod16
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoGames.MLKEM (Poly polyNtt bytesToPoly16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16 PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (
  neonPolyNttBinomial16 neonPolyNttBinomial16_spec
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom kyberDecapsNeonAtom zetaAtom
  kyberEncapsNeonAtom_bytes_len kyberDecapsNeonAtom_bytes_len subAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBase (
  poly32Bytes poly32Bytes_length bytesToPoly16_poly32Bytes poly32Bytes_polyVec128_bytesToPoly16
  vecStage4 vecStage2 vecBarrett vecPolyNttBinom vecPolyNttBinom_eq simdBarrett_mla_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot0 (zetaTreeNttBytes reaches_with_scratch512)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DotCommon (
  reaches_enter_named_subAtom reaches_exit_named_subAtom
  reaches_enter_named_subAtom_zetaNtt reaches_exit_named_subAtom_zeta
  ptsTo_poly32_slots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdCommon (
  trunc16_bv64_ofNat layer4_pair_step layer2_pair_step zetaNttSlots ptsTo_zetaTreeNtt_slots
  finish_poly32_out_via finish_stage32_out
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBinom0 (
  EncBinomConsts EncFwdBinomPost enc_fwd_binom_layers8_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBinom1 (
  DecBinomConsts DecFwdBinomPost dec_fwd_binom_layers8_ok
)

export LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBinom0 (EncBinomConsts EncFwdBinomPost)
export LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBinom1 (DecBinomConsts DecFwdBinomPost)

/-! ## 1. Sub-Atoms `3102..3107` & Shared Proof Macros -/

private theorem fb_fast_len_eq {xs : List (BitVec 8)} {n : Nat}
    (h : AtomSep.Process.fastLenBytes xs = n) : xs.length = n := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; exact h

private theorem fb_shift8_or_eq_add (a b : Nat) (hb : b < 256) :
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

private theorem fb_fastWordEq (b0 b1 b2 b3 : BitVec 8) (w : BitVec 32) :
    Nat.beq
      (Nat.add b0.toFin.val
        (Nat.mul 256 (Nat.add b1.toFin.val
          (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val))))))
      w.toFin.val = ((b3 ++ b2 ++ b1 ++ b0) == w) := by
  have hval : (b3 ++ b2 ++ b1 ++ b0).toNat =
      b0.toFin.val + 256 * (b1.toFin.val + 256 * (b2.toFin.val + 256 * b3.toFin.val)) := by
    simp only [BitVec.toNat_append]
    rw [fb_shift8_or_eq_add _ _ b2.isLt, fb_shift8_or_eq_add _ _ b1.isLt, fb_shift8_or_eq_add _ _ b0.isLt]
    change _ = b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)); omega
  change Nat.beq _ w.toNat = ((b3 ++ b2 ++ b1 ++ b0) == w)
  have hbeq : ((b3 ++ b2 ++ b1 ++ b0) == w) = Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat := by
    cases h : ((b3 ++ b2 ++ b1 ++ b0) == w)
    · symm; cases hb : Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat
      · rfl
      · have heq := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true hb); subst heq; simp at h
    · symm; rw [beq_iff_eq] at h; subst h; exact Nat.beq_refl _
  rw [hbeq, hval]; rfl

private inductive VerifyBsFB where
  | err | ok (bs : List (BitVec 8))

private noncomputable def fastVerifyNoRelFB :
    AtomSep.ObjLink.CodeWordTree → Nat → List (BitVec 8) → VerifyBsFB :=
  @AtomSep.ObjLink.CodeWordTree.rec (fun _ => Nat → List (BitVec 8) → VerifyBsFB)
    (fun span bs => @Bool.rec (fun _ => VerifyBsFB) .err (.ok bs) (Nat.beq span 0))
    (fun w? span bs =>
      @Bool.rec (fun _ => VerifyBsFB) .err
        (@List.rec (BitVec 8) (fun _ => VerifyBsFB) .err
          (fun b0 bs1 _ => @List.rec (BitVec 8) (fun _ => VerifyBsFB) .err
            (fun b1 bs2 _ => @List.rec (BitVec 8) (fun _ => VerifyBsFB) .err
              (fun b2 bs3 _ => @List.rec (BitVec 8) (fun _ => VerifyBsFB) .err
                (fun b3 bs' _ =>
                  @Option.rec (BitVec 32) (fun _ => VerifyBsFB) .err
                    (fun w => @Bool.rec (fun _ => VerifyBsFB) .err (.ok bs')
                      (Nat.beq (Nat.add b0.toFin.val (Nat.mul 256 (Nat.add b1.toFin.val
                        (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val)))))) w.toFin.val))
                    w?) bs3) bs2) bs1) bs) (Nat.beq span 1))
    (fun w span bs =>
      @Bool.rec (fun _ => VerifyBsFB) .err
        (@List.rec (BitVec 8) (fun _ => VerifyBsFB) .err
          (fun b0 bs1 _ => @List.rec (BitVec 8) (fun _ => VerifyBsFB) .err
            (fun b1 bs2 _ => @List.rec (BitVec 8) (fun _ => VerifyBsFB) .err
              (fun b2 bs3 _ => @List.rec (BitVec 8) (fun _ => VerifyBsFB) .err
                (fun b3 bs' _ => @Bool.rec (fun _ => VerifyBsFB) .err (.ok bs')
                  (Nat.beq (Nat.add b0.toFin.val (Nat.mul 256 (Nat.add b1.toFin.val
                    (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val)))))) w.toFin.val))
                bs3) bs2) bs1) bs) (Nat.beq span 1))
    (fun half _ _ ihl ihr span bs =>
      @Bool.rec (fun _ => VerifyBsFB) .err
        (@VerifyBsFB.rec (fun _ => VerifyBsFB) .err (fun bs1 => ihr (Nat.sub span half) bs1) (ihl half bs))
        (Nat.ble half span))

private theorem fastVerifyNoRelFB_sound :
    ∀ (t : AtomSep.ObjLink.CodeWordTree) (span off : Nat) (bs bs' : List (BitVec 8)),
      fastVerifyNoRelFB t span bs = .ok bs' →
      AtomSep.ObjLink.verifyCodeWordTreeFor AtomSep.ObjLink.arm64RelocArch t span off bs [] = some (bs', [])
  | .empty, 0, _, _, _, h => by cases h; rfl
  | .empty, _ + 1, _, _, _, h => by cases h
  | .leaf w?, span, off, bs, bs', h => by
    cases span with
    | zero => cases h
    | succ s => cases s with
      | succ _ => cases h
      | zero =>
        cases bs with | nil => cases h | cons b0 bs1 =>
        cases bs1 with | nil => cases h | cons b1 bs2 =>
        cases bs2 with | nil => cases h | cons b2 bs3 =>
        cases bs3 with | nil => cases h | cons b3 bs4 =>
        cases w? with
        | none => cases h
        | some w =>
          change @Bool.rec (fun _ => VerifyBsFB) .err (.ok bs4) (Nat.beq _ w.toFin.val) = .ok bs' at h
          rw [fb_fastWordEq] at h
          cases hw : ((b3 ++ b2 ++ b1 ++ b0) == w)
          · rw [hw] at h; cases h
          · rw [hw] at h; cases h; simp [AtomSep.ObjLink.verifyCodeWordTreeFor, AtomSep.ObjLink.dropRelocsLtFor, AtomSep.ObjLink.noRelocAtHeadFor, hw]
  | .relocLeaf w, span, off, bs, bs', h => by
    cases span with
    | zero => cases h
    | succ s => cases s with
      | succ _ => cases h
      | zero =>
        cases bs with | nil => cases h | cons b0 bs1 =>
        cases bs1 with | nil => cases h | cons b1 bs2 =>
        cases bs2 with | nil => cases h | cons b2 bs3 =>
        cases bs3 with | nil => cases h | cons b3 bs4 =>
        change @Bool.rec (fun _ => VerifyBsFB) .err (.ok bs4) (Nat.beq _ w.toFin.val) = .ok bs' at h
        rw [fb_fastWordEq] at h
        cases hw : ((b3 ++ b2 ++ b1 ++ b0) == w)
        · rw [hw] at h; cases h
        · rw [hw] at h; cases h; simp [AtomSep.ObjLink.verifyCodeWordTreeFor, hw]
  | .branch half l r, span, off, bs, bs', h => by
    change @Bool.rec (fun _ => VerifyBsFB) .err
      (@VerifyBsFB.rec (fun _ => VerifyBsFB) .err (fun bs1 => fastVerifyNoRelFB r (Nat.sub span half) bs1)
        (fastVerifyNoRelFB l half bs)) (Nat.ble half span) = .ok bs' at h
    cases hle : Nat.ble half span
    · rw [hle] at h; cases h
    · rw [hle] at h; have hle' : half ≤ span := Nat.ble_eq.mp hle
      cases hl : fastVerifyNoRelFB l half bs with
      | err => rw [hl] at h; cases h
      | ok bs1 =>
        rw [hl] at h; unfold AtomSep.ObjLink.verifyCodeWordTreeFor
        simp only [hle', ↓reduceIte, fastVerifyNoRelFB_sound l half off bs bs1 hl]
        exact fastVerifyNoRelFB_sound r (span - half) (off + 4 * half) bs1 bs' h

private theorem fastVerifyNoRelFBValid_sound
    (tree : AtomSep.ObjLink.CodeWordTree) (atom : AtomSep.ObjLink.CodeAtom) (nWords : Nat)
    (halign : (Nat.max atom.align 4 % 4 == 0) = true) (hnorel : atom.relocs = [])
    (h : (@VerifyBsFB.rec (fun _ => Bool) false (fun _ => true) (fastVerifyNoRelFB tree nWords atom.bytes)) = true) :
    tree.Valid atom nWords = true := by
  unfold AtomSep.ObjLink.CodeWordTree.Valid AtomSep.ObjLink.CodeWordTree.ValidFor
  change ((Nat.max atom.align 4 % 4 == 0 &&
      AtomSep.ObjLink.relocsSortedFromFor AtomSep.ObjLink.arm64RelocArch 0 atom.relocs &&
      (AtomSep.ObjLink.verifyCodeWordTreeFor AtomSep.ObjLink.arm64RelocArch tree nWords 0 atom.bytes atom.relocs).isSome) = true)
  cases hv : fastVerifyNoRelFB tree nWords atom.bytes with
  | err => rw [hv] at h; cases h
  | ok bs' => rw [hnorel, fastVerifyNoRelFB_sound tree nWords 0 atom.bytes bs' hv]; simp_all [AtomSep.ObjLink.relocsSortedFromFor]

local elab "#derive_wtree_norel_fb" id:ident : command => do
  let atomDeclName ← Lean.Elab.Command.liftCoreM (Lean.Elab.realizeGlobalConstNoOverloadWithInfo id)
  let atomExpr := Lean.mkConst atomDeclName
  let (words, rawWords, tExpr, nWords) ← Lean.Elab.Command.liftCoreM do
    Lean.withoutExporting do Lean.Meta.MetaM.run' do
      let some res ← AtomSep.SymExecImpl.computeAtomWordTreeFromAtom? atomExpr (minWords := 1)
        | throwError "failed to compute CodeWordTree for `{atomDeclName}`"
      return res
  let env ← Lean.getEnv; let curNs ← Lean.getCurrNamespace
  let userDeclName := (Lean.privateToUserName? atomDeclName).getD atomDeclName
  let baseFull := curNs ++ Lean.Name.mkSimple userDeclName.getString!
  let defName := Lean.mkPrivateName env (baseFull.appendAfter "_wtree")
  let okName := Lean.mkPrivateName env (baseFull.appendAfter "_wtree_ok")
  let validCall := Lean.mkApp3 (Lean.mkConst ``AtomSep.ObjLink.CodeWordTree.Valid) (Lean.mkConst defName) atomExpr (Lean.mkNatLit nWords)
  let okTy := Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one]) (Lean.mkConst ``Bool) validCall (Lean.mkConst ``Bool.true)
  let okPrf := Lean.mkAppN (Lean.mkConst ``fastVerifyNoRelFBValid_sound)
    #[Lean.mkConst defName, atomExpr, Lean.mkNatLit nWords,
      Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true),
      Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one])
        (Lean.mkApp (Lean.mkConst ``List [Lean.Level.zero]) (Lean.mkConst ``AtomSep.ObjLink.RelocSite))
        (Lean.mkApp (Lean.mkConst ``List.nil [Lean.Level.zero]) (Lean.mkConst ``AtomSep.ObjLink.RelocSite)),
      Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)]
  Lean.Elab.Command.liftCoreM do
    Lean.withExporting (isExporting := false) do
      Lean.addDecl (.defnDecl (Lean.mkDefinitionValEx defName [] (Lean.mkConst ``AtomSep.ObjLink.CodeWordTree) tExpr (.regular 0) .safe [defName]))
      Lean.enableRealizationsForConst defName
      Lean.Meta.MetaM.run' (Lean.Meta.check okTy)
      Lean.addDecl (.thmDecl { name := okName, levelParams := [], type := okTy, value := okPrf })
      Lean.enableRealizationsForConst okName
      AtomSep.registerCodeWordTreeDecl { atomName := atomDeclName, treeDef := defName, treeOk := okName, nWords := nWords, isPublic := false }
    AtomSep.atomWordTreeDataCache.modify fun m => m.insert atomDeclName (some (words, tExpr, nWords))
    AtomSep.SymExecImpl.atomRawWordsCache.modify fun m => m.insert atomDeclName (some rawWords)

private inductive FastBytePhaseFB where
  | s0 | s1 (b0 : Nat) | s2 (b0 b1 : Nat) | s3 (b0 b1 b2 : Nat)

private noncomputable def fastNttLookupFB : LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree → Nat → Nat :=
  @LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.rec (fun _ => Nat → Nat)
    (fun w _ => w.toFin.val)
    (fun _ _ ihE ihO idx => @Bool.rec (fun _ => Nat) (ihO (Nat.div idx 2)) (ihE (Nat.div idx 2)) (Nat.beq (Nat.mod idx 2) 0))

private theorem fastNttLookupFB_eq :
    ∀ (t : LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree) (idx : Nat),
      fastNttLookupFB t idx = (t.lookup idx).toFin.val
  | .leaf _, _ => rfl
  | .node even odd, idx => by
    change @Bool.rec (fun _ => Nat) (fastNttLookupFB odd (Nat.div idx 2)) (fastNttLookupFB even (Nat.div idx 2)) (Nat.beq (Nat.mod idx 2) 0) = _
    dsimp only [LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.lookup]
    cases h : Nat.beq (Nat.mod idx 2) 0
    · have h' : (idx % 2 == 0) = false := h; rw [h']; exact fastNttLookupFB_eq odd (idx / 2)
    · have h' : (idx % 2 == 0) = true := h; rw [h']; exact fastNttLookupFB_eq even (idx / 2)

private noncomputable def fastCheckNttWTreeFB
    (t : LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree) :
    List (BitVec 8) → FastBytePhaseFB → Nat → Bool :=
  @List.rec (BitVec 8) (fun _ => FastBytePhaseFB → Nat → Bool) (fun _ _ => true)
    (fun b _ ih phase base =>
      @FastBytePhaseFB.rec (fun _ => Bool)
        (ih (.s1 b.toFin.val) base) (fun b0 => ih (.s2 b0 b.toFin.val) base)
        (fun b0 b1 => ih (.s3 b0 b1 b.toFin.val) base)
        (fun b0 b1 b2 => @Bool.rec (fun _ => Bool) false (ih .s0 (Nat.succ base))
          (Nat.beq (Nat.add b0 (Nat.mul 256 (Nat.add b1 (Nat.mul 256 (Nat.add b2 (Nat.mul 256 b.toFin.val))))))
            (fastNttLookupFB t base))) phase)

private theorem fastCheckNttWTreeFB_eq
    (t : LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree) :
    ∀ (bs : List (BitVec 8)) (base : Nat),
      fastCheckNttWTreeFB t bs .s0 base = LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.checkWordTree bs base t
  | b0 :: b1 :: b2 :: b3 :: rest, base => by
    change @Bool.rec (fun _ => Bool) false (fastCheckNttWTreeFB t rest .s0 (Nat.succ base))
      (Nat.beq (Nat.add b0.toFin.val (Nat.mul 256 (Nat.add b1.toFin.val
        (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val)))))) (fastNttLookupFB t base)) = _
    dsimp only [LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.checkWordTree]
    rw [fastNttLookupFB_eq, fb_fastWordEq]
    cases ((b3 ++ b2 ++ b1 ++ b0) == t.lookup base)
    · rfl
    · simp only [Bool.true_and]; exact fastCheckNttWTreeFB_eq t rest (base + 1)
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ => rfl

private theorem fastCheckNttWTreeFB_sound
    {t : LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree} {bs : List (BitVec 8)}
    (h : fastCheckNttWTreeFB t bs .s0 0 = true) :
    LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.checkWordTree bs 0 t = true := by
  rw [← fastCheckNttWTreeFB_eq]; exact h

private meta partial def buildNttWTreeExprFB (words : Array Lean.Expr) : Lean.Expr :=
  if _ : words.size ≤ 1 then
    let w := if h0 : 0 < words.size then words[0] else Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 32) (Lean.mkNatLit 0)
    Lean.mkApp (Lean.mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.leaf) w
  else Id.run do
    let mut ev : Array Lean.Expr := #[]; let mut od : Array Lean.Expr := #[]
    for i in [0 : words.size] do if i % 2 == 0 then ev := ev.push words[i]! else od := od.push words[i]!
    return Lean.mkApp2 (Lean.mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.node)
      (buildNttWTreeExprFB ev) (buildNttWTreeExprFB od)

private meta partial def extractWordsFromNttTreeFB (t : Lean.Expr) : Array Lean.Expr :=
  let tc := t.cleanupAnnotations
  if tc.isAppOfArity ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.leaf 1 then #[tc.getArg! 0]
  else if tc.isAppOfArity ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.node 2 then
    let ev := extractWordsFromNttTreeFB (tc.getArg! 0); let od := extractWordsFromNttTreeFB (tc.getArg! 1)
    Id.run do
      let mut res : Array Lean.Expr := Array.mkEmpty (ev.size + od.size)
      for i in [0 : ev.size] do res := res.push ev[i]!; if i < od.size then res := res.push od[i]!
      return res
  else #[]

local elab "#derive_ntt_cached_fb" id:ident : command => do
  let atomDeclName ← Lean.Elab.Command.liftCoreM (Lean.Elab.realizeGlobalConstNoOverloadWithInfo id)
  let atomExpr := Lean.mkConst atomDeclName
  let bytesExpr := Lean.mkApp (Lean.mkConst ``AtomSep.ObjLink.CodeAtom.bytes) atomExpr
  let (n, treeE) ← Lean.Elab.Command.liftCoreM do
    Lean.withoutExporting do Lean.Meta.MetaM.run' do
      let mut cur ← Lean.Meta.whnf bytesExpr; let mut byteVals : Array Nat := #[]
      while cur.isAppOfArity ``List.cons 3 do
        let some b ← AtomSep.SymExecImpl.evalClosedBitVecNat? 8 (cur.getArg! 1) | throwError "derive_ntt_cached_fb: non-literal byte"
        byteVals := byteVals.push b.toNat; cur ← Lean.Meta.whnf (cur.getArg! 2)
      let n := byteVals.size; let nWords := n / 4
      let mut wLits : Array Lean.Expr := Array.mkEmpty nWords
      for k in [0 : nWords] do
        let wNat := byteVals[4 * k]! ||| (byteVals[4 * k + 1]! <<< 8) ||| (byteVals[4 * k + 2]! <<< 16) ||| (byteVals[4 * k + 3]! <<< 24)
        wLits := wLits.push (Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 32) (Lean.mkNatLit wNat))
      return (n, buildNttWTreeExprFB wLits)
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
      let chkPrf := Lean.mkAppN (Lean.mkConst ``fastCheckNttWTreeFB_sound)
        #[tConst, bytesExpr, Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)]
      Lean.addDecl (.thmDecl { name := cNm, levelParams := [], type := chkTy, value := chkPrf })
      Lean.enableRealizationsForConst cNm
      let lenExpr := Lean.mkApp2 (Lean.mkConst ``List.length [Lean.Level.zero]) (Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 8)) bytesExpr
      let lenSymmTy := Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit n) lenExpr
      let hLenFwd := Lean.mkAppN (Lean.mkConst ``fb_fast_len_eq) #[bytesExpr, Lean.mkNatLit n, Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit n)]
      let lenSymmPrf := Lean.mkAppN (Lean.mkConst ``Eq.symm [Lean.Level.one]) #[Lean.mkConst ``Nat, lenExpr, Lean.mkNatLit n, hLenFwd]
      Lean.addDecl (.thmDecl { name := lNm, levelParams := [], type := lenSymmTy, value := lenSymmPrf })
      Lean.enableRealizationsForConst lNm
      let alignTy ← Lean.Meta.MetaM.run' do
        Lean.Meta.mkEq (← Lean.Meta.mkAppM ``HMod.hMod #[← Lean.Meta.mkAppM ``Nat.max #[Lean.mkApp (Lean.mkConst ``AtomSep.ObjLink.CodeAtom.align) atomExpr, Lean.mkNatLit 4], Lean.mkNatLit 4]) (Lean.mkNatLit 0)
      Lean.addDecl (.thmDecl { name := aNm, levelParams := [], type := alignTy, value := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit 0) })
      Lean.enableRealizationsForConst aNm

private meta partial def findCodeAtomNamesFB (e : Lean.Expr) (acc : Array Lean.Name) : Array Lean.Name :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then findCodeAtomNamesFB (ec.getArg! 1) (findCodeAtomNamesFB (ec.getArg! 0) acc)
  else if ec.isAppOfArity ``AtomSep.ObjLink.CodeAtomLoaded 2 then
    match (ec.getArg! 0).cleanupAnnotations.constName? with | some nm => acc.push nm | none => acc
  else acc

private meta def findCachedNttFactsFB? (mvarId : Lean.MVarId) :
    Lean.MetaM (Option LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.CachedAtomFacts) :=
  mvarId.withContext do
    let goalTy := (← Lean.instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``AtomSep.Reaches 4 do return none
    let env ← Lean.getEnv; let curNs ← Lean.getCurrNamespace
    for atomDeclName in findCodeAtomNamesFB (goalTy.getArg! 2) #[] do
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
          let wordLits := extractWordsFromNttTreeFB ti.value
          return some {
            atomExpr := atomExpr
            bytesExpr := bytesExpr
            atomLen := wordLits.size * 4
            hAtomLenSymm := Lean.mkConst lNm
            hAlignAtom := Lean.mkConst aNm
            wordTree? := some (Lean.mkConst tNm, Lean.mkConst cNm, wordLits)
          }
    return none

private meta def atStopOffFB (goal : Lean.MVarId) (stopOff : Nat) : Lean.MetaM Bool :=
  goal.withContext do
    let gTy := (← Lean.instantiateMVars (← goal.getType)).cleanupAnnotations
    if gTy.isAppOfArity ``AtomSep.Reaches 4 then
      if let some (_, _, curOff, _) ← AtomSep.SymExecImpl.parseAtomPc? (gTy.getArg! 1) then return curOff == stopOff
    return false

private meta def regToExprFB : Arm64.Reg → Lean.Expr
  | .gpr r => Lean.mkApp (Lean.mkConst ``Arm64.Reg.gpr) (Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 5) (Lean.mkNatLit r.toNat))
  | .sp => Lean.mkConst ``Arm64.Reg.sp
  | .xzr => Lean.mkConst ``Arm64.Reg.xzr

private meta def instrToExprFB? (inst : Arm64.Instr) : Option Lean.Expr :=
  let bE := fun (b : Bool) => if b then Lean.mkConst ``Bool.true else Lean.mkConst ``Bool.false
  let bv := fun (w n : Nat) => Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit w) (Lean.mkNatLit n)
  let am := fun (base : Arm64.Reg) (imm : BitVec 64) => Lean.mkApp2 (Lean.mkConst ``Arm64.AddrMode.Offset) (regToExprFB base) (bv 64 imm.toNat)
  let qSz := Lean.mkConst ``Arm64.SimdMemSize.Q128
  match inst with
  | .simdThreeSame q u sz rm op rn rd => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.simdThreeSame) #[bE q, bE u, bv 2 sz.toNat, bv 5 rm.toNat, bv 5 op.toNat, bv 5 rn.toNat, bv 5 rd.toNat])
  | .simdImmShift q u immh immb opc rn rd => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.simdImmShift) #[bE q, bE u, bv 4 immh.toNat, bv 3 immb.toNat, bv 5 opc.toNat, bv 5 rn.toNat, bv 5 rd.toNat])
  | .simdInsDup q op imm5 imm4 rn rd => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.simdInsDup) #[bE q, bE op, bv 5 imm5.toNat, bv 4 imm4.toNat, bv 5 rn.toNat, bv 5 rd.toNat])
  | .ldrSimd .Q128 vt (.Offset base imm) => some (Lean.mkApp3 (Lean.mkConst ``Arm64.Instr.ldrSimd) qSz (bv 5 vt.toNat) (am base imm))
  | .strSimd .Q128 vt (.Offset base imm) => some (Lean.mkApp3 (Lean.mkConst ``Arm64.Instr.strSimd) qSz (bv 5 vt.toNat) (am base imm))
  | .ldpSimd .Q128 vt1 vt2 (.Offset base imm) => some (Lean.mkApp4 (Lean.mkConst ``Arm64.Instr.ldpSimd) qSz (bv 5 vt1.toNat) (bv 5 vt2.toNat) (am base imm))
  | .stpSimd .Q128 vt1 vt2 (.Offset base imm) => some (Lean.mkApp4 (Lean.mkConst ``Arm64.Instr.stpSimd) qSz (bv 5 vt1.toNat) (bv 5 vt2.toNat) (am base imm))
  | .moveWide .W32 .MOVZ rd imm16 hw => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.moveWide) #[Lean.mkConst ``Arm64.RegWidth.W32, Lean.mkConst ``Arm64.MoveWideOp.MOVZ, regToExprFB rd, bv 16 imm16.toNat, Lean.mkNatLit hw])
  | .logicalShift .W64 .ORR rd rn rm .LSL amt => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.logicalShift) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.LogicalOp.ORR, regToExprFB rd, regToExprFB rn, regToExprFB rm, Lean.mkConst ``Arm64.ShiftType.LSL, Lean.mkNatLit amt])
  | .addSubImm .W64 .ADD rd rn imm12 sh => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubImm) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.ADD, regToExprFB rd, regToExprFB rn, bv 12 imm12.toNat, bE sh])
  | .addSubImm .W64 .SUBS .xzr rn imm12 sh => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubImm) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.SUBS, Lean.mkConst ``Arm64.Reg.xzr, regToExprFB rn, bv 12 imm12.toNat, bE sh])
  | .addSubShift .W64 .ADD rd rn rm .LSL amt => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubShift) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.ADD, regToExprFB rd, regToExprFB rn, regToExprFB rm, Lean.mkConst ``Arm64.ShiftType.LSL, Lean.mkNatLit amt])
  | _ => none

private meta def buildCachedFastNttFB? (mvarId : Lean.MVarId) :
    Lean.MetaM (Option LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step.FastNttAtomFacts) :=
  mvarId.withContext do
    let some base ← findCachedNttFactsFB? mvarId | return none
    let some (treeE, hChk, wordLits) := base.wordTree? | return none
    let mut decoded : Array (Option (Arm64.Instr × Lean.Expr × Lean.Expr)) := Array.mkEmpty wordLits.size
    for wLit in wordLits do
      let some wBv ← AtomSep.SymExecImpl.evalClosedBitVecNat? 32 wLit | return none
      match Arm64.decode wBv >>= fun i => (instrToExprFB? i).map (i, ·) with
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

private meta def evalNatFB? (e : Lean.Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  match ec with
  | .lit (.natVal n) => some n
  | _ =>
    if ec.isAppOfArity ``OfNat.ofNat 3 then
      match (ec.getArg! 1).cleanupAnnotations with
      | .lit (.natVal n) => some n
      | _ => none
    else none

private meta def evalBv32FB? (e : Lean.Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``BitVec.ofNat 2 then
    if evalNatFB? (ec.getArg! 0) == some 32 then evalNatFB? (ec.getArg! 1) else none
  else if ec.isAppOfArity ``OfNat.ofNat 3 then evalNatFB? (ec.getArg! 1)
  else none

private theorem fb_fast_word32_eq {xs : List (BitVec 8)} {off : Nat} {w : BitVec 32}
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes off xs) = w) :
    AsmCore.word32OfBytesLE xs off = w := by
  rw [← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]; exact h

private theorem fb_fast_w32_zext {xs : List (BitVec 8)} {off : Nat} {v : BitVec 128}
    (h : (AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes off xs)).zeroExtend 128 = v) :
    (Arm64.word32OfBytesLE xs off).zeroExtend 128 = v := by
  rw [← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]; exact h

private theorem fb_bv64_add_zero (a : BitVec 64) : a + 0#64 = a := BitVec.add_zero a

private theorem fb_fast_w64_zext {xs : List (BitVec 8)} {off : Nat} {v : BitVec 128}
    (hLo : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes off xs) = v.truncate 32)
    (hHi : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes (off + 4) xs) = (v >>> 32).truncate 32)
    (hTop : v >>> 64 = 0#128) :
    (Arm64.word64OfBytesLE xs off).zeroExtend 128 = v := by
  unfold Arm64.word64OfBytesLE
  rw [← AtomSep.ObjLink.headWord4_drop, ← AtomSep.ObjLink.headWord4_drop,
      ← AtomSep.Process.fastDropBytes_eq_drop, ← AtomSep.Process.fastDropBytes_eq_drop, hLo, hHi]
  have hv : v.toNat < 2 ^ 64 := by
    have h0 : v.toNat / 2 ^ 64 = 0 := by
      simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] using congrArg BitVec.toNat hTop
    omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_append,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h1 : (v.toNat / 2 ^ 32) % 2 ^ 32 = v.toNat / 2 ^ 32 := Nat.mod_eq_of_lt (by omega)
  rw [h1, Nat.shiftLeft_eq]
  have h2 : (v.toNat / 2 ^ 32 * 2 ^ 32 ||| v.toNat % 2 ^ 32) = v.toNat := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or, show v.toNat / 2 ^ 32 * 2 ^ 32 = 2 ^ 32 * (v.toNat / 2 ^ 32) by omega,
        Nat.testBit_two_pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases hi : i < 32
    · simp [hi, show ¬(32 ≤ i) by omega]
    · simp [hi, show 32 ≤ i by omega]
  rw [h2, Nat.mod_eq_of_lt (by omega)]

private meta def mkFBWord32FromTreeProof (atomExpr treeConst treeOkConst : Lean.Expr)
    (nWords : Nat) (offExpr wExpr : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let bv32Ty := Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 32)
  let optBv32 := Lean.mkApp (Lean.mkConst ``Option [Lean.Level.zero]) bv32Ty
  let modExpr ← Lean.Meta.mkAppM ``HMod.hMod #[offExpr, Lean.mkNatLit 4]
  let hAlign ← Lean.Meta.mkExpectedTypeHint
    (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit 0))
    (← Lean.Meta.mkEq modExpr (Lean.mkNatLit 0))
  let divExpr ← Lean.Meta.mkAppM ``HDiv.hDiv #[offExpr, Lean.mkNatLit 4]
  let lkpExpr := Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.CodeWordTree.lookupRaw) treeConst divExpr
  let someW := Lean.mkApp2 (Lean.mkConst ``Option.some [Lean.Level.zero]) bv32Ty wExpr
  let hLookup ← Lean.Meta.mkExpectedTypeHint
    (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) optBv32 someW)
    (← Lean.Meta.mkEq lkpExpr someW)
  return Lean.mkAppN (Lean.mkConst ``AtomSep.ObjLink.CodeWordTree.word32OfBytesLE_of_lookupRaw)
    #[atomExpr, treeConst, Lean.mkNatLit nWords, offExpr, wExpr, treeOkConst, hAlign, hLookup]

private meta def rewriteDecodeFastCoreFB? (e : Lean.Expr) : Lean.MetaM (Option Lean.Expr) := do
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
  return none

private meta partial def rewriteFBProof (atomNm? : Option Lean.Name) (atomExpr? : Option Lean.Expr)
    (wtInfo? : Option (Lean.Expr × Lean.Expr × Nat)) (e : Lean.Expr) :
    Lean.MonadCacheT Lean.ExprStructEq Lean.Expr Lean.MetaM Lean.Expr :=
  Lean.checkCache (⟨e⟩ : Lean.ExprStructEq) fun _ => do
    if let some prf ← rewriteDecodeFastCoreFB? e then return prf
    if e.isAppOfArity ``of_decide_eq_true 3 then
      let p := (e.getArg! 0).cleanupAnnotations
      if p.isAppOfArity ``LE.le 4 && (p.getArg! 0).cleanupAnnotations.isConstOf ``Nat then
        let a := p.getArg! 2; let b := p.getArg! 3
        if !a.hasLooseBVars && !b.hasLooseBVars then
          return Lean.mkApp3 (Lean.mkConst ``Nat.le_of_ble_eq_true) a b
            (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
    if e.isAppOfArity ``id 2 then
      let ty := (e.getArg! 0).cleanupAnnotations
      if let some (eqTy, lhs, rhs) := ty.eq? then
        let lhsC := lhs.cleanupAnnotations
        if lhsC.isAppOfArity ``AsmCore.word32OfBytesLE 2 then
          let bsArg := (lhsC.getArg! 0).cleanupAnnotations
          let offExpr := lhsC.getArg! 1
          if let (some atomNm, some atomExpr, some (treeConst, treeOkConst, nWords)) := (atomNm?, atomExpr?, wtInfo?) then
            if bsArg.isAppOfArity ``AtomSep.ObjLink.CodeAtom.bytes 1 &&
               (bsArg.getArg! 0).cleanupAnnotations.isConstOf atomNm then
              if let some offVal := evalNatFB? offExpr then
                if offVal % 4 == 0 && offVal / 4 < nWords then
                  return ← mkFBWord32FromTreeProof atomExpr treeConst treeOkConst nWords offExpr rhs
          if !bsArg.hasLooseBVars && !bsArg.hasFVar && !offExpr.hasLooseBVars && !rhs.hasLooseBVars &&
             (evalNatFB? offExpr).isSome then
            let bv32Ty := Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 32)
            let hFast ← Lean.Meta.mkExpectedTypeHint
              (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) bv32Ty rhs)
              (← Lean.Meta.mkEq (Lean.mkApp (Lean.mkConst ``AtomSep.ObjLink.headWord4)
                (Lean.mkApp2 (Lean.mkConst ``AtomSep.Process.fastDropBytes) offExpr bsArg)) rhs)
            return Lean.mkAppN (Lean.mkConst ``fb_fast_word32_eq) #[bsArg, offExpr, rhs, hFast]
        else if lhsC.isAppOfArity ``Arm64.decode 1 then
          let wArg := lhsC.getArg! 0
          if let some wNat := evalBv32FB? wArg then
            let rhsC := rhs.cleanupAnnotations
            if rhsC.isAppOfArity ``Option.some 2 then
              let instExpr := rhsC.getArg! 1
              let nLit := Lean.mkRawNatLit wNat
              let optNat := Lean.mkApp (Lean.mkConst ``Option [Lean.Level.zero]) (Lean.mkConst ``Nat)
              let someN := Lean.mkApp2 (Lean.mkConst ``Option.some [Lean.Level.zero]) (Lean.mkConst ``Nat) nLit
              let encCall := Lean.mkApp (Lean.mkConst ``AtomSep.FastDecode.encodeFastNat) instExpr
              if ← Lean.Meta.isDefEq encCall someN then
                let hEnc ← Lean.Meta.mkExpectedTypeHint
                  (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) optNat someN) (← Lean.Meta.mkEq encCall someN)
                return Lean.mkApp3 (Lean.mkConst ``AtomSep.FastDecode.decode_of_encodeFastNat) instExpr nLit hEnc
              if let some prf ← LibsignalBinary.Proofs.Crypto.MlKem.SimdStep.mkFastDecodeProofCore?
                  wNat.toUInt32 wArg instExpr then
                return prf
              if let some prf ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.mkFastDecodeProof
                  wNat.toUInt32 wArg instExpr then
                return prf
        else if eqTy.cleanupAnnotations.isConstOf ``AtomSep.MachineRegs then
          if !lhs.hasLooseBVars && !rhs.hasLooseBVars then
            if let some prf ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.mkFastWriteRbEq? lhs rhs then
              return prf
    match e with
    | .const nm _ =>
      if nm.toString.endsWith "bv64_add_zero_right" then return Lean.mkConst ``fb_bv64_add_zero
      else return e
    | .app f a => return e.updateApp! (← rewriteFBProof atomNm? atomExpr? wtInfo? f) (← rewriteFBProof atomNm? atomExpr? wtInfo? a)
    | .lam _ t b _ => return e.updateLambdaE! t (← rewriteFBProof atomNm? atomExpr? wtInfo? b)
    | .letE _ t v b _ => return e.updateLetE! t (← rewriteFBProof atomNm? atomExpr? wtInfo? v) (← rewriteFBProof atomNm? atomExpr? wtInfo? b)
    | .mdata _ b => return e.updateMData! (← rewriteFBProof atomNm? atomExpr? wtInfo? b)
    | _ => return e

local syntax (name := fbNttSegTac)
  "fb_ntt_seg " ident ppSpace ident ppSpace ident ppSpace ident " to " num : tactic
local syntax (name := fbFastNttTac) "fast_ntt768_to_fb " num : tactic

@[local tactic fbNttSegTac]
private meta def elabFBNttSeg : Lean.Elab.Tactic.Tactic
  | `(tactic| fb_ntt_seg $sub $subLen $subNoRel $subAl to $off) => Lean.Elab.Tactic.withMainContext do
    let g ← Lean.Elab.Tactic.getMainGoal
    let atomNm ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo sub
    let atomExpr := Lean.mkConst atomNm
    let wtInfo? ← Lean.withExporting (isExporting := false) do
      if let some (wtAtomNm, _, tExpr, nWords) ← AtomSep.SymExecImpl.getAtomWordTreeData? atomExpr then
        let (defNm, okNm) ← AtomSep.SymExecImpl.ensureAtomWordTreeDecl wtAtomNm atomExpr tExpr nWords
        pure (some (Lean.mkConst defNm, Lean.mkConst okNm, nWords))
      else pure none
    let mSeg ← g.withContext do Lean.Meta.mkFreshExprSyntheticOpaqueMVar (← g.getType) (← g.getTag)
    Lean.Elab.Tactic.setGoals [mSeg.mvarId!]
    Lean.Elab.Tactic.evalTactic (← `(tactic| sym_ntt_seg $sub $subLen $subNoRel $subAl to $off))
    let rem ← Lean.Elab.Tactic.getGoals
    g.withContext do
      let prf ← Lean.instantiateMVars mSeg
      g.assign (← (rewriteFBProof (some atomNm) (some atomExpr) wtInfo? prf).run)
    Lean.Elab.Tactic.setGoals rem
  | _ => Lean.Elab.throwUnsupportedSyntax

@[local tactic fbFastNttTac]
private meta def elabFBFastNtt : Lean.Elab.Tactic.Tactic
  | `(tactic| fast_ntt768_to_fb $stopStx:num) => Lean.Elab.Tactic.withMainContext do
    let g ← Lean.Elab.Tactic.getMainGoal
    let stopOff := stopStx.getNat
    let gOut ← AtomSep.SymExecImpl.withStepperRecDepth <| AtomSep.SymExecImpl.withDeepSliceMode do
      let mut curGoal ← AtomSep.SymExecImpl.normGoalRegsInPlace g (etaBareFVar := false)
      let initBaseExpr ← curGoal.withContext do
        let goalTy := (← Lean.instantiateMVars (← curGoal.getType)).cleanupAnnotations
        let some (initPl, initAtomId, _, _) ← AtomSep.SymExecImpl.parseAtomPc? (goalTy.getArg! 1)
          | throwError "fast_ntt768_to_fb: bad PC"
        Pure.pure (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.LinkPlacement.atomAddr) initPl initAtomId)
      let dCache ← IO.mkRef ({} : Lean.ExprMap Lean.Expr)
      let some c ← buildCachedFastNttFB? curGoal
        | throwError "fast_ntt768_to_fb: no cached atom facts"
      let bv64Ty := AtomSep.SymExecImpl.bv64Type
      let (gPk0, pkInit) ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.packBalGoalRest? curGoal
      curGoal := gPk0
      let mut isPacked := pkInit
      for _ in [0 : 64] do
        if (← atStopOffFB curGoal stopOff) then break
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
            if (← atStopOffFB subGoal stopOff) then hit := true; break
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
          if (← atStopOffFB subGoal stopOff) then hit := true
          let (pcEnd, PEnd) ← subGoal.withContext do
            let endTy := (← Lean.instantiateMVars (← subGoal.getType)).cleanupAnnotations
            let (pcE, pE) := (endTy.getArg! 1, endTy.getArg! 2)
            unless (← Lean.Meta.isDefEq mPcNext pcE) && (← Lean.Meta.isDefEq mPNext pE) do
              throwError "fast_ntt768_to_fb: chunk unify failed"
            subGoal.assign (Lean.mkApp3 (Lean.mkConst ``AtomSep.Reaches.refl) onExit pcE pE)
            Pure.pure (← Lean.instantiateMVars pcE, ← Lean.instantiateMVars pE)
          let chunkPrf ← (rewriteFBProof none none none (← Lean.instantiateMVars mChunk)).run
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

private noncomputable def fastMatchAllFB : List (List (BitVec 8)) → List (BitVec 8) → Bool
  | [], _ => true
  | s :: ss, rest =>
    match AtomSep.Process.fastMatchBytes s rest with
    | none => false
    | some rem => fastMatchAllFB ss rem

private theorem fastMatchAllFB_sound :
    ∀ (ss : List (List (BitVec 8))) (rest : List (BitVec 8)),
      fastMatchAllFB ss rest = true → ∃ tail, rest = ss.flatten ++ tail
  | [], rest, _ => ⟨rest, rfl⟩
  | s :: ss, rest, h => by
    unfold fastMatchAllFB at h
    cases hm : AtomSep.Process.fastMatchBytes s rest with
    | none => rw [hm] at h; cases h
    | some rem =>
      rw [hm] at h
      have hs := AtomSep.Process.fastMatchBytes_sound s hm
      rcases fastMatchAllFB_sound ss rem h with ⟨tail, ht⟩
      exact ⟨tail, by rw [hs, ht, List.flatten_cons, List.append_assoc]⟩

@[expose] def encFwdBinomLayer4Atom : AtomSep.ObjLink.CodeAtom := subAtom 3102 (slice_atom_bytes% kyberEncapsNeonAtom 0x53b4 0x60)
theorem encFwdBinomLayer4Atom_len : encFwdBinomLayer4Atom.bytes.length = 0x60 := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl
theorem encFwdBinomLayer4Atom_norel : encFwdBinomLayer4Atom.relocs = [] := rfl
theorem encFwdBinomLayer4Atom_align : Nat.max encFwdBinomLayer4Atom.align 4 % 4 = 0 := rfl

@[expose] def encFwdBinomLayer2Atom : AtomSep.ObjLink.CodeAtom := subAtom 3103 (slice_atom_bytes% kyberEncapsNeonAtom 0x5414 0x64)
theorem encFwdBinomLayer2Atom_len : encFwdBinomLayer2Atom.bytes.length = 0x64 := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl
theorem encFwdBinomLayer2Atom_norel : encFwdBinomLayer2Atom.relocs = [] := rfl
theorem encFwdBinomLayer2Atom_align : Nat.max encFwdBinomLayer2Atom.align 4 % 4 = 0 := rfl

@[expose] def encFwdBinomBarrettAtom : AtomSep.ObjLink.CodeAtom := subAtom 3104 (slice_atom_bytes% kyberEncapsNeonAtom 0x5478 0x29c)
theorem encFwdBinomBarrettAtom_len : encFwdBinomBarrettAtom.bytes.length = 0x29c := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl
theorem encFwdBinomBarrettAtom_norel : encFwdBinomBarrettAtom.relocs = [] := rfl
theorem encFwdBinomBarrettAtom_align : Nat.max encFwdBinomBarrettAtom.align 4 % 4 = 0 := rfl

@[expose] def decFwdBinomLayer4Atom : AtomSep.ObjLink.CodeAtom := subAtom 3105 (slice_atom_bytes% kyberDecapsNeonAtom 0x8d10 0x60)
theorem decFwdBinomLayer4Atom_len : decFwdBinomLayer4Atom.bytes.length = 0x60 := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl
theorem decFwdBinomLayer4Atom_norel : decFwdBinomLayer4Atom.relocs = [] := rfl
theorem decFwdBinomLayer4Atom_align : Nat.max decFwdBinomLayer4Atom.align 4 % 4 = 0 := rfl

@[expose] def decFwdBinomLayer2Atom : AtomSep.ObjLink.CodeAtom := subAtom 3106 (slice_atom_bytes% kyberDecapsNeonAtom 0x8d70 0x64)
theorem decFwdBinomLayer2Atom_len : decFwdBinomLayer2Atom.bytes.length = 0x64 := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl
theorem decFwdBinomLayer2Atom_norel : decFwdBinomLayer2Atom.relocs = [] := rfl
theorem decFwdBinomLayer2Atom_align : Nat.max decFwdBinomLayer2Atom.align 4 % 4 = 0 := rfl

@[expose] def decFwdBinomBarrettAtom : AtomSep.ObjLink.CodeAtom := subAtom 3107 (slice_atom_bytes% kyberDecapsNeonAtom 0x8dd4 0x29c)
theorem decFwdBinomBarrettAtom_len : decFwdBinomBarrettAtom.bytes.length = 0x29c := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl
theorem decFwdBinomBarrettAtom_norel : decFwdBinomBarrettAtom.relocs = [] := rfl
theorem decFwdBinomBarrettAtom_align : Nat.max decFwdBinomBarrettAtom.align 4 % 4 = 0 := rfl

#derive_wtree_norel_fb encFwdBinomLayer4Atom
#derive_wtree_norel_fb encFwdBinomLayer2Atom
#derive_wtree_norel_fb decFwdBinomLayer4Atom
#derive_wtree_norel_fb decFwdBinomLayer2Atom
#derive_ntt_cached_fb encFwdBinomBarrettAtom
#derive_ntt_cached_fb decFwdBinomBarrettAtom

private theorem enc_all_slices :
    encFwdBinomLayer4Atom.bytes = (kyberEncapsNeonAtom.bytes.drop 0x53b4).take 0x60 ∧
    encFwdBinomLayer2Atom.bytes = (kyberEncapsNeonAtom.bytes.drop 0x5414).take 0x64 ∧
    encFwdBinomBarrettAtom.bytes = (kyberEncapsNeonAtom.bytes.drop 0x5478).take 0x29c := by
  have hm : fastMatchAllFB [encFwdBinomLayer4Atom.bytes, encFwdBinomLayer2Atom.bytes, encFwdBinomBarrettAtom.bytes]
      (AtomSep.Process.fastDropBytes 0x53b4 kyberEncapsNeonAtom.bytes) = true := rfl
  rcases fastMatchAllFB_sound _ _ hm with ⟨tail, htail⟩
  rw [AtomSep.Process.fastDropBytes_eq_drop] at htail
  have step : ∀ {s rest : List (BitVec 8)} {off len : Nat},
      kyberEncapsNeonAtom.bytes.drop off = s ++ rest →
      AtomSep.Process.fastLenBytes s = len →
      s = (kyberEncapsNeonAtom.bytes.drop off).take len ∧
      kyberEncapsNeonAtom.bytes.drop (off + len) = rest := by
    intro s rest off len h hlen
    rw [AtomSep.Process.fastLenBytes_eq_length] at hlen
    refine ⟨by rw [h, ← hlen, List.take_left], ?_⟩
    rw [← List.drop_drop, h, ← hlen, List.drop_left]
  simp only [List.flatten_cons, List.flatten_nil, List.nil_append, List.append_assoc] at htail
  obtain ⟨h0, r0⟩ := step htail (len := 0x60) rfl
  obtain ⟨h1, r1⟩ := step r0 (len := 0x64) rfl
  obtain ⟨h2, _⟩ := step r1 (len := 0x29c) rfl
  exact ⟨h0, h1, h2⟩

private theorem dec_all_slices :
    decFwdBinomLayer4Atom.bytes = (kyberDecapsNeonAtom.bytes.drop 0x8d10).take 0x60 ∧
    decFwdBinomLayer2Atom.bytes = (kyberDecapsNeonAtom.bytes.drop 0x8d70).take 0x64 ∧
    decFwdBinomBarrettAtom.bytes = (kyberDecapsNeonAtom.bytes.drop 0x8dd4).take 0x29c := by
  have hm : fastMatchAllFB [decFwdBinomLayer4Atom.bytes, decFwdBinomLayer2Atom.bytes, decFwdBinomBarrettAtom.bytes]
      (AtomSep.Process.fastDropBytes 0x8d10 kyberDecapsNeonAtom.bytes) = true := rfl
  rcases fastMatchAllFB_sound _ _ hm with ⟨tail, htail⟩
  rw [AtomSep.Process.fastDropBytes_eq_drop] at htail
  have step : ∀ {s rest : List (BitVec 8)} {off len : Nat},
      kyberDecapsNeonAtom.bytes.drop off = s ++ rest →
      AtomSep.Process.fastLenBytes s = len →
      s = (kyberDecapsNeonAtom.bytes.drop off).take len ∧
      kyberDecapsNeonAtom.bytes.drop (off + len) = rest := by
    intro s rest off len h hlen
    rw [AtomSep.Process.fastLenBytes_eq_length] at hlen
    refine ⟨by rw [h, ← hlen, List.take_left], ?_⟩
    rw [← List.drop_drop, h, ← hlen, List.drop_left]
  simp only [List.flatten_cons, List.flatten_nil, List.nil_append, List.append_assoc] at htail
  obtain ⟨h0, r0⟩ := step htail (len := 0x60) rfl
  obtain ⟨h1, r1⟩ := step r0 (len := 0x64) rfl
  obtain ⟨h2, _⟩ := step r1 (len := 0x29c) rfl
  exact ⟨h0, h1, h2⟩

private theorem simdZip1_2d_eq_simdIns64 (a b : BitVec 128) :
    Ntt1024Base.simdZip1_2d a b =
      Ntt1024Base.simdIns64 a 1 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 b 0) :=
  rfl

private theorem layer4_pair_step_trunc {b : Nat} {zLit128 : BitVec 128}
    (hb : b < 16)
    (hz : (Arm64.word32OfBytesLE zetaAtom.bytes (64 + 4 * b)).zeroExtend 128 = zLit128)
    (f : Fin 32 → BitVec 128) :
    let vLo := f ⟨2 * b, by omega⟩
    let vHi := f ⟨2 * b + 1, by omega⟩
    let a := Ntt1024Base.simdZip1_2d vLo vHi
    let bVec := Ntt1024Base.simdZip2_2d vLo vHi
    let zVec := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTbl16b zLit128
      0x03020302030203020100010001000100#128
    let t := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSshr8h
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h bVec zVec) 1)
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSshr8h
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdMul8h
            (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdMul8h bVec
              (dup8x16 (BitVec.truncate 16 0xf301#64))) zVec)
          (dup8x16 0x0d01#16)) 1)
    let a' := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h t a
    let b' := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h a t
    (Ntt1024Base.simdZip1_2d a' b', Ntt1024Base.simdZip2_2d a' b') =
      (vecStage4 f ⟨2 * b, by omega⟩, vecStage4 f ⟨2 * b + 1, by omega⟩) := by
  dsimp only
  rw [simdZip1_2d_eq_simdIns64]
  exact layer4_pair_step hb hz f

local macro "finish_stage32_pairs" stageFn:ident pairFn:ident g:ident : tactic =>
  `(tactic| (
    refine finish_stage32_out ($stageFn $g)
      ($pairFn (b := 0) (by decide) ?_ $g) ($pairFn (b := 1) (by decide) ?_ $g)
      ($pairFn (b := 2) (by decide) ?_ $g) ($pairFn (b := 3) (by decide) ?_ $g)
      ($pairFn (b := 4) (by decide) ?_ $g) ($pairFn (b := 5) (by decide) ?_ $g)
      ($pairFn (b := 6) (by decide) ?_ $g) ($pairFn (b := 7) (by decide) ?_ $g)
      ($pairFn (b := 8) (by decide) ?_ $g) ($pairFn (b := 9) (by decide) ?_ $g)
      ($pairFn (b := 10) (by decide) ?_ $g) ($pairFn (b := 11) (by decide) ?_ $g)
      ($pairFn (b := 12) (by decide) ?_ $g) ($pairFn (b := 13) (by decide) ?_ $g)
      ($pairFn (b := 14) (by decide) ?_ $g) ($pairFn (b := 15) (by decide) ?_ $g) ?_))

local macro "prove_binom_layer4" parentAtom:ident parentLen:ident hSlice:term:max
    sub:ident subLen:ident subNoRel:ident subAl:ident
    startOff:num endOff:num PostTy:ident pl:ident outPtr:ident g:ident rb:ident R:ident
    hx0:ident hx9:ident hx15:ident hzeta:ident hvMask:ident hvQ:ident hcont:ident : tactic =>
  `(tactic| (
    refine reaches_enter_named_subAtom_zetaNtt $sub rfl (start := $startOff)
      (len := 0x60) $parentLen $hSlice fun pl' hlink => ?_
    refine Reaches.mono_pre
      (P' := CodeAtomLoaded $sub pl' ∗ regsOwn $rb ∗ ptsTo $outPtr .full (poly32Bytes $g) ∗
        ptsTo (($pl).atomAddr zetaAtom.id) .discarded zetaTreeNttBytes ∗
        (CodeAtomLoaded $parentAtom $pl ∗ RODataAtomLoaded zetaAtom $pl ∗ $R))
      (by sep_perm) ?_
    rcases ($rb) with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, simd⟩
    cases simd
    dsimp only at $hx0 $hx9 $hx15 $hzeta $hvMask $hvQ ⊢
    subst $hx0 $hx9 $hx15 $hzeta $hvMask $hvQ
    rw [ptsTo_poly32_slots $outPtr, ptsTo_zetaTreeNtt_slots]; dsimp only [zetaNttSlots]
    iterate 15 (fb_ntt_seg $sub $subLen $subNoRel $subAl to 0x0)
    fb_ntt_seg $sub $subLen $subNoRel $subAl to 0x60
    finish_stage32_pairs vecStage4 layer4_pair_step_trunc $g
    iterate 16 (exact fb_fast_w32_zext rfl)
    refine reaches_exit_named_subAtom_zeta $sub rfl hlink zetaTreeNttBytes
      (endOff := $endOff) (by decide) (P' := ptsTo $outPtr .full (poly32Bytes (vecStage4 $g)) ∗ $R)
      ($hcont _ (by unfold $PostTy; dsimp -zeta only; mlkem_regs_refl) rfl rfl)
      (by rw [ptsTo_zetaTreeNtt_slots]; unfold zetaNttSlots; sep_perm)))

local macro "prove_binom_layer2" parentAtom:ident parentLen:ident hSlice:term:max
    sub:ident subLen:ident subNoRel:ident subAl:ident
    startOff:num endOff:num c0Off:term:max PostTy:ident pl:ident outPtr:ident dC0:ident g:ident rb:ident R:ident
    hsp:ident hx8:ident hzeta:ident hvM:ident hvQ:ident hcont:ident : tactic =>
  `(tactic| (
    refine reaches_enter_named_subAtom_zetaNtt $sub rfl (start := $startOff)
      (len := 0x64) $parentLen $hSlice fun pl' hlink => ?_
    have hsp_al : ((($rb).sp &&& 0b1111#64) == 0#64) = true := (bv64_aligned16_iff_mod16 ($rb).sp).mpr $hsp
    refine Reaches.mono_pre
      (P' := CodeAtomLoaded $sub pl' ∗ regsOwn $rb ∗ ptsTo $outPtr .full (poly32Bytes $g) ∗
        ptsTo (($rb).sp + $c0Off) $dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
        ptsTo (($pl).atomAddr zetaAtom.id) .discarded zetaTreeNttBytes ∗
        (CodeAtomLoaded $parentAtom $pl ∗ RODataAtomLoaded zetaAtom $pl ∗ $R))
      (by sep_perm) ?_
    rcases ($rb) with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sp, pstate, fpsr, simd⟩
    cases simd
    dsimp only at $hsp hsp_al $hx8 $hzeta $hvM $hvQ ⊢
    subst $hx8 $hzeta $hvM $hvQ
    rw [ptsTo_poly32_slots $outPtr, ptsTo_zetaTreeNtt_slots]; dsimp only [zetaNttSlots]
    iterate 16 (fb_ntt_seg $sub $subLen $subNoRel $subAl to 0x0c)
    fb_ntt_seg $sub $subLen $subNoRel $subAl to 0x64
    pull_poly32_out $sub $outPtr
    finish_stage32_pairs vecStage2 layer2_pair_step $g
    iterate 16 (exact fb_fast_w64_zext rfl rfl rfl)
    refine reaches_exit_named_subAtom_zeta $sub rfl hlink zetaTreeNttBytes
      (endOff := $endOff) (by decide)
      (P' := ptsTo (sp + $c0Off) $dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
             ptsTo $outPtr .full (poly32Bytes (vecStage2 $g)) ∗ $R)
      ($hcont _ (by unfold $PostTy; dsimp -zeta only; mlkem_regs_refl))
      (by rw [ptsTo_zetaTreeNtt_slots]; unfold zetaNttSlots; sep_perm)))

local macro "prove_binom_barrett" parentAtom:ident parentLen:ident hSlice:term:max
    sub:ident startOff:num endOff:num PostTy:ident pl:ident outPtr:ident g:ident rb:ident R:ident
    hx1:ident hx8:ident hx16:ident hx17:ident hx18:ident hcont:ident : tactic =>
  `(tactic| (
    refine reaches_enter_named_subAtom $sub rfl (start := $startOff) (len := 0x29c)
      $parentLen $hSlice fun pl' hlink => ?_
    refine Reaches.mono_pre
      (P' := CodeAtomLoaded $sub pl' ∗ regsOwn $rb ∗ ptsTo $outPtr .full (poly32Bytes $g) ∗
        (CodeAtomLoaded $parentAtom $pl ∗ $R))
      (by sep_perm) ?_
    rcases ($rb) with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, simd⟩
    cases simd
    dsimp only at $hx1 $hx8 $hx16 $hx17 $hx18 ⊢
    cases ($hx1).symm; cases ($hx8); cases ($hx16); cases ($hx17).symm; cases ($hx18).symm
    rw [ptsTo_poly32_slots $outPtr]
    dsimp only [Ntt1024FwdMem.polySlot8]
    simp only [AtomSep.sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
    fast_ntt768_to_fb 0x29c
    apply Encaps1InvNtt37Step.bind_regs2; intro rb' hrb'
    refine Reaches.mono_pre ?_
      (reaches_exit_named_subAtom $sub rfl hlink (endOff := $endOff) (by decide)
        ($hcont rb' (by subst hrb'; unfold $PostTy; dsimp only; simp only [BitVec.add_assoc, BitVec.reduceAdd, and_self])
          (by subst hrb'; rfl)) rfl)
    rw [ptsTo_poly32_slots $outPtr]
    dsimp only [Ntt1024FwdMem.polySlot8, vecBarrett]
    simp +zetaDelta only [AtomSep.sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd,
      BitVec.add_zero, trunc16_bv64_ofNat, Nat.reduceMod, simdBarrett_mla_eq]
    invntt_frame))

/-! ## 2. `enc` `len = 4`, `len = 2`, Barrett & `kyber_encaps_fwd_binom_ok` (`+0x4748..+0x5714`) -/

private theorem enc_fwd_binom_layer4_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {outPtr : BitVec 64} {g : Fin 32 → BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hx0 : rb.x0 = 0#64) (hx9 : rb.x9 = outPtr + 0x10#64)
    (hx15 : rb.x15 = 0xf301#64) (hx20 : rb.x20 = pl.atomAddr zetaAtom.id)
    (hv15 : rb.simd.v15 = 0x03020302030203020100010001000100#128)
    (hv19 : rb.simd.v19 = dup8x16 0x0d01#16)
    (hcont : ∀ rb' : MachineRegs,
      EncFwdBinomPost rb rb.x1 rb.x8 rb.x17 rb' →
      rb'.simd.v2 = dup8x16 0xf301#16 → rb'.simd.v19 = dup8x16 0x0d01#16 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x5414#64)
        (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb' ∗
         ptsTo outPtr .full (poly32Bytes (vecStage4 g)) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x53b4#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗
       ptsTo outPtr .full (poly32Bytes g) ∗ R) post := by
  prove_binom_layer4 kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len enc_all_slices.1
    encFwdBinomLayer4Atom encFwdBinomLayer4Atom_len encFwdBinomLayer4Atom_norel encFwdBinomLayer4Atom_align
    0x53b4 0x5414 EncFwdBinomPost pl outPtr g rb R hx0 hx9 hx15 hx20 hv15 hv19 hcont

set_option maxHeartbeats 400000 in
private theorem enc_fwd_binom_layer2_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {outPtr : BitVec 64} {dC0 : Dfrac} {g : Fin 32 → BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0)
    (hx8 : rb.x8 = outPtr + 0x10#64) (hx20 : rb.x20 = pl.atomAddr zetaAtom.id)
    (hv2 : rb.simd.v2 = dup8x16 0xf301#16) (hv19 : rb.simd.v19 = dup8x16 0x0d01#16)
    (hcont : ∀ rb' : MachineRegs,
      EncFwdBinomPost rb rb.x1 rb.x8 rb.x17 rb' →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x5478#64)
        (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb' ∗
         ptsTo (rb'.sp + 0x6a0#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
         ptsTo outPtr .full (poly32Bytes (vecStage2 g)) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x5414#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗
       ptsTo (rb.sp + 0x6a0#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
       ptsTo outPtr .full (poly32Bytes g) ∗ R) post := by
  prove_binom_layer2 kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len enc_all_slices.2.1
    encFwdBinomLayer2Atom encFwdBinomLayer2Atom_len encFwdBinomLayer2Atom_norel encFwdBinomLayer2Atom_align
    0x5414 0x5478 0x6a0#64 EncFwdBinomPost pl outPtr dC0 g rb R hsp hx8 hx20 hv2 hv19 hcont

private theorem enc_fwd_binom_barrett_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {x1Init outPtr iNext : BitVec 64} {g : Fin 32 → BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hx1 : rb.x1 = x1Init) (hx8 : rb.x8 = outPtr + 0x10#64)
    (hx16 : rb.x16 = 0x4ebf#64) (hx17 : rb.x17 = outPtr) (hx18 : rb.x18 = iNext)
    (hcont : ∀ rb' : MachineRegs,
      EncFwdBinomPost rb (x1Init + 0x80#64) (outPtr + 0x210#64) iNext rb' →
      rb'.pstate = subPState iNext 4#64 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x5714#64)
        (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb' ∗
         ptsTo outPtr .full (poly32Bytes (vecBarrett g)) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x5478#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb ∗
       ptsTo outPtr .full (poly32Bytes g) ∗ R) post := by
  prove_binom_barrett kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len enc_all_slices.2.2
    encFwdBinomBarrettAtom
    0x5478 0x5714 EncFwdBinomPost pl outPtr g rb R hx1 hx8 hx16 hx17 hx18 hcont

/-- Full NEON `ntt_binomially_sampled_ring_element` body in `neon::kyber_encapsulate`
    (`+0x4748..+0x5714`) connected to `neonPolyNttBinomial16_spec`. -/
theorem kyber_encaps_fwd_binom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {x1Init outPtr iNext : BitVec 64} {dC0 dC1 dIn : Dfrac}
    {inBs : List (BitVec 8)} {f : Poly}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0) (hcst : EncBinomConsts rb)
    (hx1 : rb.x1 = x1Init) (hx8 : rb.x8 = outPtr + 0x10#64) (hx18 : rb.x18 = iNext)
    (hx20 : rb.x20 = pl.atomAddr zetaAtom.id)
    (hout : (rb.sp + 0x60c0#64) + (rb.x17 <<< 9) = outPtr)
    (hin_len : inBs.length = 512) (hf_sz : f.size = 256)
    (hin_b : PolyBounded16 3 (bytesToPoly16 inBs))
    (hin_r : PolyRepresents (bytesToPoly16 inBs) f)
    (hpost : ∀ (rb' : MachineRegs) (outBs : List (BitVec 8)),
      EncFwdBinomPost rb (x1Init + 0x80#64) (outPtr + 0x210#64) iNext rb' →
      rb'.pstate = subPState iNext 4#64 → outBs.length = 512 →
      bytesToPoly16 outBs = neonPolyNttBinomial16 (bytesToPoly16 inBs) →
      (polyNtt f).size = 256 → PolyBounded16 1664 (bytesToPoly16 outBs) →
      PolyRepresents (bytesToPoly16 outBs) (polyNtt f) →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x5714#64)
        (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb' ∗
         ptsTo (rb'.sp + 0x6a0#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
         ptsTo (rb'.sp + 0x6b0#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
         ptsTo (rb'.sp + 0x3250#64) dIn inBs ∗ ptsTo outPtr .full outBs ∗
         ptsToUninit (rb'.sp + 0x750#64) 256 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x4748#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗
       ptsTo (rb.sp + 0x6a0#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
       ptsTo (rb.sp + 0x6b0#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
       ptsTo (rb.sp + 0x3250#64) dIn inBs ∗ ptsToUninit outPtr 512 ∗
       ptsToUninit (rb.sp + 0x750#64) 256 ∗ R) post := by
  let p := bytesToPoly16 inBs
  have hin_eq := (poly32Bytes_polyVec128_bytesToPoly16 hin_len).symm
  rw [hin_eq]
  refine Reaches.mono_pre (by sep_cancel; exact AtomSep.Entails.refl _) (reaches_with_scratch512 (scratchPtr := outPtr) fun outInit => ?_)
  refine Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
    (enc_fwd_binom_layers8_ok hsp hcst hx8 hout fun rb1 h1 hx0_1 hx9_1 hv15_1 hv19_1 => ?_)
  have hsp1 : rb1.sp = rb.sp := h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hx15_0 : rb.x15 = 0xf301#64 := hcst.2.2.2.2.2.2.2.2.2.2.1
  have hx16_0 : rb.x16 = 0x4ebf#64 := hcst.2.2.2.2.2.2.2.2.2.2.2.1
  rw [← hsp1]
  refine Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
    (enc_fwd_binom_layer4_ok hx0_1 hx9_1 (h1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx15_0)
      (h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx20) hv15_1 hv19_1 fun rb2 h2 hv2_2 hv19_2 => ?_)
  have h12 := h1.trans h2
  have hsp2 : rb2.sp = rb1.sp := h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [← hsp2]
  refine Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
    (enc_fwd_binom_layer2_ok ((hsp2.trans hsp1) ▸ hsp) (h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1)
      (h12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx20) hv2_2 hv19_2 fun rb3 h3 => ?_)
  have h13 := h12.trans h3
  have hsp3 : rb3.sp = rb2.sp := h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [← hsp3]
  refine Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
    (enc_fwd_binom_barrett_ok (h3.1.trans (h2.1.trans (h1.1.trans hx1)))
      (h3.2.2.2.2.2.2.1.trans (h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1))
      (h13.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx16_0)
      (h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
      (h13.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx18) fun rb4 h4 hpst4 => ?_)
  have h14 := h13.trans h4
  have hsp4 : rb4.sp = rb3.sp := h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [← hsp4, ← hin_eq]
  let outBs := poly32Bytes (vecPolyNttBinom (PolyVec128 p))
  have hp_sz : p.size = 256 := by simp [p, bytesToPoly16]
  have hout_eq : bytesToPoly16 outBs = neonPolyNttBinomial16 p := by
    dsimp [outBs]; rw [bytesToPoly16_poly32Bytes, vecPolyNttBinom_eq hp_sz]
  rcases neonPolyNttBinomial16_spec hin_b hin_r hf_sz with ⟨hntt_sz, hbnd, hrep⟩
  exact Reaches.mono_pre (by dsimp only [outBs, vecPolyNttBinom]; sep_cancel)
    (hpost rb4 outBs h14 hpst4 (poly32Bytes_length _) hout_eq hntt_sz (hout_eq.symm ▸ hbnd) (hout_eq.symm ▸ hrep))

/-! ## 3. `dec` `len = 4`, `len = 2`, Barrett & `kyber_decaps_fwd_binom_ok` (`+0x8088..+0x9070`) -/

private theorem dec_fwd_binom_layer4_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {outPtr : BitVec 64} {g : Fin 32 → BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hx0 : rb.x0 = 0#64) (hx9 : rb.x9 = outPtr + 0x10#64)
    (hx15 : rb.x15 = 0xf301#64) (hx23 : rb.x23 = pl.atomAddr zetaAtom.id)
    (hv6 : rb.simd.v6 = 0x03020302030203020100010001000100#128)
    (hv17 : rb.simd.v17 = dup8x16 0x0d01#16)
    (hcont : ∀ rb' : MachineRegs,
      DecFwdBinomPost rb rb.x1 rb.x8 rb.x17 rb' →
      rb'.simd.v0 = dup8x16 0xf301#16 → rb'.simd.v17 = dup8x16 0x0d01#16 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x8d70#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb' ∗
         ptsTo outPtr .full (poly32Bytes (vecStage4 g)) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x8d10#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗
       ptsTo outPtr .full (poly32Bytes g) ∗ R) post := by
  prove_binom_layer4 kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len dec_all_slices.1
    decFwdBinomLayer4Atom decFwdBinomLayer4Atom_len decFwdBinomLayer4Atom_norel decFwdBinomLayer4Atom_align
    0x8d10 0x8d70 DecFwdBinomPost pl outPtr g rb R hx0 hx9 hx15 hx23 hv6 hv17 hcont

set_option maxHeartbeats 400000 in
private theorem dec_fwd_binom_layer2_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {outPtr : BitVec 64} {dC0 : Dfrac} {g : Fin 32 → BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0)
    (hx8 : rb.x8 = outPtr + 0x10#64) (hx23 : rb.x23 = pl.atomAddr zetaAtom.id)
    (hv0 : rb.simd.v0 = dup8x16 0xf301#16) (hv17 : rb.simd.v17 = dup8x16 0x0d01#16)
    (hcont : ∀ rb' : MachineRegs,
      DecFwdBinomPost rb rb.x1 rb.x8 rb.x17 rb' →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x8dd4#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb' ∗
         ptsTo (rb'.sp + 0x180#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
         ptsTo outPtr .full (poly32Bytes (vecStage2 g)) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x8d70#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗
       ptsTo (rb.sp + 0x180#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
       ptsTo outPtr .full (poly32Bytes g) ∗ R) post := by
  prove_binom_layer2 kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len dec_all_slices.2.1
    decFwdBinomLayer2Atom decFwdBinomLayer2Atom_len decFwdBinomLayer2Atom_norel decFwdBinomLayer2Atom_align
    0x8d70 0x8dd4 0x180#64 DecFwdBinomPost pl outPtr dC0 g rb R hsp hx8 hx23 hv0 hv17 hcont

private theorem dec_fwd_binom_barrett_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {x1Init outPtr iNext : BitVec 64} {g : Fin 32 → BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hx1 : rb.x1 = x1Init) (hx8 : rb.x8 = outPtr + 0x10#64)
    (hx16 : rb.x16 = 0x4ebf#64) (hx17 : rb.x17 = outPtr) (hx18 : rb.x18 = iNext)
    (hcont : ∀ rb' : MachineRegs,
      DecFwdBinomPost rb (x1Init + 0x80#64) (outPtr + 0x210#64) iNext rb' →
      rb'.pstate = subPState iNext 4#64 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x9070#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb' ∗
         ptsTo outPtr .full (poly32Bytes (vecBarrett g)) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x8dd4#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗
       ptsTo outPtr .full (poly32Bytes g) ∗ R) post := by
  prove_binom_barrett kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len dec_all_slices.2.2
    decFwdBinomBarrettAtom
    0x8dd4 0x9070 DecFwdBinomPost pl outPtr g rb R hx1 hx8 hx16 hx17 hx18 hcont

/-- Full NEON `ntt_binomially_sampled_ring_element` body in `neon::kyber_decapsulate`
    (`+0x8088..+0x9070`) connected to `neonPolyNttBinomial16_spec`. -/
theorem kyber_decaps_fwd_binom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {x1Init outPtr iNext : BitVec 64} {dC0 dC1 dIn : Dfrac}
    {inBs : List (BitVec 8)} {f : Poly}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0) (hcst : DecBinomConsts rb)
    (hx1 : rb.x1 = x1Init) (hx8 : rb.x8 = outPtr + 0x10#64) (hx18 : rb.x18 = iNext)
    (hx23 : rb.x23 = pl.atomAddr zetaAtom.id)
    (hout : (rb.sp + 0x6750#64) + (rb.x17 <<< 9) = outPtr)
    (hin_len : inBs.length = 512) (hf_sz : f.size = 256)
    (hin_b : PolyBounded16 3 (bytesToPoly16 inBs))
    (hin_r : PolyRepresents (bytesToPoly16 inBs) f)
    (hpost : ∀ (rb' : MachineRegs) (outBs : List (BitVec 8)),
      DecFwdBinomPost rb (x1Init + 0x80#64) (outPtr + 0x210#64) iNext rb' →
      rb'.pstate = subPState iNext 4#64 → outBs.length = 512 →
      bytesToPoly16 outBs = neonPolyNttBinomial16 (bytesToPoly16 inBs) →
      (polyNtt f).size = 256 → PolyBounded16 1664 (bytesToPoly16 outBs) →
      PolyRepresents (bytesToPoly16 outBs) (polyNtt f) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x9070#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb' ∗
         ptsTo (rb'.sp + 0x180#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
         ptsTo (rb'.sp + 0x190#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
         ptsTo (rb'.sp + 0x38e0#64) dIn inBs ∗ ptsTo outPtr .full outBs ∗
         ptsToUninit (rb'.sp + 0x780#64) 288 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x8088#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗
       ptsTo (rb.sp + 0x180#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
       ptsTo (rb.sp + 0x190#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
       ptsTo (rb.sp + 0x38e0#64) dIn inBs ∗ ptsToUninit outPtr 512 ∗
       ptsToUninit (rb.sp + 0x780#64) 288 ∗ R) post := by
  let p := bytesToPoly16 inBs
  have hin_eq := (poly32Bytes_polyVec128_bytesToPoly16 hin_len).symm
  rw [hin_eq]
  refine Reaches.mono_pre (by sep_cancel; exact AtomSep.Entails.refl _) (reaches_with_scratch512 (scratchPtr := outPtr) fun outInit => ?_)
  refine Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
    (dec_fwd_binom_layers8_ok hsp hcst hx8 hout fun rb1 h1 hx0_1 hx9_1 hv6_1 hv17_1 => ?_)
  have hsp1 : rb1.sp = rb.sp := h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hx15_0 : rb.x15 = 0xf301#64 := hcst.2.2.2.2.2.2.2.2.2.2.1
  have hx16_0 : rb.x16 = 0x4ebf#64 := hcst.2.2.2.2.2.2.2.2.2.2.2.1
  rw [← hsp1]
  refine Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
    (dec_fwd_binom_layer4_ok hx0_1 hx9_1 (h1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx15_0)
      (h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx23) hv6_1 hv17_1 fun rb2 h2 hv0_2 hv17_2 => ?_)
  have h12 := h1.trans h2
  have hsp2 : rb2.sp = rb1.sp := h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [← hsp2]
  refine Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
    (dec_fwd_binom_layer2_ok ((hsp2.trans hsp1) ▸ hsp) (h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1)
      (h12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx23) hv0_2 hv17_2 fun rb3 h3 => ?_)
  have h13 := h12.trans h3
  have hsp3 : rb3.sp = rb2.sp := h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [← hsp3]
  refine Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
    (dec_fwd_binom_barrett_ok (h3.1.trans (h2.1.trans (h1.1.trans hx1)))
      (h3.2.2.2.2.2.2.1.trans (h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1))
      (h13.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx16_0)
      (h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
      (h13.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx18) fun rb4 h4 hpst4 => ?_)
  have h14 := h13.trans h4
  have hsp4 : rb4.sp = rb3.sp := h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [← hsp4, ← hin_eq]
  let outBs := poly32Bytes (vecPolyNttBinom (PolyVec128 p))
  have hp_sz : p.size = 256 := by simp [p, bytesToPoly16]
  have hout_eq : bytesToPoly16 outBs = neonPolyNttBinomial16 p := by
    dsimp [outBs]; rw [bytesToPoly16_poly32Bytes, vecPolyNttBinom_eq hp_sz]
  rcases neonPolyNttBinomial16_spec hin_b hin_r hf_sz with ⟨hntt_sz, hbnd, hrep⟩
  exact Reaches.mono_pre (by dsimp only [outBs, vecPolyNttBinom]; sep_cancel)
    (hpost rb4 outBs h14 hpst4 (poly32Bytes_length _) hout_eq hntt_sz (hout_eq.symm ▸ hbnd) (hout_eq.symm ▸ hrep))

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBinom
