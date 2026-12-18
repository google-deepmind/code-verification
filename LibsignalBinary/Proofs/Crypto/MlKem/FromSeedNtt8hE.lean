/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt8hBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18hStep
import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
meta import Lean
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18hStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper

/-!
# `eHat` Binomial NTT Layer 7 & Stages `8h` Stepper (`FromSeedNtt8hE`)

4-slice `AutoFastNttStepper.fast_binom_steps` stepper for `eHat` (`+0x55e4 .. +0x626c`)
binomial NTT Layer 7 + Stages `8h` (`vCnt = 8, 4, 2, 1`) in `generate_keypair_compressed`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt8hE

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp MachineRegs SimdRegs Reaches emp ptsTo regsOwn)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (
  generateKeypairAtom vecSlotsFrom vecSlotsFrom_eq_ptsTo
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (generateKeypairAtom_len poly32Bytes)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase (vecBinomAfter8 vecBinomLayer7 vecStage8h)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdBase (cbdCstNtt)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt8hBase (ELoopInv)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step (
  with_sub_front drop_sub_front bind_regs2
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18hStep (bnAt)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper (sub_pc_adv_gen sub_pc_enter_gen)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)

private def bnSlotsFrom (base : BitVec 64) (u : Fin 32 → BitVec 128)
    (startOff k : Nat) : Nat → SepProp
  | 0 => emp
  | n + 1 =>
    ptsTo (base + BitVec.ofNat 64 startOff) .full (leBytes128 (bnAt u k)) ∗
    bnSlotsFrom base u (startOff + 16) (k + 1) n

set_option maxRecDepth 262144 in
private theorem ptsTo_poly32_eq_bnSlots (base : BitVec 64) (off : Nat) (u : Fin 32 → BitVec 128)
    (h : off + 512 ≤ 2 ^ 64 := by decide) :
    ptsTo (base + BitVec.ofNat 64 off) .full (poly32Bytes u) = bnSlotsFrom base u off 0 32 := by
  have hv := vecSlotsFrom_eq_ptsTo base .full u off 0 32 h
  change vecSlotsFrom base .full u off 0 32 =
    ptsTo (base + BitVec.ofNat 64 off) .full (poly32Bytes u) at hv
  exact hv.symm

private theorem ptsTo_poly32_out_eq_bnSlots (outPtr : BitVec 64) (u : Fin 32 → BitVec 128) :
    ptsTo outPtr .full (poly32Bytes u) = bnSlotsFrom outPtr u 0 0 32 := by
  have h := ptsTo_poly32_eq_bnSlots outPtr 0 u
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using h

private theorem pack_slots23_600 {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 : BitVec 128}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ s23' : Fin 32 → BitVec 128, Reaches onExit pc (vecSlotsFrom sp .full s23' 0x600 0 23 ∗ R) post) :
    Reaches onExit pc
      (ptsTo (sp + 0x600#64) .full (leBytes128 a0) ∗ ptsTo (sp + 0x610#64) .full (leBytes128 a1) ∗
       ptsTo (sp + 0x620#64) .full (leBytes128 a2) ∗ ptsTo (sp + 0x630#64) .full (leBytes128 a3) ∗
       ptsTo (sp + 0x640#64) .full (leBytes128 a4) ∗ ptsTo (sp + 0x650#64) .full (leBytes128 a5) ∗
       ptsTo (sp + 0x660#64) .full (leBytes128 a6) ∗ ptsTo (sp + 0x670#64) .full (leBytes128 a7) ∗
       ptsTo (sp + 0x680#64) .full (leBytes128 a8) ∗ ptsTo (sp + 0x690#64) .full (leBytes128 a9) ∗
       ptsTo (sp + 0x6a0#64) .full (leBytes128 a10) ∗ ptsTo (sp + 0x6b0#64) .full (leBytes128 a11) ∗
       ptsTo (sp + 0x6c0#64) .full (leBytes128 a12) ∗ ptsTo (sp + 0x6d0#64) .full (leBytes128 a13) ∗
       ptsTo (sp + 0x6e0#64) .full (leBytes128 a14) ∗ ptsTo (sp + 0x6f0#64) .full (leBytes128 a15) ∗
       ptsTo (sp + 0x700#64) .full (leBytes128 a16) ∗ ptsTo (sp + 0x710#64) .full (leBytes128 a17) ∗
       ptsTo (sp + 0x720#64) .full (leBytes128 a18) ∗ ptsTo (sp + 0x730#64) .full (leBytes128 a19) ∗
       ptsTo (sp + 0x740#64) .full (leBytes128 a20) ∗ ptsTo (sp + 0x750#64) .full (leBytes128 a21) ∗
       ptsTo (sp + 0x760#64) .full (leBytes128 a22) ∗ R) post := by
  let s : Fin 32 → BitVec 128 := fun k => match k.val with
    | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 | 7 => a7
    | 8 => a8 | 9 => a9 | 10 => a10 | 11 => a11 | 12 => a12 | 13 => a13 | 14 => a14 | 15 => a15
    | 16 => a16 | 17 => a17 | 18 => a18 | 19 => a19 | 20 => a20 | 21 => a21 | 22 => a22
    | _ => 0#128
  refine Reaches.mono_pre ?_ (h s)
  dsimp only [vecSlotsFrom, s]
  simp only [AtomSep.sepConj_assoc, AtomSep.sepConj_emp]
  invntt_frame

set_option maxRecDepth 8192 in
private def e0Bytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x55e4 0x26c
set_option maxRecDepth 8192 in
private def e1Bytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x5850 0x310
set_option maxRecDepth 8192 in
private def e2Bytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x5b60 0x380
set_option maxRecDepth 8192 in
private def e3Bytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x5ee0 0x38c

private noncomputable def checkSlicesE (xs : List (BitVec 8)) (pos : Nat) :
    List (Nat × List (BitVec 8)) → Bool
  | [] => true
  | (start, target) :: rest =>
    let xs' := AtomSep.Process.fastDropBytes (start - pos) xs
    (AtomSep.Process.fastMatchBytes target xs').isSome && checkSlicesE xs' start rest

private def SlicesMatchE (orig : List (BitVec 8)) : List (Nat × List (BitVec 8)) → Prop
  | [] => True
  | (start, target) :: rest =>
    target = (orig.drop start).take target.length ∧ SlicesMatchE orig rest

private def slicesSortedE (pos : Nat) : List (Nat × List (BitVec 8)) → Bool
  | [] => true
  | (start, _) :: rest => decide (pos ≤ start) && slicesSortedE start rest

private theorem checkSlicesE_sound :
    ∀ (orig : List (BitVec 8)) (pos : Nat) (slices : List (Nat × List (BitVec 8))),
      slicesSortedE pos slices = true →
      checkSlicesE (orig.drop pos) pos slices = true →
      SlicesMatchE orig slices
  | _, _, [], _, _ => trivial
  | orig, pos, (start, target) :: rest, hsort, hchk => by
    simp only [slicesSortedE, Bool.and_eq_true, decide_eq_true_eq] at hsort
    simp only [checkSlicesE, Bool.and_eq_true] at hchk
    have hdrop : AtomSep.Process.fastDropBytes (start - pos) (orig.drop pos) = orig.drop start := by
      rw [AtomSep.Process.fastDropBytes_eq_drop, List.drop_drop, Nat.add_sub_cancel' hsort.1]
    refine ⟨?_, ?_⟩
    · have h1 := hchk.1; rw [hdrop] at h1
      cases hm : AtomSep.Process.fastMatchBytes target (orig.drop start) with
      | none => simp [hm] at h1
      | some rem => rw [AtomSep.Process.fastMatchBytes_sound target hm, List.take_left]
    · exact checkSlicesE_sound orig start rest hsort.2 (hdrop ▸ hchk.2)

private theorem slice_eq_of_len_e {orig target : List (BitVec 8)} {start len : Nat}
    (hm : target = (orig.drop start).take target.length)
    (hl : AtomSep.Process.fastLenBytes target = len := by rfl) :
    target = (orig.drop start).take len := by
  rw [AtomSep.Process.fastLenBytes_eq_length] at hl; exact hl ▸ hm

set_option maxRecDepth 8000 in
private theorem e_all_slices : SlicesMatchE generateKeypairAtom.bytes
    [(0x55e4, e0Bytes), (0x5850, e1Bytes), (0x5b60, e2Bytes), (0x5ee0, e3Bytes)] :=
  checkSlicesE_sound generateKeypairAtom.bytes 0 _ (by decide) rfl

private theorem e_norel_win :
    generateKeypairAtom.relocs.all (fun r => decide (r.offset < 0x55e4 ∨ 0x626c ≤ r.offset)) = true := by
  decide

private theorem e_norel {start len : Nat}
    (hge : 0x55e4 ≤ start := by decide) (hle : start + len ≤ 0x626c := by decide) :
    generateKeypairAtom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true := by
  have hwin := List.all_eq_true.mp e_norel_win
  rw [List.all_eq_true]; intro r hr
  have h := of_decide_eq_true (hwin r hr); exact decide_eq_true (by omega)

private theorem fast_len_eq_e {xs : List (BitVec 8)} {n : Nat}
    (h : AtomSep.Process.fastLenBytes xs = n) : xs.length = n := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; exact h

private theorem shift8_or_eq_add_e (a b : Nat) (hb : b < 256) :
    a <<< 8 ||| b = a * 256 + b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, show a * 256 + b = 2 ^ 8 * a + b by omega,
      Nat.testBit_two_pow_mul_add a (show b < 2 ^ 8 by omega) i]
  by_cases hi : i < 8
  · simp [hi, show ¬(i ≥ 8) by omega]
  · have hb0 : b.testBit i = false := Nat.testBit_lt_two_pow (by
      have hpow : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega); omega)
    simp [hi, show i ≥ 8 by omega, hb0]

private theorem fastWordEq_e (b0 b1 b2 b3 : BitVec 8) (w : BitVec 32) :
    Nat.beq
      (Nat.add b0.toFin.val (Nat.mul 256 (Nat.add b1.toFin.val
        (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val))))))
      w.toFin.val = ((b3 ++ b2 ++ b1 ++ b0) == w) := by
  have hval : (b3 ++ b2 ++ b1 ++ b0).toNat =
      b0.toFin.val + 256 * (b1.toFin.val + 256 * (b2.toFin.val + 256 * b3.toFin.val)) := by
    simp only [BitVec.toNat_append]
    rw [shift8_or_eq_add_e _ _ b2.isLt, shift8_or_eq_add_e _ _ b1.isLt, shift8_or_eq_add_e _ _ b0.isLt]
    change _ = b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)); omega
  change Nat.beq _ w.toNat = ((b3 ++ b2 ++ b1 ++ b0) == w)
  have hbeq : ((b3 ++ b2 ++ b1 ++ b0) == w) = Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat := by
    cases h : ((b3 ++ b2 ++ b1 ++ b0) == w)
    · symm; cases hb : Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat
      · rfl
      · have heq := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true hb); subst heq; simp at h
    · symm; rw [beq_iff_eq] at h; subst h; exact Nat.beq_refl _
  rw [hbeq, hval]; rfl

private inductive FastBytePhaseE where
  | s0 | s1 (b0 : Nat) | s2 (b0 b1 : Nat) | s3 (b0 b1 b2 : Nat)

private noncomputable def fastNttLookupE : Ntt768SimdMoves.WordTree → Nat → Nat :=
  @Ntt768SimdMoves.WordTree.rec (fun _ => Nat → Nat)
    (fun w _ => w.toFin.val)
    (fun _ _ ihE ihO idx =>
      @Bool.rec (fun _ => Nat) (ihO (Nat.div idx 2)) (ihE (Nat.div idx 2)) (Nat.beq (Nat.mod idx 2) 0))

private theorem fastNttLookupE_eq : ∀ (t : Ntt768SimdMoves.WordTree) (idx : Nat),
    fastNttLookupE t idx = (t.lookup idx).toFin.val
  | .leaf _, _ => rfl
  | .node even odd, idx => by
    change @Bool.rec (fun _ => Nat) (fastNttLookupE odd (Nat.div idx 2)) (fastNttLookupE even (Nat.div idx 2))
      (Nat.beq (Nat.mod idx 2) 0) = _
    dsimp only [Ntt768SimdMoves.WordTree.lookup]
    cases h : Nat.beq (Nat.mod idx 2) 0
    · have h' : (idx % 2 == 0) = false := h; rw [h']; exact fastNttLookupE_eq odd (idx / 2)
    · have h' : (idx % 2 == 0) = true := h; rw [h']; exact fastNttLookupE_eq even (idx / 2)

private noncomputable def fastCheckNttWTreeE (t : Ntt768SimdMoves.WordTree) :
    List (BitVec 8) → FastBytePhaseE → Nat → Bool :=
  @List.rec (BitVec 8) (fun _ => FastBytePhaseE → Nat → Bool)
    (fun _ _ => true)
    (fun b _ ih phase base =>
      @FastBytePhaseE.rec (fun _ => Bool)
        (ih (.s1 b.toFin.val) base)
        (fun b0 => ih (.s2 b0 b.toFin.val) base)
        (fun b0 b1 => ih (.s3 b0 b1 b.toFin.val) base)
        (fun b0 b1 b2 =>
          @Bool.rec (fun _ => Bool) false (ih .s0 (Nat.succ base))
            (Nat.beq (Nat.add b0 (Nat.mul 256 (Nat.add b1 (Nat.mul 256 (Nat.add b2 (Nat.mul 256 b.toFin.val))))))
              (fastNttLookupE t base)))
        phase)

private theorem fastCheckNttWTreeE_eq (t : Ntt768SimdMoves.WordTree) : ∀ (bs : List (BitVec 8)) (base : Nat),
    fastCheckNttWTreeE t bs .s0 base = Ntt768SimdMoves.checkWordTree bs base t
  | b0 :: b1 :: b2 :: b3 :: rest, base => by
    change @Bool.rec (fun _ => Bool) false (fastCheckNttWTreeE t rest .s0 (Nat.succ base))
      (Nat.beq (Nat.add b0.toFin.val (Nat.mul 256 (Nat.add b1.toFin.val
        (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val)))))) (fastNttLookupE t base)) = _
    dsimp only [Ntt768SimdMoves.checkWordTree]
    rw [fastNttLookupE_eq, fastWordEq_e]
    cases ((b3 ++ b2 ++ b1 ++ b0) == t.lookup base)
    · rfl
    · simp only [Bool.true_and]; exact fastCheckNttWTreeE_eq t rest (base + 1)
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ => rfl

private theorem fastCheckNttWTreeE_sound {t : Ntt768SimdMoves.WordTree} {bs : List (BitVec 8)}
    (h : fastCheckNttWTreeE t bs .s0 0 = true) :
    Ntt768SimdMoves.checkWordTree bs 0 t = true := by
  rw [← fastCheckNttWTreeE_eq]; exact h

private meta partial def buildNttWTreeExprE (words : Array Lean.Expr) : Lean.Expr :=
  if _ : words.size ≤ 1 then
    let w := if h0 : 0 < words.size then words[0] else
      Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 32) (Lean.mkNatLit 0)
    Lean.mkApp (Lean.mkConst ``Ntt768SimdMoves.WordTree.leaf) w
  else Id.run do
    let mut evens : Array Lean.Expr := #[]
    let mut odds : Array Lean.Expr := #[]
    for i in [0 : words.size] do
      if i % 2 == 0 then evens := evens.push words[i]! else odds := odds.push words[i]!
    return Lean.mkApp2 (Lean.mkConst ``Ntt768SimdMoves.WordTree.node)
      (buildNttWTreeExprE evens) (buildNttWTreeExprE odds)

private meta partial def extractWordsFromNttTreeE (t : Lean.Expr) : Array Lean.Expr :=
  let tc := t.cleanupAnnotations
  if tc.isAppOfArity ``Ntt768SimdMoves.WordTree.leaf 1 then #[tc.getArg! 0]
  else if tc.isAppOfArity ``Ntt768SimdMoves.WordTree.node 2 then
    let ev := extractWordsFromNttTreeE (tc.getArg! 0)
    let od := extractWordsFromNttTreeE (tc.getArg! 1)
    Id.run do
      let mut res : Array Lean.Expr := Array.mkEmpty (ev.size + od.size)
      for i in [0 : ev.size] do
        res := res.push ev[i]!
        if i < od.size then res := res.push od[i]!
      return res
  else #[]

local elab "#derive_ntt_cached_e" id:ident : command => do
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
            | throwError "derive_ntt_cached_e: non-literal byte"
          byteVals := byteVals.push b.toNat
          cur ← Lean.Meta.whnf (cur.getArg! 2)
        let n := byteVals.size; let nWords := n / 4
        let mut wLits : Array Lean.Expr := Array.mkEmpty nWords
        for k in [0 : nWords] do
          let wNat := byteVals[4 * k]! ||| (byteVals[4 * k + 1]! <<< 8) |||
            (byteVals[4 * k + 2]! <<< 16) ||| (byteVals[4 * k + 3]! <<< 24)
          wLits := wLits.push (Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 32) (Lean.mkNatLit wNat))
        return (n, buildNttWTreeExprE wLits)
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
        (Lean.mkConst ``Ntt768SimdMoves.WordTree) treeE (.regular 0) .safe [tNm]))
      Lean.enableRealizationsForConst tNm
      let tConst := Lean.mkConst tNm
      let chkTy := Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one]) (Lean.mkConst ``Bool)
        (Lean.mkApp3 (Lean.mkConst ``Ntt768SimdMoves.checkWordTree) bytesExpr (Lean.mkNatLit 0) tConst)
        (Lean.mkConst ``Bool.true)
      let chkPrf := Lean.mkAppN (Lean.mkConst ``fastCheckNttWTreeE_sound)
        #[tConst, bytesExpr, Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)]
      Lean.addDecl (.thmDecl { name := cNm, levelParams := [], type := chkTy, value := chkPrf })
      Lean.enableRealizationsForConst cNm
      let lenExpr := Lean.mkApp2 (Lean.mkConst ``List.length [Lean.Level.zero])
        (Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 8)) bytesExpr
      let lenSymmTy := Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit n) lenExpr
      let hLenFwd := Lean.mkAppN (Lean.mkConst ``fast_len_eq_e)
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

private meta def regToExprE : Arm64.Reg → Lean.Expr
  | .gpr r => Lean.mkApp (Lean.mkConst ``Arm64.Reg.gpr) (Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 5) (Lean.mkNatLit r.toNat))
  | .sp => Lean.mkConst ``Arm64.Reg.sp
  | .xzr => Lean.mkConst ``Arm64.Reg.xzr

private meta def instrToExprE? (inst : Arm64.Instr) : Option Lean.Expr :=
  let bE := fun (b : Bool) => if b then Lean.mkConst ``Bool.true else Lean.mkConst ``Bool.false
  let bv := fun (w n : Nat) => Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit w) (Lean.mkNatLit n)
  let am := fun (base : Arm64.Reg) (imm : BitVec 64) => Lean.mkApp2 (Lean.mkConst ``Arm64.AddrMode.Offset) (regToExprE base) (bv 64 imm.toNat)
  let qSz := Lean.mkConst ``Arm64.SimdMemSize.Q128
  match inst with
  | .simdThreeSame q u sz rm op rn rd =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.simdThreeSame) #[bE q, bE u, bv 2 sz.toNat, bv 5 rm.toNat, bv 5 op.toNat, bv 5 rn.toNat, bv 5 rd.toNat])
  | .simdImmShift q u immh immb opc rn rd =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.simdImmShift) #[bE q, bE u, bv 4 immh.toNat, bv 3 immb.toNat, bv 5 opc.toNat, bv 5 rn.toNat, bv 5 rd.toNat])
  | .simdInsDup q op imm5 imm4 rn rd =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.simdInsDup) #[bE q, bE op, bv 5 imm5.toNat, bv 4 imm4.toNat, bv 5 rn.toNat, bv 5 rd.toNat])
  | .ldrSimd .Q128 vt (.Offset base imm) => some (Lean.mkApp3 (Lean.mkConst ``Arm64.Instr.ldrSimd) qSz (bv 5 vt.toNat) (am base imm))
  | .strSimd .Q128 vt (.Offset base imm) => some (Lean.mkApp3 (Lean.mkConst ``Arm64.Instr.strSimd) qSz (bv 5 vt.toNat) (am base imm))
  | .ldpSimd .Q128 vt1 vt2 (.Offset base imm) => some (Lean.mkApp4 (Lean.mkConst ``Arm64.Instr.ldpSimd) qSz (bv 5 vt1.toNat) (bv 5 vt2.toNat) (am base imm))
  | .stpSimd .Q128 vt1 vt2 (.Offset base imm) => some (Lean.mkApp4 (Lean.mkConst ``Arm64.Instr.stpSimd) qSz (bv 5 vt1.toNat) (bv 5 vt2.toNat) (am base imm))
  | .moveWide .W32 .MOVZ rd imm16 hw =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.moveWide) #[Lean.mkConst ``Arm64.RegWidth.W32, Lean.mkConst ``Arm64.MoveWideOp.MOVZ, regToExprE rd, bv 16 imm16.toNat, Lean.mkNatLit hw])
  | .logicalShift .W64 .ORR rd rn rm .LSL amt =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.logicalShift) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.LogicalOp.ORR, regToExprE rd, regToExprE rn, regToExprE rm, Lean.mkConst ``Arm64.ShiftType.LSL, Lean.mkNatLit amt])
  | .addSubImm .W64 .ADD rd rn imm12 sh =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubImm) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.ADD, regToExprE rd, regToExprE rn, bv 12 imm12.toNat, bE sh])
  | .addSubImm .W64 .SUBS .xzr rn imm12 sh =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubImm) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.SUBS, Lean.mkConst ``Arm64.Reg.xzr, regToExprE rn, bv 12 imm12.toNat, bE sh])
  | .addSubShift .W64 .ADD rd rn rm .LSL amt =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubShift) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.ADD, regToExprE rd, regToExprE rn, regToExprE rm, Lean.mkConst ``Arm64.ShiftType.LSL, Lean.mkNatLit amt])
  | _ => none

private meta def buildCachedFastNttE? (mvarId : Lean.MVarId) :
    Lean.MetaM (Option Encaps1InvNtt37Step.FastNttAtomFacts) :=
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
    let wordLits := extractWordsFromNttTreeE ti.value
    let cb : Ntt768Step.CachedAtomFacts := {
      atomExpr := atomExpr, bytesExpr := bytesExpr, atomLen := wordLits.size * 4,
      hAtomLenSymm := Lean.mkConst lNm, hAlignAtom := Lean.mkConst aNm,
      wordTree? := some (Lean.mkConst tNm, Lean.mkConst cNm, wordLits)
    }
    let mut decoded : Array (Option (Arm64.Instr × Lean.Expr × Lean.Expr)) := Array.mkEmpty wordLits.size
    for wLit in wordLits do
      let some wBv ← AtomSep.SymExecImpl.evalClosedBitVecNat? 32 wLit | return none
      match Arm64.decode wBv >>= fun i => (instrToExprE? i).map (i, ·) with
      | some (inst, instExpr) =>
        let hDec ← match ← Ntt768Step.mkFastDecodeProof wBv.toNat.toUInt32 wLit instExpr with
          | some h => Pure.pure h
          | none =>
            let optInstr := Lean.mkApp (Lean.mkConst ``Option [Lean.Level.zero]) (Lean.mkConst ``Arm64.Instr)
            let someInst := Lean.mkApp2 (Lean.mkConst ``Option.some [Lean.Level.zero]) (Lean.mkConst ``Arm64.Instr) instExpr
            Lean.Meta.mkExpectedTypeHint (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) optInstr someInst)
              (← Lean.Meta.mkEq (Lean.mkApp (Lean.mkConst ``Arm64.decode) wLit) someInst)
        decoded := decoded.push (some (inst, instExpr, hDec))
      | none => decoded := decoded.push none
    return some ⟨cb, Lean.mkConst tNm, Lean.mkConst cNm, wordLits, decoded⟩

private meta def rewriteDecodeFastCoreE? (e : Lean.Expr) : Lean.MetaM (Option Lean.Expr) := do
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

private meta partial def rewriteBinomProofE (e : Lean.Expr) :
    Lean.MonadCacheT Lean.ExprStructEq Lean.Expr Lean.MetaM Lean.Expr :=
  Lean.checkCache (⟨e⟩ : Lean.ExprStructEq) fun _ => do
    if let some prf ← rewriteDecodeFastCoreE? e then return prf
    if e.isAppOfArity ``of_decide_eq_true 3 then
      let p := (e.getArg! 0).cleanupAnnotations
      if p.isAppOfArity ``LE.le 4 && (p.getArg! 0).cleanupAnnotations.isConstOf ``Nat then
        let a := p.getArg! 2; let b := p.getArg! 3
        if !a.hasLooseBVars && !b.hasLooseBVars then
          return Lean.mkApp3 (Lean.mkConst ``Nat.le_of_ble_eq_true) a b
            (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
    match e with
    | .app f a => return e.updateApp! (← rewriteBinomProofE f) (← rewriteBinomProofE a)
    | .lam _ t b _ => return e.updateLambdaE! t (← rewriteBinomProofE b)
    | .letE _ t v b _ => return e.updateLetE! t (← rewriteBinomProofE v) (← rewriteBinomProofE b)
    | .mdata _ b => return e.updateMData! (← rewriteBinomProofE b)
    | _ => return e

private meta def atStopOffE (goal : Lean.MVarId) (stopOff : Nat) : Lean.MetaM Bool :=
  goal.withContext do
    let gTy := (← Lean.instantiateMVars (← goal.getType)).cleanupAnnotations
    if gTy.isAppOfArity ``AtomSep.Reaches 4 then
      if let some (_, _, curOff, _) ← AtomSep.SymExecImpl.parseAtomPc? (gTy.getArg! 1) then
        return curOff == stopOff
    return false

private meta def latchFpsrE (mvarId0 : Lean.MVarId) : Lean.MetaM Lean.MVarId := do
  let fpsrCand? ← mvarId0.withContext do
    let gTy := (← Lean.instantiateMVars (← mvarId0.getType)).cleanupAnnotations
    unless gTy.isAppOfArity ``AtomSep.Reaches 4 do return none
    let some (_, rbExpr) := AtomSep.InvFrameImpl.replaceFirstRegsOwnInSep? (gTy.getArg! 2) (gTy.getArg! 2) | return none
    let (f34, _) := AtomSep.SymExecImpl.extractMachineRegsFields rbExpr
    let fp := f34[33]!
    if !fp.hasMVar && !fp.cleanupAnnotations.isFVar then return some fp
    return none
  let some fpVal := fpsrCand? | return mvarId0
  let (gIntro, fid) ← mvarId0.withContext do
    let freshNm ← AtomSep.InvFrameImpl.freshUserName `fpsr_c
    let gDef ← mvarId0.define freshNm (Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 32)) fpVal
    let (fid, gIntro) ← gDef.intro1P
    Pure.pure (gIntro, fid)
  gIntro.withContext do
    let gTy := (← Lean.instantiateMVars (← gIntro.getType)).cleanupAnnotations
    let P := gTy.getArg! 2
    let some (_, oldRb) := AtomSep.InvFrameImpl.replaceFirstRegsOwnInSep? P P | return gIntro
    let (f34Init, sv32Init) := AtomSep.SymExecImpl.extractMachineRegsFields oldRb
    let rbNew := AtomSep.SymExecImpl.mkMachineRegsMk (f34Init.set! 33 (Lean.mkFVar fid))
      (AtomSep.SymExecImpl.mkSimdRegsMk sv32Init)
    let (PNew, _) := (AtomSep.InvFrameImpl.replaceFirstRegsOwnInSep? P rbNew).getD (P, oldRb)
    gIntro.replaceTargetDefEq (Lean.mkApp4 (Lean.mkConst ``AtomSep.Reaches) (gTy.getArg! 0) (gTy.getArg! 1) PNew (gTy.getArg! 3))

local syntax (name := fastBinomESyn) "fast_binom_steps_e" " to " num : tactic

@[local tactic fastBinomESyn]
private meta def elabFastBinomE : Lean.Elab.Tactic.Tactic
  | `(tactic| fast_binom_steps_e to $offStx:num) => Lean.Elab.Tactic.withMainContext do
    let stopOff := offStx.getNat
    let g0 ← Lean.Elab.Tactic.getMainGoal
    let gOut ← AtomSep.SymExecImpl.withStepperRecDepth <| AtomSep.SymExecImpl.withDeepSliceMode do
      let mut curGoal ← AtomSep.SymExecImpl.normGoalRegsInPlace g0 (etaBareFVar := false)
      let dCache ← IO.mkRef ({} : Lean.ExprMap Lean.Expr)
      let some c ← buildCachedFastNttE? curGoal
        | throwError "fast_binom_steps_e: missing cached FastNttAtomFacts"
      let (packedGoal, _) ← Ntt768Step.packBalGoalRest? curGoal
      curGoal := packedGoal
      let bv64Ty := AtomSep.SymExecImpl.bv64Type
      for _ in [0 : 32] do
        if (← atStopOffE curGoal stopOff) then break
        let (nextGoal, stepsDone, reachedStop) ← curGoal.withContext do
          let goalTy := (← Lean.instantiateMVars (← curGoal.getType)).cleanupAnnotations
          let (onExit, pc0, P0, post) := (goalTy.getArg! 0, goalTy.getArg! 1, goalTy.getArg! 2, goalTy.getArg! 3)
          let (mPcNext, mPNext) := (← Lean.Meta.mkFreshExprMVar bv64Ty, ← Lean.Meta.mkFreshExprMVar (Lean.mkConst ``AtomSep.SepProp))
          let midPost := Lean.Expr.lam `pc' bv64Ty (Lean.mkApp2 (Lean.mkConst ``AtomSep.sepConj)
            (Lean.mkApp (Lean.mkConst ``AtomSep.pure) (Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one]) bv64Ty (.bvar 0) mPcNext)) mPNext) .default
          let rawChunkTy := Lean.mkApp4 (Lean.mkConst ``AtomSep.Reaches) onExit pc0 P0 midPost
          let mChunk ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar rawChunkTy
          let mut subGoal := mChunk.mvarId!; let mut steps := 0; let mut hit := false
          while steps < 48 do
            if (← atStopOffE subGoal stopOff) then hit := true; break
            subGoal ← AutoFastNttStepper.stepDirectFast dCache subGoal c
            steps := steps + 1
            if steps % 8 == 0 then subGoal ← Encaps1NoiseR18hStep.foldGoalBinomNtt dCache subGoal
          subGoal ← Encaps1NoiseR18hStep.foldGoalBinomNtt dCache subGoal
          if (← atStopOffE subGoal stopOff) then hit := true
          let (pcEnd, PEnd) ← subGoal.withContext do
            let endTy := (← Lean.instantiateMVars (← subGoal.getType)).cleanupAnnotations
            let (pcE, pE) := (endTy.getArg! 1, endTy.getArg! 2)
            unless (← Lean.Meta.isDefEq mPcNext pcE) && (← Lean.Meta.isDefEq mPNext pE) do
              throwError "fast_binom_steps_e: chunk unify failed"
            subGoal.assign (Lean.mkApp3 (Lean.mkConst ``AtomSep.Reaches.refl) onExit pcE pE)
            Pure.pure (← Lean.instantiateMVars pcE, ← Lean.instantiateMVars pE)
          let chunkPrfRaw ← Lean.instantiateMVars mChunk
          let chunkPrf ← (rewriteBinomProofE chunkPrfRaw).run
          let chunkTy ← Lean.instantiateMVars rawChunkTy
          let mNext ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (Lean.mkApp4 (Lean.mkConst ``AtomSep.Reaches) onExit pcEnd PEnd post)
          let cutBody := Lean.mkAppN (Lean.mkConst ``AtomSep.Reaches.cut_at) #[onExit, pc0, pcEnd, P0, PEnd, post, .bvar 0, mNext]
          curGoal.assign (Lean.mkApp (Lean.Expr.lam `_hChunk chunkTy cutBody .default) chunkPrf)
          Pure.pure (← latchFpsrE mNext.mvarId!, steps, hit)
        curGoal ← Encaps1NoiseR18hStep.foldGoalBinomNtt dCache nextGoal
        if reachedStop || stepsDone < 48 then break
      curGoal ← Ntt768Step.unpackBalGoalRest? curGoal
      Pure.pure curGoal
    Lean.Elab.Tactic.replaceMainGoal [gOut]
  | _ => Lean.Elab.throwUnsupportedSyntax

private def e0Atom : CodeAtom := subAtom 8111 e0Bytes
private def e1Atom : CodeAtom := subAtom 8112 e1Bytes
private def e2Atom : CodeAtom := subAtom 8113 e2Bytes
private def e3Atom : CodeAtom := subAtom 8114 e3Bytes
set_option maxRecDepth 8192 in #derive_ntt_cached_e e0Atom
set_option maxRecDepth 8192 in #derive_ntt_cached_e e1Atom
set_option maxRecDepth 8192 in #derive_ntt_cached_e e2Atom
set_option maxRecDepth 8192 in #derive_ntt_cached_e e3Atom

private theorem sub_pc_enter_e (parent sub : CodeAtom) (pl : LinkPlacement) (off : BitVec 64) :
    pl.atomAddr parent.id + off = (shiftPl pl (pl.atomAddr parent.id + off)).atomAddr sub.id + 0#64 := by
  simp [shiftPl]

private theorem sub_pc_adv_e (parent sub : CodeAtom) (pl : LinkPlacement) (base delta res : BitVec 64)
    (h : base + delta = res) :
    (shiftPl pl (pl.atomAddr parent.id + base)).atomAddr sub.id + delta = pl.atomAddr parent.id + res := by
  rw [← h, ← BitVec.add_assoc]; rfl

private theorem cal_e0 (pl : LinkPlacement) : CodeAtomLoaded generateKeypairAtom pl ⊢ CodeAtomLoaded e0Atom (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x55e4#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8111) (start := 0x55e4) (len := 0x26c) (slice_eq_of_len_e e_all_slices.1) (by decide) (by decide) (by decide) (by rw [generateKeypairAtom_len]; omega) e_norel
private theorem cal_e1 (pl : LinkPlacement) : CodeAtomLoaded generateKeypairAtom pl ⊢ CodeAtomLoaded e1Atom (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x5850#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8112) (start := 0x5850) (len := 0x310) (slice_eq_of_len_e e_all_slices.2.1) (by decide) (by decide) (by decide) (by rw [generateKeypairAtom_len]; omega) e_norel
private theorem cal_e2 (pl : LinkPlacement) : CodeAtomLoaded generateKeypairAtom pl ⊢ CodeAtomLoaded e2Atom (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x5b60#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8113) (start := 0x5b60) (len := 0x380) (slice_eq_of_len_e e_all_slices.2.2.1) (by decide) (by decide) (by decide) (by rw [generateKeypairAtom_len]; omega) e_norel
private theorem cal_e3 (pl : LinkPlacement) : CodeAtomLoaded generateKeypairAtom pl ⊢ CodeAtomLoaded e3Atom (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x5ee0#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8114) (start := 0x5ee0) (len := 0x38c) (slice_eq_of_len_e e_all_slices.2.2.2.1) (by decide) (by decide) (by decide) (by rw [generateKeypairAtom_len]; omega) e_norel

attribute [local irreducible] bnAt vecBinomLayer7 vecStage8h

set_option maxHeartbeats 600000 in
set_option maxRecDepth 262144 in
/-- Combined `eHat` Layer 7 + Stages `8h` (`+0x55e4 .. +0x626c`). -/
theorem step_ntt8hE {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp zetaAddr outPtr : BitVec 64}
    {v s23 out0 : Fin 32 → BitVec 128} {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hinv : ELoopInv sp zetaAddr rb)
    (hout : (sp + 0x4410#64) + (rb.x17 <<< 9) = outPtr)
    (hcont : ∀ (s23' : Fin 32 → BitVec 128) (fpEnd : BitVec 32) (simdEnd : SimdRegs),
      simdEnd.v6 = 0x03020302030203020100010001000100#128 →
      simdEnd.v17 = dup8x16 0x0d01#16 →
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x626c#64)
        (CodeAtomLoaded generateKeypairAtom pl ∗
         regsOwn { rb with x17 := outPtr, x18 := 0#64, x9 := rb.x8, fpsr := fpEnd, simd := simdEnd } ∗
         cbdCstNtt sp ∗
         ptsTo (sp + 0x2730#64) .full (poly32Bytes v) ∗
         vecSlotsFrom sp .full s23' 0x600 0 23 ∗
         ptsTo outPtr .full (poly32Bytes (vecBinomAfter8 v)) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x55e4#64)
      (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb ∗
       cbdCstNtt sp ∗
       ptsTo (sp + 0x2730#64) .full (poly32Bytes v) ∗
       vecSlotsFrom sp .full s23 0x600 0 23 ∗
       ptsTo outPtr .full (poly32Bytes out0) ∗ Frame) post := by
  rw [show sp + 0x2730#64 = sp + BitVec.ofNat 64 0x2730 from rfl,
      ptsTo_poly32_eq_bnSlots sp 0x2730 v, ptsTo_poly32_out_eq_bnSlots outPtr out0]
  dsimp only [cbdCstNtt, vecSlotsFrom, bnSlotsFrom, Nat.reduceAdd, Nat.add_zero]
  simp only [AtomSep.sepConj_assoc, AtomSep.sepConj_emp]
  rcases hinv with ⟨hsp, hx29, hx3, hx4, hx5, hx6, hx7, hx10, hx11, hx12, hx13, hx14, hx15,
    hx16, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx30⟩
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pst, fpsr,
    ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
     v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩⟩
  dsimp only at hsp hx29 hx3 hx4 hx5 hx6 hx7 hx10 hx11 hx12 hx13 hx14 hx15 hx16 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx30 hout ⊢
  cases hsp.symm
  subst hx29 hx3 hx4 hx5 hx6 hx7 hx10 hx11 hx12 hx13 hx14 hx15 hx16 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx30
  apply with_sub_front (cal_e0 pl); conv => arg 2; rw [sub_pc_enter_e generateKeypairAtom e0Atom pl 0x55e4#64]
  fast_binom_steps_e to 0x26c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_e generateKeypairAtom e0Atom pl 0x55e4#64 0x26c#64 0x5850#64 rfl]
  apply with_sub_front (cal_e1 pl); conv => arg 2; rw [sub_pc_enter_e generateKeypairAtom e1Atom pl 0x5850#64]
  fast_binom_steps_e to 0x310
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_e generateKeypairAtom e1Atom pl 0x5850#64 0x310#64 0x5b60#64 rfl]
  rw [show (sp + 0x4000#64) + 0x410#64 = sp + 0x4410#64 by rw [BitVec.add_assoc]; rfl, hout]
  apply with_sub_front (cal_e2 pl); conv => arg 2; rw [sub_pc_enter_e generateKeypairAtom e2Atom pl 0x5b60#64]
  fast_binom_steps_e to 0x380
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_e generateKeypairAtom e2Atom pl 0x5b60#64 0x380#64 0x5ee0#64 rfl]
  apply with_sub_front (cal_e3 pl); conv => arg 2; rw [sub_pc_enter_e generateKeypairAtom e3Atom pl 0x5ee0#64]
  fast_binom_steps_e to 0x38c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_e generateKeypairAtom e3Atom pl 0x5ee0#64 0x38c#64 0x626c#64 rfl]
  apply bind_regs2; intro rb' hrb'
  refine Reaches.mono_pre (by sep_cancel; exact AtomSep.Entails.rfl : _ ⊢
    ptsTo (sp + 0x600#64) .full (leBytes128 _) ∗ ptsTo (sp + 0x610#64) .full (leBytes128 _) ∗
    ptsTo (sp + 0x620#64) .full (leBytes128 _) ∗ ptsTo (sp + 0x630#64) .full (leBytes128 _) ∗
    ptsTo (sp + 0x640#64) .full (leBytes128 _) ∗ ptsTo (sp + 0x650#64) .full (leBytes128 _) ∗
    ptsTo (sp + 0x660#64) .full (leBytes128 _) ∗ ptsTo (sp + 0x670#64) .full (leBytes128 _) ∗
    ptsTo (sp + 0x680#64) .full (leBytes128 _) ∗ ptsTo (sp + 0x690#64) .full (leBytes128 _) ∗
    ptsTo (sp + 0x6a0#64) .full (leBytes128 _) ∗ ptsTo (sp + 0x6b0#64) .full (leBytes128 _) ∗
    ptsTo (sp + 0x6c0#64) .full (leBytes128 _) ∗ ptsTo (sp + 0x6d0#64) .full (leBytes128 _) ∗
    ptsTo (sp + 0x6e0#64) .full (leBytes128 _) ∗ ptsTo (sp + 0x6f0#64) .full (leBytes128 _) ∗
    ptsTo (sp + 0x700#64) .full (leBytes128 _) ∗ ptsTo (sp + 0x710#64) .full (leBytes128 _) ∗
    ptsTo (sp + 0x720#64) .full (leBytes128 _) ∗ ptsTo (sp + 0x730#64) .full (leBytes128 _) ∗
    ptsTo (sp + 0x740#64) .full (leBytes128 _) ∗ ptsTo (sp + 0x750#64) .full (leBytes128 _) ∗
    ptsTo (sp + 0x760#64) .full (leBytes128 _) ∗ _) ?_
  refine pack_slots23_600 fun s23' => ?_
  have hc := hcont s23' rb'.fpsr rb'.simd (by rw [hrb']) (by rw [hrb'])
  subst hrb'
  dsimp only at hc
  rw [show sp + 0x2730#64 = sp + BitVec.ofNat 64 0x2730 from rfl,
      ptsTo_poly32_eq_bnSlots sp 0x2730 v, ptsTo_poly32_out_eq_bnSlots outPtr (vecBinomAfter8 v)] at hc
  dsimp only [cbdCstNtt, vecBinomAfter8, bnSlotsFrom, Nat.reduceAdd, Nat.add_zero] at hc
  simp only [AtomSep.sepConj_assoc, AtomSep.sepConj_emp] at hc
  exact Reaches.mono_pre (by invntt_frame) hc

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt8hE
