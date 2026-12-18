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
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvUnrolledSpec -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.AutoInvNttEngine
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvV0
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvSlice
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoInvNttEngine
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvV0

/-!
# Kyber-1024 `decapsulate` Decrypt `s^T u` Unrolled `InvNTT` (`len = 8..128 + Barrett`) (`Ntt1024InvV2`)

Proves the 823-instruction relocation-free unrolled `invert_ntt_montgomery` slice
(`kyberDecapsNeonAtom +0x2b20..+0x37fc`, `subAtom 4223..4225`) via
3-segment stage-folded symbolic execution for Round-3 Kyber-1024
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvV2

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Reaches MachineRegs regsOwn ptsToU128 ptsToUninit)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.MLKEM (Poly16 neonInvNttStage16 neonInvNttMontgomery16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len subAtom uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase (polyVecSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvUnrolledSpec (
  Vec32 vec32Slots polyVecSlots_eq_vec32Slots
  stage8Vec32 stage16Vec32 stage32Vec32 stage64Vec32 stage128Vec32 barrettVec32
  invUnrolledVec32 invUnrolledVec32_ofPoly_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoInvNttEngine (
  reaches_cps_subslice_inline reaches_bupd_body
)

/-- GPRs preserved across `kyberDecapsNeonAtom +0x1f98..+0x37fc`. -/
@[expose] def Dec1VUnrolledRegsPreserved (rb0 rb : MachineRegs) : Prop :=
  rb.x3 = rb0.x3 ∧ rb.x4 = rb0.x4 ∧ rb.x5 = rb0.x5 ∧ rb.x6 = rb0.x6 ∧ rb.x7 = rb0.x7 ∧
  rb.x10 = rb0.x10 ∧ rb.x11 = rb0.x11 ∧ rb.x12 = rb0.x12 ∧ rb.x13 = rb0.x13 ∧ rb.x14 = rb0.x14 ∧
  rb.x15 = rb0.x15 ∧ rb.x16 = rb0.x16 ∧ rb.x17 = rb0.x17 ∧ rb.x18 = rb0.x18 ∧ rb.x20 = rb0.x20 ∧
  rb.x21 = rb0.x21 ∧ rb.x22 = rb0.x22 ∧ rb.x23 = rb0.x23 ∧ rb.x24 = rb0.x24 ∧ rb.x25 = rb0.x25 ∧
  rb.x26 = rb0.x26 ∧ rb.x27 = rb0.x27 ∧ rb.x28 = rb0.x28 ∧ rb.x29 = rb0.x29 ∧ rb.x30 = rb0.x30 ∧
  rb.sp = rb0.sp

theorem Dec1VUnrolledRegsPreserved_refl (rb : MachineRegs) : Dec1VUnrolledRegsPreserved rb rb := by
  simp [Dec1VUnrolledRegsPreserved]

theorem Dec1VUnrolledRegsPreserved_trans {a b c : MachineRegs}
    (h1 : Dec1VUnrolledRegsPreserved a b) (h2 : Dec1VUnrolledRegsPreserved b c) : Dec1VUnrolledRegsPreserved a c := by
  simp only [Dec1VUnrolledRegsPreserved] at h1 h2 ⊢; simp only [h2, h1, and_self]

private inductive VerifyBsV2 where
  | err
  | ok (bs : List (BitVec 8))

private noncomputable def fastVerifyNoRelV2 :
    AtomSep.ObjLink.CodeWordTree → Nat → List (BitVec 8) → VerifyBsV2 :=
  @AtomSep.ObjLink.CodeWordTree.rec (fun _ => Nat → List (BitVec 8) → VerifyBsV2)
    (fun span bs => @Bool.rec (fun _ => VerifyBsV2) .err (.ok bs) (Nat.beq span 0))
    (fun w? span bs =>
      @Bool.rec (fun _ => VerifyBsV2) .err
        (@List.rec (BitVec 8) (fun _ => VerifyBsV2) .err
          (fun b0 bs1 _ => @List.rec (BitVec 8) (fun _ => VerifyBsV2) .err
            (fun b1 bs2 _ => @List.rec (BitVec 8) (fun _ => VerifyBsV2) .err
              (fun b2 bs3 _ => @List.rec (BitVec 8) (fun _ => VerifyBsV2) .err
                (fun b3 bs' _ =>
                  @Option.rec (BitVec 32) (fun _ => VerifyBsV2) .err
                    (fun w =>
                      @Bool.rec (fun _ => VerifyBsV2) .err (.ok bs')
                        (Nat.beq
                          (Nat.add b0.toFin.val
                            (Nat.mul 256 (Nat.add b1.toFin.val
                              (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val))))))
                          w.toFin.val))
                    w?) bs3) bs2) bs1) bs)
        (Nat.beq span 1))
    (fun w span bs =>
      @Bool.rec (fun _ => VerifyBsV2) .err
        (@List.rec (BitVec 8) (fun _ => VerifyBsV2) .err
          (fun b0 bs1 _ => @List.rec (BitVec 8) (fun _ => VerifyBsV2) .err
            (fun b1 bs2 _ => @List.rec (BitVec 8) (fun _ => VerifyBsV2) .err
              (fun b2 bs3 _ => @List.rec (BitVec 8) (fun _ => VerifyBsV2) .err
                (fun b3 bs' _ =>
                  @Bool.rec (fun _ => VerifyBsV2) .err (.ok bs')
                    (Nat.beq
                      (Nat.add b0.toFin.val
                        (Nat.mul 256 (Nat.add b1.toFin.val
                          (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val))))))
                      w.toFin.val)) bs3) bs2) bs1) bs)
        (Nat.beq span 1))
    (fun half _ _ ihl ihr span bs =>
      @Bool.rec (fun _ => VerifyBsV2) .err
        (@VerifyBsV2.rec (fun _ => VerifyBsV2) .err (fun bs1 => ihr (Nat.sub span half) bs1) (ihl half bs))
        (Nat.ble half span))

private theorem shift8_or_eq_add_v2 (a b : Nat) (hb : b < 256) :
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

private theorem fastWordEq_v2 (b0 b1 b2 b3 : BitVec 8) (w : BitVec 32) :
    Nat.beq
      (Nat.add b0.toFin.val (Nat.mul 256 (Nat.add b1.toFin.val
        (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val))))))
      w.toFin.val = ((b3 ++ b2 ++ b1 ++ b0) == w) := by
  have hval : (b3 ++ b2 ++ b1 ++ b0).toNat =
      b0.toFin.val + 256 * (b1.toFin.val + 256 * (b2.toFin.val + 256 * b3.toFin.val)) := by
    simp only [BitVec.toNat_append]
    rw [shift8_or_eq_add_v2 _ _ b2.isLt, shift8_or_eq_add_v2 _ _ b1.isLt, shift8_or_eq_add_v2 _ _ b0.isLt]
    change _ = b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)); omega
  change Nat.beq _ w.toNat = ((b3 ++ b2 ++ b1 ++ b0) == w)
  have hbeq : ((b3 ++ b2 ++ b1 ++ b0) == w) = Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat := by
    cases h : ((b3 ++ b2 ++ b1 ++ b0) == w)
    · symm; cases hb : Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat
      · rfl
      · have heq := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true hb); subst heq; simp at h
    · symm; rw [beq_iff_eq] at h; subst h; exact Nat.beq_refl _
  rw [hbeq, hval]; rfl

private theorem fastVerifyNoRelV2_sound :
    ∀ (t : AtomSep.ObjLink.CodeWordTree) (span off : Nat) (bs bs' : List (BitVec 8)),
      fastVerifyNoRelV2 t span bs = .ok bs' →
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
      change @Bool.rec (fun _ => VerifyBsV2) .err (.ok rest) (Nat.beq _ w.toFin.val) = .ok bs' at h
      rw [fastWordEq_v2] at h
      cases hq : ((b3 ++ b2 ++ b1 ++ b0) == w) <;> simp [hq] at h
      subst h
      unfold AtomSep.ObjLink.verifyCodeWordTreeFor AtomSep.ObjLink.dropRelocsLtFor AtomSep.ObjLink.noRelocAtHeadFor
      simp [hq]
  | .relocLeaf _, 0, _, _, _, h => by cases h
  | .relocLeaf _, _ + 2, _, _, _, h => by cases h
  | .relocLeaf w, 1, _, bs, bs', h => by
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩ <;> try (cases h)
    change @Bool.rec (fun _ => VerifyBsV2) .err (.ok rest) (Nat.beq _ w.toFin.val) = .ok bs' at h
    rw [fastWordEq_v2] at h
    cases hq : ((b3 ++ b2 ++ b1 ++ b0) == w) <;> simp [hq] at h
    subst h
    unfold AtomSep.ObjLink.verifyCodeWordTreeFor
    simp [hq]
  | .branch half l r, span, off, bs, bs', h => by
    change @Bool.rec (fun _ => VerifyBsV2) .err
      (@VerifyBsV2.rec (fun _ => VerifyBsV2) .err (fun bs1 => fastVerifyNoRelV2 r (Nat.sub span half) bs1)
        (fastVerifyNoRelV2 l half bs)) (Nat.ble half span) = .ok bs' at h
    cases hle : Nat.ble half span
    · rw [hle] at h; cases h
    · rw [hle] at h
      have hle' : half ≤ span := Nat.ble_eq.mp hle
      cases hl : fastVerifyNoRelV2 l half bs with
      | err => rw [hl] at h; cases h
      | ok bs1 =>
        rw [hl] at h
        unfold AtomSep.ObjLink.verifyCodeWordTreeFor
        simp only [hle', ↓reduceIte, fastVerifyNoRelV2_sound l half off bs bs1 hl]
        exact fastVerifyNoRelV2_sound r (span - half) (off + 4 * half) bs1 bs' h

private theorem fastVerifyNoRelV2Valid_sound
    (tree : AtomSep.ObjLink.CodeWordTree) (atom : AtomSep.ObjLink.CodeAtom) (nWords : Nat)
    (halign : (Nat.max atom.align 4 % 4 == 0) = true)
    (hnorel : atom.relocs = [])
    (h : (@VerifyBsV2.rec (fun _ => Bool) false (fun _ => true)
           (fastVerifyNoRelV2 tree nWords atom.bytes)) = true) :
    tree.Valid atom nWords = true := by
  unfold AtomSep.ObjLink.CodeWordTree.Valid AtomSep.ObjLink.CodeWordTree.ValidFor
  change ((Nat.max atom.align 4 % 4 == 0 &&
      AtomSep.ObjLink.relocsSortedFromFor AtomSep.ObjLink.arm64RelocArch 0 atom.relocs &&
      (AtomSep.ObjLink.verifyCodeWordTreeFor AtomSep.ObjLink.arm64RelocArch tree nWords 0
        atom.bytes atom.relocs).isSome) = true)
  cases hv : fastVerifyNoRelV2 tree nWords atom.bytes with
  | err => rw [hv] at h; cases h
  | ok bs' =>
    rw [hnorel, fastVerifyNoRelV2_sound tree nWords 0 atom.bytes bs' hv]
    simp_all [AtomSep.ObjLink.relocsSortedFromFor]

local elab "#derive_wtree_norel_v2" id:ident : command => do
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
  let okPrf := Lean.mkAppN (Lean.mkConst ``fastVerifyNoRelV2Valid_sound)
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

private theorem fast_slice_eq_v2 {subBs bigBs : List (BitVec 8)} {off len : Nat}
    (hlen : AtomSep.Process.fastLenBytes subBs = len := by rfl)
    (hm : (AtomSep.Process.fastMatchBytes subBs (AtomSep.Process.fastDropBytes off bigBs)).isSome = true := by rfl) :
    subBs = (bigBs.drop off).take len := by
  cases h : AtomSep.Process.fastMatchBytes subBs (AtomSep.Process.fastDropBytes off bigBs) with
  | none => simp [h] at hm
  | some rem =>
    have hdrop := AtomSep.Process.fastMatchBytes_sound subBs h
    rw [AtomSep.Process.fastDropBytes_eq_drop] at hdrop
    rw [AtomSep.Process.fastLenBytes_eq_length] at hlen
    rw [hdrop, ← hlen, List.take_left]

private def dec1VAllAtom : AtomSep.ObjLink.CodeAtom :=
  subAtom 4220 (lit_slice_bytes% kyberDecapsNeonAtom 0x1f98 0x1864)
private theorem dec1VAllAtom_len : dec1VAllAtom.bytes.length = 0x1864 := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl
private theorem dec1VAllAtom_norel : dec1VAllAtom.relocs = [] := rfl
private theorem dec1VAllAtom_align : Nat.max dec1VAllAtom.align 4 % 4 = 0 := rfl

#derive_wtree_norel_v2 dec1VAllAtom

private theorem dec1VAllAtom_sub_eq :
    dec1VAllAtom.bytes = (kyberDecapsNeonAtom.bytes.drop 0x1f98).take 0x1864 :=
  fast_slice_eq_v2 rfl rfl

set_option maxHeartbeats 1600000 in
/-- Full 1561-instruction unrolled `InvNTT` (`len = 8..128 + Barrett`) specification
    at `kyberDecapsNeonAtom +0x1f98..+0x37fc` on arbitrary `s0 : Vec32`. -/
theorem dec1VUnrolledVec32_spec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (s0 : Vec32) (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hsp : rb.sp.toNat % 16 = 0)
    (hnext : ∀ rb', Dec1VUnrolledRegsPreserved rb rb' →
      rb'.x0 = rb.sp + 0x38e0#64 →
      rb'.x1 = rb.sp + 0x6f50#64 →
      rb'.x2 = 0x200#64 →
      rb'.x19 = rb.sp + 0x38e0#64 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x37fc#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb' ∗
          vec32Slots (rb.sp + 0x6f50#64) .full (invUnrolledVec32 s0) ∗
          ptsToU128 (rb.sp + 0x90#64) .full rb.simd.v7 ∗ ptsToU128 (rb.sp + 0x990#64) .full (dup8x16 20159#16) ∗ uninitSlots rb.sp 0x9a0 16 4 ∗ ptsToU128 (rb.sp + 0x9e0#64) .full (dup8x16 3329#16) ∗ ptsToUninit (rb.sp + 0x9f0#64) 16 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x1f98#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗
        vec32Slots (rb.sp + 0x6f50#64) .full s0 ∗
        ptsToUninit (rb.sp + 0x90#64) 16 ∗ uninitSlots rb.sp 0x990 16 7 ∗ R) post := by
  generalize hs1 : stage8Vec32 s0 = s1
  generalize hs2 : stage16Vec32 s1 = s2
  generalize hs3 : stage32Vec32 s2 = s3
  generalize hs4 : stage64Vec32 s3 = s4
  generalize hs5 : stage128Vec32 s4 = s5
  generalize hs6 : barrettVec32 s5 = s6
  have hs6_eq : invUnrolledVec32 s0 = s6 := by
    dsimp only [invUnrolledVec32, Ntt1024InvUnrolledSpec.invUnrolledPartAVec32, Ntt1024InvUnrolledSpec.invUnrolledPartBVec32]; rw [hs1, hs2, hs3, hs4, hs5, hs6]
  dsimp only [vec32Slots, uninitSlots]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd, AtomSep.sepConj_emp]
  mlkem_inv_unpack_rb rb
  refine reaches_cps_subslice_inline kyberDecapsNeonAtom_bytes_len (sub := dec1VAllAtom)
    (start := 0x1f98) (len := 0x1864) (endOff := 0x37fc)
    rfl dec1VAllAtom_sub_eq (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (fun _plAll _hbackAll => ?_)
  mlkem_bal_mem
  sym_inv_fast dec1VAllAtom dec1VAllAtom_len dec1VAllAtom_norel dec1VAllAtom_align hsp to 0x410
  mlkem_gen_dead [x0, x1, x2, x19, v7, v10, v12, v14, v30, v31]
  simp_inv_auto
  mlkem_clear_inv_lets
  sym_inv_fast dec1VAllAtom dec1VAllAtom_len dec1VAllAtom_norel dec1VAllAtom_align hsp to 0x7ec
  mlkem_gen_dead [x0, x1, x2, x19, v5, v9, v11, v12, v14, v27, v31]
  simp_inv_auto
  sym_inv_fast dec1VAllAtom dec1VAllAtom_len dec1VAllAtom_norel dec1VAllAtom_align hsp to 0xb88
  mlkem_gen_dead [v1, v8, v10, v13, v14, v26, v30]
  simp_inv_auto
  sym_inv_fast dec1VAllAtom dec1VAllAtom_len dec1VAllAtom_norel dec1VAllAtom_align hsp to 0x1024
  mlkem_gen_dead [v4, v5, v8, v9, v10, v11, v12, v13, v14, v17, v20, v28]
  simp_inv_auto
  mlkem_clear_inv_lets
  sym_inv_fast dec1VAllAtom dec1VAllAtom_len dec1VAllAtom_norel dec1VAllAtom_align hsp to 0x1430
  mlkem_gen_dead [v5, v8, v9, v10, v11, v12, v13, v14, v26, v27, v28]
  simp_inv_auto
  mlkem_clear_inv_lets
  sym_inv_fast dec1VAllAtom dec1VAllAtom_len dec1VAllAtom_norel dec1VAllAtom_align hsp to 0x1864
  mlkem_gen_dead [x8, x9, allV]
  simp_inv_auto
  mlkem_clear_inv_lets
  mlkem_exit_cps _hbackAll _plAll
  refine reaches_bupd_body ?_ (hnext _ (by simp [Dec1VUnrolledRegsPreserved]) rfl rfl rfl rfl)
  rw [hs6_eq]
  dsimp only [vec32Slots, uninitSlots]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd, AtomSep.sepConj_emp]
  mlkem_bupd_perm

/-- `Poly16` bridge for `kyberDecapsNeonAtom +0x1f98..+0x37fc` taking the
    `len = 2, 4` output polynomial and producing `neonInvNttMontgomery16 dot`. -/
theorem dec1VUnrolled_spec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dot : Poly16) (hdot : dot.size = 256)
    (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hsp : rb.sp.toNat % 16 = 0)
    (hnext : ∀ rb', Dec1VUnrolledRegsPreserved rb rb' →
      rb'.x0 = rb.sp + 0x38e0#64 →
      rb'.x1 = rb.sp + 0x6f50#64 →
      rb'.x2 = 0x200#64 →
      rb'.x19 = rb.sp + 0x38e0#64 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x37fc#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb' ∗
          polyVecSlots (rb.sp + 0x6f50#64) .full (neonInvNttMontgomery16 dot) ∗
          ptsToU128 (rb.sp + 0x90#64) .full rb.simd.v7 ∗ ptsToU128 (rb.sp + 0x990#64) .full (dup8x16 20159#16) ∗ uninitSlots rb.sp 0x9a0 16 4 ∗ ptsToU128 (rb.sp + 0x9e0#64) .full (dup8x16 3329#16) ∗ ptsToUninit (rb.sp + 0x9f0#64) 16 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x1f98#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗
        polyVecSlots (rb.sp + 0x6f50#64) .full
          (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1 ∗
        ptsToUninit (rb.sp + 0x90#64) 16 ∗ uninitSlots rb.sp 0x990 16 7 ∗ R) post := by
  rw [polyVecSlots_eq_vec32Slots (rb.sp + 0x6f50#64) .full]
  refine dec1VUnrolledVec32_spec onExit pl (Vec32.ofPoly (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1) rb R post hsp
    (fun rb' hpres hx6_0 hx6_1 hx6_2 hx6_19  => ?_)
  rw [invUnrolledVec32_ofPoly_eq hdot, ← polyVecSlots_eq_vec32Slots (rb.sp + 0x6f50#64) .full]
  exact hnext rb' hpres hx6_0 hx6_1 hx6_2 hx6_19

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvV2
