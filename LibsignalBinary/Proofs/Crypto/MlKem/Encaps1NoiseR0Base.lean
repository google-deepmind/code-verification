/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
meta import Lean
meta import ProofLib

/-!
# Phase 2 `rHat` Sub-Atom Infrastructure & Framing Helpers (`Encaps1NoiseR0Base`)

Relocation-preserving `CodeAtom` sub-slicing (`subAtomRel`, `codeAtomLoaded_subslice`), `.rodata`
placement congruence (`roData_shiftPlSub`, `cbdRo_shiftPlSub`), outer-loop register invariant
`p2OuterRegs`, and stack/framing combinators for `encapsulate1SerializedAtom` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 200000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR0Base

open Arm64 (leBytes64 leBytes128 word32OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open Carbon (
  MachineRegs SepProp Dfrac Entails Reaches
  ptsTo ptsToUninit ptsTo_append ptsToUninit_add ptsTo_uninit_of_full bupd_frame_r
)
open Carbon.ObjLink (
  AtomId TargetRef RelocSite CodeAtom ObjDataAtom LinkPlacement
  CodeAtomLoaded RODataAtomLoaded relocSiteAt
)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (
  encapsulate1SerializedAtom zetaAtom Encaps1LoadedCtx Encaps1CbdRoCtxA Encaps1CbdRoCtxB
  ctx_ser ctx_cbdRoA ctx_cbdRoB dup_ctx_roData
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (keccakSlicePairBytes)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)

/-! ## 1. Outer-Loop Register Invariant & Framing Helpers -/

/-- Live-in register state at the `rHat` outer loop header `+0x3638` for iteration `i ∈ {0, 1, 2}`. -/
@[expose] def p2OuterRegs (rb : MachineRegs) (pl : LinkPlacement)
    (sp : BitVec 64) (i : Nat) : MachineRegs :=
  { rb with
    sp := sp, x1 := (sp + 0x8b0#64) + BitVec.ofNat 64 (128 * i)
    x3 := 0xfbb2#64, x4 := 0xf9be#64, x5 := 0x53be#64, x6 := 0x997e#64, x7 := 0xfd57#64
    x8 := (sp + 0x30d0#64) + BitVec.ofNat 64 (512 * i), x10 := 0x19b#64, x11 := 0x229b#64
    x12 := 0x6833#64, x13 := 0xf9dd#64, x14 := 0xc0dd#64, x15 := 0xf301#64, x16 := 0x4ebf#64
    x17 := BitVec.ofNat 64 i, x19 := 0x47fa#64, x20 := sp + 0x10d0#64, x21 := 0x9257#64
    x22 := 0x3f9#64, x23 := 0x5ef9#64, x24 := 0x2dc#64, x25 := 0xd6dc#64
    x26 := pl.atomAddr zetaAtom.id, x27 := 0x260#64, x28 := 0x2260#64
    x29 := sp + 0x4240#64, x30 := 0xf9fa#64 }

theorem leBytes128_pair_32 {bs : List (BitVec 8)} (hbs : bs.length = 32) :
    leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) = bs := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
      Carbon.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
      show (bs.drop 16).take 16 = bs.drop 16 by apply List.take_of_length_le; simp [hbs],
      List.take_append_drop]

theorem coins_pair_sp (sp : BitVec 64) (off : Nat) (dq : Dfrac)
    {coins : List (BitVec 8)} (hcoins : coins.length = 32) :
    ptsTo (sp + BitVec.ofNat 64 off) dq coins =
      (ptsTo (sp + BitVec.ofNat 64 off) dq (leBytes128 (word128OfBytesLE coins 0)) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 16)) dq (leBytes128 (word128OfBytesLE coins 16))) := by
  conv => lhs; rw [← leBytes128_pair_32 hcoins, ptsTo_append (by simp)]
  simp only [Carbon.length_leBytes128, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem coins_msg33_sp (sp : BitVec 64) (off : Nat) {coins : List (BitVec 8)}
    (b : BitVec 8) (hcoins : coins.length = 32) :
    (ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes128 (word128OfBytesLE coins 0)) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 16)) .full (leBytes128 (word128OfBytesLE coins 16)) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 32)) .full [b]) =
    ptsTo (sp + BitVec.ofNat 64 off) .full (coins ++ [b]) := by
  conv => rhs; rw [ptsTo_append (by simp [hcoins])]
  rw [hcoins, BitVec.add_assoc, ← BitVec.ofNat_add, coins_pair_sp sp off .full hcoins]
  sep_perm

theorem slicePair_sp (sp : BitVec 64) (off : Nat) (p0 p1 : BitVec 64)
    {coins : List (BitVec 8)} (hcoins : coins.length = 32) :
    (ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes64 p0) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 8)) .full (leBytes64 33#64) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 16)) .full (leBytes64 p1) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 24)) .full (leBytes64 33#64)) =
    ptsTo (sp + BitVec.ofNat 64 off) .full
      (keccakSlicePairBytes p0 (coins.length + 1) p1 (coins.length + 1)) := by
  rw [hcoins]; unfold keccakSlicePairBytes
  have h64_len : ∀ x : BitVec 64, (leBytes64 x).length = 8 := fun _ => Carbon.length_leBytes64 _
  rw [ptsTo_append (by simp [h64_len]), ptsTo_append (by simp [h64_len]),
      ptsTo_append (by simp [h64_len])]
  simp only [List.length_append, h64_len, BitVec.add_assoc, ← BitVec.ofNat_add]
  sep_perm

theorem oct_128_bytes {bs : List (BitVec 8)} (hbs : bs.length = 128) :
    leBytes128 (word128OfBytesLE bs 0) ++ (leBytes128 (word128OfBytesLE bs 16) ++
    (leBytes128 (word128OfBytesLE bs 32) ++ (leBytes128 (word128OfBytesLE bs 48) ++
    (leBytes128 (word128OfBytesLE bs 64) ++ (leBytes128 (word128OfBytesLE bs 80) ++
    (leBytes128 (word128OfBytesLE bs 96) ++ leBytes128 (word128OfBytesLE bs 112))))))) = bs := by
  repeat rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega)]
  apply List.ext_getElem
  · simp [hbs]
  · intro idx h1 h2
    simp only [List.getElem_append, List.length_append, List.length_take, List.length_drop,
      hbs] at h1 ⊢
    split_ifs <;> simp [List.getElem_take, List.getElem_drop] <;> congr 1 <;> omega

theorem oct_128_ptsTo (sp : BitVec 64) (off : Nat) (dq : Dfrac) {bs : List (BitVec 8)}
    (hbs : bs.length = 128) :
    ptsTo (sp + BitVec.ofNat 64 off) dq bs =
      (ptsTo (sp + BitVec.ofNat 64 off) dq (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 16)) dq (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 32)) dq (leBytes128 (word128OfBytesLE bs 32)) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 48)) dq (leBytes128 (word128OfBytesLE bs 48)) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 64)) dq (leBytes128 (word128OfBytesLE bs 64)) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 80)) dq (leBytes128 (word128OfBytesLE bs 80)) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 96)) dq (leBytes128 (word128OfBytesLE bs 96)) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 112)) dq (leBytes128 (word128OfBytesLE bs 112))) := by
  conv => lhs; rw [← oct_128_bytes hbs]
  repeat rw [ptsTo_append (by simp)]
  simp only [Carbon.length_leBytes128, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem forget_ptsTo_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {addr : BitVec 64} {bs : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc (ptsToUninit addr bs.length ∗ R) post)
    (hp : P ⊢ ptsTo addr .full bs ∗ R := by sep_cancel; exact Entails.refl _) :
    Reaches onExit pc P post :=
  Reaches.bupd_left
    (hp.trans (Entails.trans (Carbon.sepConj_mono_left _ (ptsTo_uninit_of_full addr bs))
      (bupd_frame_r _ _))) hcont

theorem rw_sep_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P A B R : SepProp} {post : BitVec 64 → SepProp}
    (heq : A = B) (hcont : Reaches onExit pc (B ∗ R) post)
    (hp : P ⊢ A ∗ R := by sep_cancel; exact Entails.refl _) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (hp.trans (by rw [heq]; exact Entails.refl _)) hcont

theorem sp_uninit_split (sp : BitVec 64) (m n k : Nat) (hnk : n + k ≤ 2 ^ 64 := by decide) :
    ptsToUninit (sp + BitVec.ofNat 64 m) (n + k) =
      (ptsToUninit (sp + BitVec.ofNat 64 m) n ∗ ptsToUninit (sp + BitVec.ofNat 64 (m + n)) k) := by
  rw [ptsToUninit_add hnk, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem enter_subAtom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (idx start len : Nat) (bs : List (BitVec 8)) {R : SepProp} {post : BitVec 64 → SepProp}
    (hsub : Reaches onExit
      ((shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start)).atomAddr
        (subAtom idx bs).id)
      (CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start)) ∗
        Encaps1LoadedCtx pl ∗ R) post)
    (hbs : bs = (encapsulate1SerializedAtom.bytes.drop start).take len := by rfl)
    (hlen4 : len % 4 = 0 := by decide) (hstart4 : start % 4 = 0 := by decide)
    (hbnd : start + len ≤ encapsulate1SerializedAtom.bytes.length := by decide)
    (hrel : encapsulate1SerializedAtom.relocs.all
      (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true := by decide) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start)
      (Encaps1LoadedCtx pl ∗ R) post := by
  have hcode := (ctx_ser pl).trans
    (codeAtomLoaded_subslice_noRelocs (idx := idx) hbs hlen4 hstart4 (by decide) hbnd hrel)
  exact Reaches.mono_pre
    (Entails.trans (Carbon.sepConj_mono_left _ (dup_ctx_roData hcode)) (by sep_perm)) hsub

theorem exit_subAtom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (idx start len endOff : Nat) (bs : List (BitVec 8)) {R : SepProp} {post : BitVec 64 → SepProp}
    (hend : start + len = endOff := by rfl)
    (hcont : Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 endOff)
      R post) :
    Reaches onExit
      ((shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start)).atomAddr
        (subAtom idx bs).id + BitVec.ofNat 64 len)
      (CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start)) ∗ R)
      post := by
  have hpc : (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start)).atomAddr
      (subAtom idx bs).id + BitVec.ofNat 64 len =
      pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 endOff := by
    change (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start) +
      BitVec.ofNat 64 len = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hend]
  rw [hpc]; exact Reaches.mono_pre (Carbon.sepConj_elim_right _ _) hcont

/-! ## 2. Relocation-Preserving Sub-Atom Slicing (`subAtomRel`, `codeAtomLoaded_subslice`) -/

@[expose] def subRelId (idx : Nat) : AtomId := { unit := "mlkem_p2_rel", idx := idx }

@[expose] def subAtomRel (idx : Nat) (bs : List (BitVec 8)) (rels : List RelocSite) : CodeAtom :=
  { id := subRelId idx, align := 4, bytes := bs, relocs := rels }

@[expose] def shiftPlSub (pl : LinkPlacement) (subId parentId : AtomId) (start : Nat) :
    LinkPlacement :=
  { pl with
    atomAddr := fun id =>
      if id == subId then pl.atomAddr parentId + BitVec.ofNat 64 start else pl.atomAddr id
    veneerAt := fun id off =>
      if id == subId then pl.veneerAt parentId (start + off) else pl.veneerAt id off }

@[expose] def shiftRelocs (rels : List RelocSite) (start len : Nat) : List RelocSite :=
  (rels.filter (fun r => decide (start ≤ r.offset ∧ r.offset < start + len))).map
    (fun r => { r with offset := r.offset - start })

@[expose] def targetNotId (subId : AtomId) : TargetRef → Bool
  | .atom id _ => id != subId
  | .sym _ _ => true

open Lean Meta in
elab "slice_atom_relocs%" ppSpace atomId:ident ppSpace startStx:num ppSpace lenStx:num : term => do
  let start := startStx.getNat; let len := lenStx.getNat
  let nm ← resolveGlobalConstNoOverload atomId
  let some val := (← getConstInfo nm).value? | throwError "slice_atom_relocs%: `{nm}` has no value"
  let mut cur := val.getArg! 4; let mut kept : Array Expr := #[]
  while true do
    unless cur.isAppOfArity ``List.cons 3 do cur ← whnf cur
    if cur.isAppOfArity ``List.cons 3 then
      let rExpr ← whnf (cur.getArg! 1)
      unless rExpr.isAppOfArity ``RelocSite.mk 4 do throwError "expected RelocSite.mk"
      let some off ← Carbon.SymExecImpl.evalClosedNat? (rExpr.getArg! 0) | throwError "non-const off"
      if start ≤ off && off < start + len then
        kept := kept.push (mkApp4 (mkConst ``RelocSite.mk)
          (mkNatLit (off - start)) (rExpr.getArg! 1) (rExpr.getArg! 2) (rExpr.getArg! 3))
      cur := cur.getArg! 2
    else break
  let relTy := mkConst ``RelocSite
  let mut res := mkApp (mkConst ``List.nil [0]) relTy
  let consFn := mkApp (mkConst ``List.cons [0]) relTy
  for idx in [0 : kept.size] do res := mkApp2 consFn kept[kept.size - 1 - idx]! res
  return res

private theorem word32_drop_eq (xs : List (BitVec 8)) (a b : Nat) :
    word32OfBytesLE (xs.drop a) b = word32OfBytesLE xs (a + b) := by
  unfold word32OfBytesLE; simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_assoc]

private theorem word32_slice_eq (block : List (BitVec 8)) (off len sub : Nat) (hbnd : sub + 4 ≤ len) :
    word32OfBytesLE ((block.drop off).take len) sub = word32OfBytesLE block (off + sub) := by
  have htk (k : Nat) (hk : k < len) : ((block.drop off).take len).getD k 0#8 =
      (block.drop off).getD k 0#8 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk]
  unfold word32OfBytesLE
  rw [htk _ (by omega), htk _ (by omega), htk _ (by omega), htk _ (by omega)]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_assoc]

private theorem find?_map_shift (xs : List RelocSite) (start subOff : Nat) :
    (xs.map (fun r => { r with offset := r.offset - start })).find? (fun r => r.offset == subOff) =
      (xs.find? (fun r => (r.offset - start) == subOff)).map
        (fun r => { r with offset := r.offset - start }) := by
  induction xs with
  | nil => rfl
  | cons r _ ih =>
    simp only [List.map_cons, List.find?_cons]; cases (r.offset - start == subOff) <;> simp [ih]

private theorem find?_filter_shift (rels : List RelocSite) (start len subOff : Nat) (hlt : subOff < len) :
    (rels.filter (fun r => decide (start ≤ r.offset ∧ r.offset < start + len))).find?
        (fun r => (r.offset - start) == subOff) =
      rels.find? (fun r => r.offset == start + subOff) := by
  induction rels with
  | nil => rfl
  | cons r _ ih =>
    simp only [List.filter_cons, List.find?_cons]
    by_cases hin : start ≤ r.offset ∧ r.offset < start + len
    · have hd : decide (start ≤ r.offset ∧ r.offset < start + len) = true := decide_eq_true hin
      have hbeq : ((r.offset - start == subOff) = (r.offset == start + subOff)) := by
        cases h1 : (r.offset == start + subOff) <;> simp_all [beq_iff_eq]; omega
      simp only [hd, ↓reduceIte, List.find?_cons, hbeq]
      cases (r.offset == start + subOff) <;> simp only [ih]
    · have hd : decide (start ≤ r.offset ∧ r.offset < start + len) = false := decide_eq_false hin
      have hneq : (r.offset == start + subOff) = false := by rw [beq_eq_false_iff_ne]; omega
      simp only [hd, Bool.false_eq_true, ↓reduceIte, hneq]; exact ih

private theorem relocSiteAt_shiftRelocs (rels : List RelocSite) {start len subOff : Nat}
    (hlt : subOff < len) :
    relocSiteAt (shiftRelocs rels start len) subOff =
      (relocSiteAt rels (start + subOff)).map (fun r => { r with offset := r.offset - start }) := by
  unfold relocSiteAt shiftRelocs; rw [find?_map_shift, find?_filter_shift rels start len subOff hlt]

private theorem shiftPlSub_target_eq (pl : LinkPlacement) (subId parentId : AtomId) (start : Nat)
    {t : TargetRef} (ht : targetNotId subId t = true) (addend : Int) :
    (shiftPlSub pl subId parentId start).targetBase t = pl.targetBase t ∧
    (shiftPlSub pl subId parentId start).resolveTarget t addend = pl.resolveTarget t addend ∧
    (shiftPlSub pl subId parentId start).isUndefWeakTarget t = pl.isUndefWeakTarget t ∧
    (shiftPlSub pl subId parentId start).gotSlot t = pl.gotSlot t := by
  cases t with
  | atom id _ =>
    simp only [targetNotId, bne_iff_ne] at ht
    simp [shiftPlSub, LinkPlacement.targetBase, LinkPlacement.resolveTarget,
      LinkPlacement.isUndefWeakTarget, ht]
  | sym _ _ =>
    simp [shiftPlSub, LinkPlacement.targetBase, LinkPlacement.resolveTarget,
      LinkPlacement.isUndefWeakTarget]

private theorem singleRelocWord_shift {atom : CodeAtom} {pl : LinkPlacement}
    {subId : AtomId} {start subOff : Nat} {w0 wElf : BitVec 32} {r : RelocSite}
    (ht : targetNotId subId r.target = true) :
    Carbon.ObjLink.singleRelocRealizesWord subId (shiftPlSub pl subId atom.id start)
        ((pl.atomAddr atom.id + BitVec.ofNat 64 start) + BitVec.ofNat 64 subOff)
        subOff w0 wElf { r with offset := r.offset - start } =
      Carbon.ObjLink.singleRelocRealizesWord atom.id pl
        (pl.atomAddr atom.id + BitVec.ofNat 64 (start + subOff)) (start + subOff) w0 wElf r := by
  obtain ⟨_, hres, hweak, hgot⟩ := shiftPlSub_target_eq pl subId atom.id start ht r.addend
  have hpc : (pl.atomAddr atom.id + BitVec.ofNat 64 start) + BitVec.ofNat 64 subOff =
      pl.atomAddr atom.id + BitVec.ofNat 64 (start + subOff) := by rw [BitVec.add_assoc, BitVec.ofNat_add]
  have hven : (shiftPlSub pl subId atom.id start).veneerAt subId subOff =
      pl.veneerAt atom.id (start + subOff) := by simp [shiftPlSub]
  unfold Carbon.ObjLink.singleRelocRealizesWord; simp only [hpc, hres, hweak, hgot, hven]

private theorem relaxableAdrpAdd_shift {atom : CodeAtom} {idx start len subOff : Nat}
    {bs : List (BitVec 8)} {rels : List RelocSite}
    (hbs : bs = (atom.bytes.drop start).take len) (hrels : rels = shiftRelocs atom.relocs start len)
    (hbnd : subOff + 8 ≤ len) :
    Carbon.ObjLink.relaxableAdrpAddAt (subAtomRel idx bs rels) subOff =
      (Carbon.ObjLink.relaxableAdrpAddAt atom (start + subOff)).map
        (fun p => (p.1, { p.2 with offset := p.2.offset - start })) := by
  unfold Carbon.ObjLink.relaxableAdrpAddAt
  dsimp only [subAtomRel]
  rw [hrels, relocSiteAt_shiftRelocs _ (by omega), relocSiteAt_shiftRelocs _ (by omega)]
  cases hr1 : relocSiteAt atom.relocs (start + subOff) with
  | none => rfl
  | some r1 =>
    simp only [Option.map_some]
    by_cases hk1 : r1.kind != .adrpHi21
    · simp [hk1]
    · simp only [hk1]
      have hadd : start + (subOff + 4) = start + subOff + 4 := by omega
      rw [hadd]
      cases hr2 : relocSiteAt atom.relocs (start + subOff + 4) with
      | none => rfl
      | some _ =>
        have hw0 : word32OfBytesLE bs subOff = word32OfBytesLE atom.bytes (start + subOff) := by
          rw [hbs]; exact word32_slice_eq atom.bytes start len subOff (by omega)
        have hw1 : word32OfBytesLE bs (subOff + 4) =
            word32OfBytesLE atom.bytes (start + subOff + 4) := by
          rw [hbs, ← hadd]; exact word32_slice_eq atom.bytes start len (subOff + 4) (by omega)
        dsimp only; simp only [Option.map_some, hw0, hw1]; split_ifs <;> rfl

private theorem relaxableGotPair_shift {atom : CodeAtom} {idx start len subOff : Nat}
    {bs : List (BitVec 8)} {rels : List RelocSite}
    (hbs : bs = (atom.bytes.drop start).take len) (hrels : rels = shiftRelocs atom.relocs start len)
    (hbnd : subOff + 8 ≤ len) :
    Carbon.ObjLink.relaxableGotPairAt (subAtomRel idx bs rels) subOff =
      (Carbon.ObjLink.relaxableGotPairAt atom (start + subOff)).map
        (fun p => (p.1, { p.2 with offset := p.2.offset - start })) := by
  unfold Carbon.ObjLink.relaxableGotPairAt
  dsimp only [subAtomRel]
  rw [hrels, relocSiteAt_shiftRelocs _ (by omega), relocSiteAt_shiftRelocs _ (by omega)]
  cases hr1 : relocSiteAt atom.relocs (start + subOff) with
  | none => rfl
  | some r1 =>
    simp only [Option.map_some]
    by_cases hk1 : r1.kind != .adrGotPage || r1.addend != 0
    · simp [hk1]
    · simp only [hk1, Bool.false_eq_true, ↓reduceIte]
      have hadd : start + (subOff + 4) = start + subOff + 4 := by omega
      rw [hadd]
      cases hr2 : relocSiteAt atom.relocs (start + subOff + 4) with
      | none => rfl
      | some _ =>
        have hw0 : word32OfBytesLE bs subOff = word32OfBytesLE atom.bytes (start + subOff) := by
          rw [hbs]; exact word32_slice_eq atom.bytes start len subOff (by omega)
        have hw1 : word32OfBytesLE bs (subOff + 4) =
            word32OfBytesLE atom.bytes (start + subOff + 4) := by
          rw [hbs, ← hadd]; exact word32_slice_eq atom.bytes start len (subOff + 4) (by omega)
        dsimp only; simp only [Option.map_some, hw0, hw1]; split_ifs <;> rfl

private theorem relaxableTlsIePair_shift {atom : CodeAtom} {idx start len subOff : Nat}
    {bs : List (BitVec 8)} {rels : List RelocSite}
    (hbs : bs = (atom.bytes.drop start).take len) (hrels : rels = shiftRelocs atom.relocs start len)
    (hbnd : subOff + 8 ≤ len) :
    Carbon.ObjLink.relaxableTlsIePairAt (subAtomRel idx bs rels) subOff =
      (Carbon.ObjLink.relaxableTlsIePairAt atom (start + subOff)).map
        (fun p => (p.1, { p.2 with offset := p.2.offset - start })) := by
  unfold Carbon.ObjLink.relaxableTlsIePairAt
  dsimp only [subAtomRel]
  rw [hrels, relocSiteAt_shiftRelocs _ (by omega), relocSiteAt_shiftRelocs _ (by omega)]
  cases hr1 : relocSiteAt atom.relocs (start + subOff) with
  | none => rfl
  | some r1 =>
    simp only [Option.map_some]
    by_cases hk1 : r1.kind != .tlsieAdrGottprelPage21 || r1.addend != 0
    · simp [hk1]
    · simp only [hk1, Bool.false_eq_true, ↓reduceIte]
      have hadd : start + (subOff + 4) = start + subOff + 4 := by omega
      rw [hadd]
      cases hr2 : relocSiteAt atom.relocs (start + subOff + 4) with
      | none => rfl
      | some _ =>
        have hw0 : word32OfBytesLE bs subOff = word32OfBytesLE atom.bytes (start + subOff) := by
          rw [hbs]; exact word32_slice_eq atom.bytes start len subOff (by omega)
        have hw1 : word32OfBytesLE bs (subOff + 4) =
            word32OfBytesLE atom.bytes (start + subOff + 4) := by
          rw [hbs, ← hadd]; exact word32_slice_eq atom.bytes start len (subOff + 4) (by omega)
        dsimp only; simp only [Option.map_some, hw0, hw1]; split_ifs <;> rfl

private theorem relaxableTlsIePairAt_relocs {atom : CodeAtom} {off : Nat}
    {rd : BitVec 32} {r1 : RelocSite}
    (ht : Carbon.ObjLink.relaxableTlsIePairAt atom off = some (rd, r1)) :
    relocSiteAt atom.relocs off = some r1 ∧
    r1.kind = .tlsieAdrGottprelPage21 ∧ r1.addend = 0 ∧
    ∃ r2, relocSiteAt atom.relocs (off + 4) = some r2 ∧
      r2.kind = .tlsieLd64GottprelLo12Nc ∧ r2.target = r1.target ∧ r2.addend = 0 := by
  unfold Carbon.ObjLink.relaxableTlsIePairAt at ht
  cases hr1 : relocSiteAt atom.relocs off with
  | none => simp [hr1] at ht
  | some r1' =>
    simp only [hr1] at ht
    by_cases hk1 : r1'.kind != .tlsieAdrGottprelPage21 || r1'.addend != 0
    · simp [hk1] at ht
    · simp only [hk1, Bool.false_eq_true, ↓reduceIte] at ht
      cases hr2 : relocSiteAt atom.relocs (off + 4) with
      | none => simp [hr2] at ht
      | some r2 =>
        simp only [hr2] at ht
        split_ifs at ht with hcond
        injection ht with hp; injection hp with _ hreq; subst hreq
        simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_ne_iff] at hk1
        simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hcond
        rcases hcond with ⟨hk2, htg, ha2, _⟩
        exact ⟨rfl, hk1.1, hk1.2, r2, rfl, hk2, htg.symm, ha2⟩

private theorem realizesWords_drop_prefix {atom : CodeAtom} {pl : LinkPlacement}
    {base : BitVec 64} {m : Nat} (hm : 1 ≤ m) :
    ∀ (d cur : Nat) (restA restS : List (BitVec 8)),
      (0 < d → Carbon.ObjLink.relaxableAdrpAddAt atom (cur + 4 * (d - 1)) = none ∧
        Carbon.ObjLink.relaxableGotPairAt atom (cur + 4 * (d - 1)) = none) →
      Carbon.ObjLink.codeAtomRealizesWords atom pl base (d + m) cur restA restS = true →
      Carbon.ObjLink.codeAtomRealizesWords atom pl base m (cur + 4 * d)
        (restA.drop (4 * d)) (restS.drop (4 * d)) = true
  | 0, _, _, _, _, h => by simpa using h
  | 1, cur, restA, restS, hpre, h => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨ha, hg⟩ := hpre (by omega)
    simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero] at ha hg
    have heq : 1 + (m' + 1) = m' + 2 := by omega
    rw [heq] at h; unfold Carbon.ObjLink.codeAtomRealizesWords at h
    cases ht : Carbon.ObjLink.relaxableTlsIePairAt atom cur with
    | none =>
      simp only [ha, hg, ht, Bool.and_eq_true] at h; simpa using h.2
    | some p =>
      rcases p with ⟨rd, r1⟩
      obtain ⟨_, _, _, r2, hr2, hk2, htg2, ha2⟩ := relaxableTlsIePairAt_relocs ht
      simp only [ha, hg, ht, Bool.and_eq_true] at h
      have hs2 : Carbon.ObjLink.singleRelocRealizesWord atom.id pl
          (base + BitVec.ofNat 64 (cur + 4)) (cur + 4)
          (word32OfBytesLE (restA.drop 4) 0) (word32OfBytesLE (restS.drop 4) 0) r2 = true := by
        have hres2 : pl.resolveTarget r1.target r2.addend = pl.targetBase r1.target := by
          simp [Carbon.ObjLink.LinkPlacement.resolveTarget, ha2]
        simp only [word32_drop_eq, Nat.add_zero, Carbon.ObjLink.singleRelocRealizesWord,
          hk2, htg2, hres2, Bool.or_eq_true, Bool.and_eq_true, and_assoc]
        simp only [Bool.or_eq_true, Bool.and_eq_true, and_assoc] at h
        rcases h.1 with ⟨hg0, _, hlo, _, hw1⟩ | ⟨hrng, _, hw1⟩
        · exact Or.inl ⟨hg0, hlo, hw1⟩
        · exact Or.inr ⟨hrng, hw1⟩
      simp only [Nat.mul_one]
      cases m' with
      | zero =>
        unfold Carbon.ObjLink.codeAtomRealizesWords
        simpa [hr2] using hs2
      | succ m'' =>
        have ha4 : Carbon.ObjLink.relaxableAdrpAddAt atom (cur + 4) = none := by
          simp [Carbon.ObjLink.relaxableAdrpAddAt, hr2, hk2]
        have hg4 : Carbon.ObjLink.relaxableGotPairAt atom (cur + 4) = none := by
          simp [Carbon.ObjLink.relaxableGotPairAt, hr2, hk2]
        have ht4 : Carbon.ObjLink.relaxableTlsIePairAt atom (cur + 4) = none := by
          simp [Carbon.ObjLink.relaxableTlsIePairAt, hr2, hk2]
        unfold Carbon.ObjLink.codeAtomRealizesWords
        simp only [ha4, hg4, ht4, hr2, Bool.and_eq_true, List.drop_drop]
        exact ⟨hs2, by simpa [Nat.add_assoc] using h.2⟩
  | d' + 2, cur, restA, restS, hpre, h => by
    have heq : d' + 2 + m = (d' + m) + 2 := by omega
    rw [heq] at h; unfold Carbon.ObjLink.codeAtomRealizesWords at h
    cases ha : Carbon.ObjLink.relaxableAdrpAddAt atom cur with
    | some _ =>
      simp only [ha, Bool.and_eq_true] at h
      have ih := realizesWords_drop_prefix hm d' (cur + 8) (restA.drop 8) (restS.drop 8)
        (fun _ => by
          have hp := hpre (by omega)
          have hpos : cur + 8 + 4 * (d' - 1) = cur + 4 * (d' + 2 - 1) := by omega
          rwa [hpos]) h.2
      have h1 : cur + 8 + 4 * d' = cur + 4 * (d' + 2) := by omega
      have h2 : 8 + 4 * d' = 4 * (d' + 2) := by omega
      simpa [List.drop_drop, h1, h2] using ih
    | none =>
      simp only [ha] at h
      cases hg : Carbon.ObjLink.relaxableGotPairAt atom cur with
      | some _ =>
        simp only [hg, Bool.and_eq_true] at h
        have ih := realizesWords_drop_prefix hm d' (cur + 8) (restA.drop 8) (restS.drop 8)
          (fun _ => by
            have hp := hpre (by omega)
            have hpos : cur + 8 + 4 * (d' - 1) = cur + 4 * (d' + 2 - 1) := by omega
            rwa [hpos]) h.2
        have h1 : cur + 8 + 4 * d' = cur + 4 * (d' + 2) := by omega
        have h2 : 8 + 4 * d' = 4 * (d' + 2) := by omega
        simpa [List.drop_drop, h1, h2] using ih
      | none =>
        simp only [hg] at h
        cases ht : Carbon.ObjLink.relaxableTlsIePairAt atom cur with
        | some _ =>
          simp only [ht, Bool.and_eq_true] at h
          have ih := realizesWords_drop_prefix hm d' (cur + 8) (restA.drop 8) (restS.drop 8)
            (fun _ => by
              have hp := hpre (by omega)
              have hpos : cur + 8 + 4 * (d' - 1) = cur + 4 * (d' + 2 - 1) := by omega
              rwa [hpos]) h.2
          have h1 : cur + 8 + 4 * d' = cur + 4 * (d' + 2) := by omega
          have h2 : 8 + 4 * d' = 4 * (d' + 2) := by omega
          simpa [List.drop_drop, h1, h2] using ih
        | none =>
          simp only [ht, Bool.and_eq_true] at h
          have heq2 : d' + m + 1 = (d' + 1) + m := by omega
          rw [heq2] at h
          have ih := realizesWords_drop_prefix hm (d' + 1) (cur + 4) (restA.drop 4) (restS.drop 4)
            (fun _ => by
              have hp := hpre (by omega)
              have hpos : cur + 4 + 4 * d' = cur + 4 * (d' + 2 - 1) := by omega
              simpa [hpos] using hp) h.2
          have h1 : cur + 4 + 4 * (d' + 1) = cur + 4 * (d' + 2) := by omega
          have h2 : 4 + 4 * (d' + 1) = 4 * (d' + 2) := by omega
          simpa [List.drop_drop, h1, h2] using ih

private theorem realizesWords_subslice {atom : CodeAtom} {pl : LinkPlacement}
    {idx start len tail : Nat} {bs slice : List (BitVec 8)} {rels : List RelocSite}
    (hbs : bs = (atom.bytes.drop start).take len)
    (hrels : rels = shiftRelocs atom.relocs start len)
    (htgt : ∀ r ∈ atom.relocs, targetNotId (subRelId idx) r.target = true)
    (hpost : 0 < tail → 4 ≤ len →
      Carbon.ObjLink.relaxableAdrpAddAt atom (start + len - 4) = none ∧
      Carbon.ObjLink.relaxableGotPairAt atom (start + len - 4) = none) :
    ∀ (m subOff : Nat),
      subOff + 4 * m = len →
      Carbon.ObjLink.codeAtomRealizesWords atom pl (pl.atomAddr atom.id) (m + tail)
        (start + subOff) (atom.bytes.drop (start + subOff)) (slice.drop (start + subOff)) = true →
      Carbon.ObjLink.codeAtomRealizesWords (subAtomRel idx bs rels)
        (shiftPlSub pl (subRelId idx) atom.id start)
        (pl.atomAddr atom.id + BitVec.ofNat 64 start) m subOff
        (bs.drop subOff) (((slice.drop start).take len).drop subOff) = true
  | 0, _, _, _ => rfl
  | 1, subOff, hlen, h => by
    have hwA : word32OfBytesLE (bs.drop subOff) 0 =
        word32OfBytesLE (atom.bytes.drop (start + subOff)) 0 := by
      rw [word32_drop_eq, word32_drop_eq, Nat.add_zero, Nat.add_zero, hbs]
      exact word32_slice_eq atom.bytes start len subOff (by omega)
    have hwS : word32OfBytesLE (((slice.drop start).take len).drop subOff) 0 =
        word32OfBytesLE (slice.drop (start + subOff)) 0 := by
      rw [word32_drop_eq, word32_drop_eq, Nat.add_zero, Nat.add_zero]
      exact word32_slice_eq slice start len subOff (by omega)
    have hword_parent :
        (match relocSiteAt atom.relocs (start + subOff) with
         | none => word32OfBytesLE (slice.drop (start + subOff)) 0 ==
             word32OfBytesLE (atom.bytes.drop (start + subOff)) 0
         | some r => Carbon.ObjLink.singleRelocRealizesWord atom.id pl
             (pl.atomAddr atom.id + BitVec.ofNat 64 (start + subOff)) (start + subOff)
             (word32OfBytesLE (atom.bytes.drop (start + subOff)) 0)
             (word32OfBytesLE (slice.drop (start + subOff)) 0) r) = true := by
      cases tail with
      | zero => rw [Nat.add_zero] at h; unfold Carbon.ObjLink.codeAtomRealizesWords at h; exact h
      | succ t =>
        have hpos : start + subOff = start + len - 4 := by omega
        obtain ⟨ha, hg⟩ := hpost (by omega) (by omega); rw [← hpos] at ha hg
        have heq : 1 + (t + 1) = t + 2 := by omega
        rw [heq] at h; unfold Carbon.ObjLink.codeAtomRealizesWords at h
        cases ht : Carbon.ObjLink.relaxableTlsIePairAt atom (start + subOff) with
        | none =>
          simp only [ha, hg, ht, Bool.and_eq_true] at h; exact h.1
        | some p =>
          rcases p with ⟨rd, r1⟩
          obtain ⟨hr1, hk1, ha1, _⟩ := relaxableTlsIePairAt_relocs ht
          simp only [ha, hg, ht, Bool.and_eq_true] at h
          have hres1 : pl.resolveTarget r1.target r1.addend = pl.targetBase r1.target := by
            simp [Carbon.ObjLink.LinkPlacement.resolveTarget, ha1]
          simp only [hr1, Carbon.ObjLink.singleRelocRealizesWord, hres1, hk1,
            Bool.or_eq_true, Bool.and_eq_true, and_assoc]
          simp only [Bool.or_eq_true, Bool.and_eq_true, and_assoc] at h
          rcases h.1 with ⟨hg0, hadrp, _, hw0, _⟩ | ⟨hrng, hw0, _⟩
          · exact Or.inl ⟨hg0, hadrp, hw0⟩
          · exact Or.inr ⟨hrng, hw0⟩
    unfold Carbon.ObjLink.codeAtomRealizesWords
    change (match relocSiteAt rels subOff with | none => _ | some r => _) = true
    rw [hrels, relocSiteAt_shiftRelocs _ (by omega), hwA, hwS]
    cases hr : relocSiteAt atom.relocs (start + subOff) with
    | none => simpa [hr] using hword_parent
    | some r =>
      simp only [hr] at hword_parent; simp only [Option.map_some]
      change Carbon.ObjLink.singleRelocRealizesWord (subRelId idx) _ _ _ _ _ _ = true
      rw [singleRelocWord_shift (htgt r (List.mem_of_find?_eq_some hr))]; exact hword_parent
  | m' + 2, subOff, hlen, h => by
    have hwA0 : word32OfBytesLE (bs.drop subOff) 0 =
        word32OfBytesLE (atom.bytes.drop (start + subOff)) 0 := by
      rw [word32_drop_eq, word32_drop_eq, Nat.add_zero, Nat.add_zero, hbs]
      exact word32_slice_eq atom.bytes start len subOff (by omega)
    have hwA4 : word32OfBytesLE (bs.drop subOff) 4 =
        word32OfBytesLE (atom.bytes.drop (start + subOff)) 4 := by
      rw [word32_drop_eq, word32_drop_eq, hbs, Nat.add_assoc]
      exact word32_slice_eq atom.bytes start len (subOff + 4) (by omega)
    have hwS0 : word32OfBytesLE (((slice.drop start).take len).drop subOff) 0 =
        word32OfBytesLE (slice.drop (start + subOff)) 0 := by
      rw [word32_drop_eq, word32_drop_eq, Nat.add_zero, Nat.add_zero]
      exact word32_slice_eq slice start len subOff (by omega)
    have hwS4 : word32OfBytesLE (((slice.drop start).take len).drop subOff) 4 =
        word32OfBytesLE (slice.drop (start + subOff)) 4 := by
      rw [word32_drop_eq, word32_drop_eq, Nat.add_assoc]
      exact word32_slice_eq slice start len (subOff + 4) (by omega)
    have hpc : (pl.atomAddr atom.id + BitVec.ofNat 64 start) + BitVec.ofNat 64 subOff =
        pl.atomAddr atom.id + BitVec.ofNat 64 (start + subOff) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have heq : m' + 2 + tail = (m' + tail) + 2 := by omega
    rw [heq] at h; unfold Carbon.ObjLink.codeAtomRealizesWords at h ⊢
    rw [relaxableAdrpAdd_shift hbs hrels (by omega)]
    cases ha : Carbon.ObjLink.relaxableAdrpAddAt atom (start + subOff) with
    | some p =>
      rcases p with ⟨rd, r1⟩
      have hr1_mem : r1 ∈ atom.relocs := by
        unfold Carbon.ObjLink.relaxableAdrpAddAt at ha
        cases hr : relocSiteAt atom.relocs (start + subOff) with
        | none => simp [hr] at ha
        | some _ =>
          simp only [hr] at ha; split_ifs at ha
          cases hr2 : relocSiteAt atom.relocs (start + subOff + 4) with
          | none => simp [hr2] at ha
          | some _ =>
            simp only [hr2] at ha; split_ifs at ha
            injection ha with hp; injection hp with _ hr_eq; subst hr_eq
            exact List.mem_of_find?_eq_some hr
      obtain ⟨_, hres, _, _⟩ := shiftPlSub_target_eq pl (subRelId idx) atom.id start
        (htgt r1 hr1_mem) r1.addend
      simp only [ha, Bool.and_eq_true] at h
      simp only [Option.map_some, hwA0, hwA4, hwS0, hwS4, hpc, hres, Bool.and_eq_true]
      refine ⟨h.1, ?_⟩
      have ih := realizesWords_subslice hbs hrels htgt hpost m' (subOff + 8) (by omega)
        (by simpa [List.drop_drop, Nat.add_assoc] using h.2)
      simpa [List.drop_drop] using ih
    | none =>
      simp only [ha] at h; simp only [Option.map_none]
      rw [relaxableGotPair_shift hbs hrels (by omega)]
      cases hg : Carbon.ObjLink.relaxableGotPairAt atom (start + subOff) with
      | some p =>
        rcases p with ⟨rd, r1⟩
        have hr1_mem : r1 ∈ atom.relocs := by
          unfold Carbon.ObjLink.relaxableGotPairAt at hg
          cases hr : relocSiteAt atom.relocs (start + subOff) with
          | none => simp [hr] at hg
          | some _ =>
            simp only [hr] at hg; split_ifs at hg
            cases hr2 : relocSiteAt atom.relocs (start + subOff + 4) with
            | none => simp [hr2] at hg
            | some _ =>
              simp only [hr2] at hg; split_ifs at hg
              injection hg with hp; injection hp with _ hr_eq; subst hr_eq
              exact List.mem_of_find?_eq_some hr
        obtain ⟨hbase, _, _, hgot⟩ := shiftPlSub_target_eq pl (subRelId idx) atom.id start
          (htgt r1 hr1_mem) 0
        simp only [hg, Bool.and_eq_true] at h
        simp only [Option.map_some, hwA0, hwA4, hwS0, hwS4, hpc, hbase, hgot, Bool.and_eq_true]
        refine ⟨h.1, ?_⟩
        have ih := realizesWords_subslice hbs hrels htgt hpost m' (subOff + 8) (by omega)
          (by simpa [List.drop_drop, Nat.add_assoc] using h.2)
        simpa [List.drop_drop] using ih
      | none =>
        simp only [hg] at h; simp only [Option.map_none]
        rw [relaxableTlsIePair_shift hbs hrels (by omega)]
        cases ht : Carbon.ObjLink.relaxableTlsIePairAt atom (start + subOff) with
        | some p =>
          rcases p with ⟨rd, r1⟩
          have hr1_mem : r1 ∈ atom.relocs :=
            List.mem_of_find?_eq_some (relaxableTlsIePairAt_relocs ht).1
          obtain ⟨hbase, _, _, hgot⟩ := shiftPlSub_target_eq pl (subRelId idx) atom.id start
            (htgt r1 hr1_mem) 0
          simp only [ht, Bool.and_eq_true] at h
          simp only [Option.map_some, hwA0, hwA4, hwS0, hwS4, hpc, hbase, hgot, Bool.and_eq_true]
          refine ⟨h.1, ?_⟩
          have ih := realizesWords_subslice hbs hrels htgt hpost m' (subOff + 8) (by omega)
            (by simpa [List.drop_drop, Nat.add_assoc] using h.2)
          simpa [List.drop_drop] using ih
        | none =>
          simp only [ht, Bool.and_eq_true] at h; simp only [Option.map_none, Bool.and_eq_true]
          refine ⟨?_, ?_⟩
          · change (match relocSiteAt rels subOff with | none => _ | some r => _) = true
            rw [hrels, relocSiteAt_shiftRelocs _ (by omega), hwA0, hwS0]
            cases hr : relocSiteAt atom.relocs (start + subOff) with
            | none => simpa [hr] using h.1
            | some r =>
              simp only [hr] at h; simp only [Option.map_some]
              change Carbon.ObjLink.singleRelocRealizesWord (subRelId idx) _ _ _ _ _ _ = true
              rw [singleRelocWord_shift (htgt r (List.mem_of_find?_eq_some hr))]; exact h.1
          · have heq2 : m' + tail + 1 = (m' + 1) + tail := by omega
            rw [heq2] at h
            have ih := realizesWords_subslice hbs hrels htgt hpost (m' + 1) (subOff + 4) (by omega)
              (by simpa [List.drop_drop, Nat.add_assoc] using h.2)
            simpa [List.drop_drop] using ih

theorem codeAtomLoaded_subslice {atom : CodeAtom} {pl : LinkPlacement}
    {idx start len : Nat} {bs : List (BitVec 8)} {rels : List RelocSite}
    (hbs : bs = (atom.bytes.drop start).take len := by rfl)
    (hrels : rels = shiftRelocs atom.relocs start len := by rfl)
    (hlen4 : len % 4 = 0 := by decide) (hstart4 : start % 4 = 0 := by decide)
    (halign : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hbnd : start + len ≤ atom.bytes.length := by decide)
    (hrel_ok : rels.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ len)) = true := by decide)
    (htgt : atom.relocs.all (fun r => targetNotId (subRelId idx) r.target) = true := by decide)
    (hpre : (!decide (4 ≤ start) ||
      ((Carbon.ObjLink.relaxableAdrpAddAt atom (start - 4)).isNone &&
       (Carbon.ObjLink.relaxableGotPairAt atom (start - 4)).isNone)) = true := by decide)
    (hpost : (!decide (4 ≤ len) ||
      ((Carbon.ObjLink.relaxableAdrpAddAt atom (start + len - 4)).isNone &&
       (Carbon.ObjLink.relaxableGotPairAt atom (start + len - 4)).isNone)) = true := by decide) :
    CodeAtomLoaded atom pl ⊢
      CodeAtomLoaded (subAtomRel idx bs rels) (shiftPlSub pl (subRelId idx) atom.id start) := by
  let sub := subAtomRel idx bs rels; let pl' := shiftPlSub pl (subRelId idx) atom.id start
  unfold CodeAtomLoaded; apply Carbon.sepExists_elim; intro slice
  apply Carbon.pure_sepConj_elim_left; intro hreal
  have hb := Carbon.ObjLink.codeAtomRealizesSlice_bounds hreal
  have hbs_len : bs.length = len := by rw [hbs, List.length_take, List.length_drop]; omega
  let subSlice := (slice.drop start).take len
  have hsub_len : subSlice.length = len := by dsimp [subSlice]; rw [List.length_take, List.length_drop]; omega
  apply Entails.trans (Carbon.ObjLink.codeAt_subslice (off := start) (len := len) (by omega) (by omega))
  have haddr : pl'.atomAddr sub.id = pl.atomAddr atom.id + BitVec.ofNat 64 start := by
    simp [pl', sub, subAtomRel, shiftPlSub]
  refine Entails.trans ?_
    (Carbon.sepExists_intro
      (Φ := fun s => Carbon.pure (Carbon.ObjLink.codeAtomRealizesSlice sub pl' s = true) ∗
        Carbon.codeAt (pl'.atomAddr sub.id) s) subSlice)
  rw [haddr]; refine Carbon.pure_sepConj_intro_left ?_ (Entails.refl _)
  unfold Carbon.ObjLink.codeAtomRealizesSlice
  have hbase_al : (pl.atomAddr atom.id + BitVec.ofNat 64 start).toNat % 4 = 0 :=
    Carbon.ObjLink.atomOffset_align4 hb.2.2.1 hstart4 halign
  have hb48 : (pl.atomAddr atom.id + BitVec.ofNat 64 start).toNat + len ≤ 2 ^ 48 := by
    rw [BitVec.toNat_add_of_lt] <;>
      (rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; have := hb.2.2.2.1; omega)
  have hwords : Carbon.ObjLink.codeAtomRealizesWords sub pl'
      (pl.atomAddr atom.id + BitVec.ofNat 64 start) (len / 4) 0 bs subSlice = true := by
    by_cases hlen0 : len / 4 = 0
    · rw [hlen0]; rfl
    · have hwords0 : Carbon.ObjLink.codeAtomRealizesWords atom pl (pl.atomAddr atom.id)
          (atom.bytes.length / 4) 0 atom.bytes slice = true := by
        unfold Carbon.ObjLink.codeAtomRealizesSlice at hreal
        simp only [Bool.and_eq_true] at hreal; exact hreal.2
      have htot : start / 4 + (len / 4 + (atom.bytes.length - (start + len)) / 4) =
          atom.bytes.length / 4 := by have := hb.1; omega
      rw [← htot] at hwords0
      have hdrop := realizesWords_drop_prefix (m := len / 4 + (atom.bytes.length - (start + len)) / 4)
        (by omega) (start / 4) 0 atom.bytes slice
        (fun _ => by
          have h4s : 4 ≤ start := by omega
          simp only [h4s, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
            Option.isNone_iff_eq_none] at hpre
          have hpos : 0 + 4 * (start / 4 - 1) = start - 4 := by omega
          rwa [hpos]) hwords0
      have hs4 : 4 * (start / 4) = start := by omega
      rw [Nat.zero_add, hs4] at hdrop
      have hpost' : 0 < (atom.bytes.length - (start + len)) / 4 → 4 ≤ len →
          Carbon.ObjLink.relaxableAdrpAddAt atom (start + len - 4) = none ∧
          Carbon.ObjLink.relaxableGotPairAt atom (start + len - 4) = none := by
        intro _ h4l
        simp only [h4l, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
          Option.isNone_iff_eq_none] at hpost; exact hpost
      have hsub := realizesWords_subslice hbs hrels (List.all_eq_true.mp htgt) hpost'
        (len / 4) 0 (by omega) (by simpa using hdrop)
      simpa [subSlice] using hsub
  have hal_sub : sub.align.max 4 = 4 := rfl
  have hbytes_sub : sub.bytes = bs := rfl
  have hrel_sub : sub.relocs = rels := rfl
  rw [haddr, hal_sub, hbytes_sub, hrel_sub, hbs_len, hsub_len]
  simp only [hlen4, hbase_al, hb48, hrel_ok, hwords, beq_self_eq_true, decide_true, Bool.true_and]

theorem enter_subAtomRel {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (idx start len : Nat) (bs : List (BitVec 8)) (rels : List RelocSite)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsub : Reaches onExit
      ((shiftPlSub pl (subRelId idx) encapsulate1SerializedAtom.id start).atomAddr
        (subAtomRel idx bs rels).id)
      (CodeAtomLoaded (subAtomRel idx bs rels)
        (shiftPlSub pl (subRelId idx) encapsulate1SerializedAtom.id start) ∗
        Encaps1LoadedCtx pl ∗ R) post)
    (hbs : bs = (encapsulate1SerializedAtom.bytes.drop start).take len := by rfl)
    (hrels : rels = shiftRelocs encapsulate1SerializedAtom.relocs start len := by rfl)
    (hlen4 : len % 4 = 0 := by decide) (hstart4 : start % 4 = 0 := by decide)
    (hbnd : start + len ≤ encapsulate1SerializedAtom.bytes.length := by decide)
    (hrel_ok : rels.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ len)) = true := by decide)
    (htgt : encapsulate1SerializedAtom.relocs.all
      (fun r => targetNotId (subRelId idx) r.target) = true := by decide)
    (hpre : (!decide (4 ≤ start) ||
      ((Carbon.ObjLink.relaxableAdrpAddAt encapsulate1SerializedAtom (start - 4)).isNone &&
       (Carbon.ObjLink.relaxableGotPairAt encapsulate1SerializedAtom (start - 4)).isNone)) = true := by decide)
    (hpost : (!decide (4 ≤ len) ||
      ((Carbon.ObjLink.relaxableAdrpAddAt encapsulate1SerializedAtom (start + len - 4)).isNone &&
       (Carbon.ObjLink.relaxableGotPairAt encapsulate1SerializedAtom (start + len - 4)).isNone)) = true := by decide) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start)
      (Encaps1LoadedCtx pl ∗ R) post := by
  have hpc : (shiftPlSub pl (subRelId idx) encapsulate1SerializedAtom.id start).atomAddr
      (subAtomRel idx bs rels).id =
      pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start := by
    simp [subAtomRel, shiftPlSub]
  have hcode := (ctx_ser pl).trans
    (codeAtomLoaded_subslice hbs hrels hlen4 hstart4 (by decide) hbnd hrel_ok htgt hpre hpost)
  rw [← hpc]
  exact Reaches.mono_pre
    (Entails.trans (Carbon.sepConj_mono_left _ (dup_ctx_roData hcode)) (by sep_perm)) hsub

theorem exit_subAtomRel {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (idx start len endOff : Nat) (bs : List (BitVec 8)) (rels : List RelocSite)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hend : start + len = endOff := by rfl)
    (hcont : Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 endOff)
      R post) :
    Reaches onExit
      ((shiftPlSub pl (subRelId idx) encapsulate1SerializedAtom.id start).atomAddr
        (subAtomRel idx bs rels).id + BitVec.ofNat 64 len)
      (CodeAtomLoaded (subAtomRel idx bs rels)
        (shiftPlSub pl (subRelId idx) encapsulate1SerializedAtom.id start) ∗ R) post := by
  have hpc : (shiftPlSub pl (subRelId idx) encapsulate1SerializedAtom.id start).atomAddr
      (subAtomRel idx bs rels).id + BitVec.ofNat 64 len =
      pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 endOff := by
    have h0 : (shiftPlSub pl (subRelId idx) encapsulate1SerializedAtom.id start).atomAddr
        (subAtomRel idx bs rels).id =
        pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start := by
      simp [subAtomRel, shiftPlSub]
    rw [h0, BitVec.add_assoc, ← BitVec.ofNat_add, hend]
  rw [hpc]; exact Reaches.mono_pre (Carbon.sepConj_elim_right _ _) hcont

private theorem dataBytes_congr_pl {atom : ObjDataAtom} (pl pl' : LinkPlacement)
    {base : BitVec 64} (hnorel : atom.relocs = []) :
    ∀ (fuel off : Nat) (a s : List (BitVec 8)),
      Carbon.ObjLink.dataAtomRealizesBytes atom pl base fuel off a s =
        Carbon.ObjLink.dataAtomRealizesBytes atom pl' base fuel off a s := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ _ ih =>
    intro off a s; unfold Carbon.ObjLink.dataAtomRealizesBytes
    split_ifs
    · rfl
    · simp only [relocSiteAt, hnorel, List.find?_nil, ih (off + 1)]

theorem roData_shiftPlSub {atom : ObjDataAtom} {pl : LinkPlacement}
    {idx : Nat} {parentId : AtomId} {start : Nat}
    (hnorel : atom.relocs = [] := by rfl) (hne : (atom.id == subRelId idx) = false := by rfl) :
    RODataAtomLoaded atom pl =
      RODataAtomLoaded atom (shiftPlSub pl (subRelId idx) parentId start) := by
  have haddr : (shiftPlSub pl (subRelId idx) parentId start).atomAddr atom.id =
      pl.atomAddr atom.id := by simp [shiftPlSub, beq_eq_false_iff_ne.mp hne]
  unfold RODataAtomLoaded Carbon.ObjLink.dataAtomRealizesSlice; simp only [haddr]
  congr 1; funext slice
  rw [dataBytes_congr_pl pl (shiftPlSub pl (subRelId idx) parentId start) hnorel]

theorem cbdRo_shiftPlSub (pl : LinkPlacement) (idx start : Nat) :
    (Encaps1LoadedCtx pl ⊢
      Encaps1CbdRoCtxA (shiftPlSub pl (subRelId idx) encapsulate1SerializedAtom.id start)) ∧
    (Encaps1LoadedCtx pl ⊢
      Encaps1CbdRoCtxB (shiftPlSub pl (subRelId idx) encapsulate1SerializedAtom.id start)) := by
  have hA := ctx_cbdRoA pl; have hB := ctx_cbdRoB pl
  unfold Encaps1CbdRoCtxA at hA ⊢; unfold Encaps1CbdRoCtxB at hB ⊢
  repeat rw [← roData_shiftPlSub (pl := pl) (idx := idx)
    (parentId := encapsulate1SerializedAtom.id) (start := start)]
  exact ⟨hA, hB⟩

@[expose] def p2SetupBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x3280 0x170

@[expose] def p2SetupRelocs : List RelocSite :=
  slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x3280 0x170

@[expose] def p2RodataBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x33f0 0x248

@[expose] def p2RodataRelocs : List RelocSite :=
  slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x33f0 0x248

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR0Base
