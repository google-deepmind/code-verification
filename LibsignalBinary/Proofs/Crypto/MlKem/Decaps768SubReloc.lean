/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public meta import ProofLib.Arm64 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms

/-!
# Relocation-Preserving Sub-Atom Slicing for `decapsulate_compressed_key` (`Decaps768SubReloc`)

Provides `subAtomRel`, `slice_atom_relocs%`, `codeAtomLoaded_subslice`, `with_decaps_subAtom`,
`with_decaps_subAtomRel`, and `align_regs` so both relocation-free and relocated slices of the
`56,724`-byte `decapsulateNeonAtom` step on compact `CodeAtom` slices without scanning the parent
atom per instruction (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc

open Lean Meta
open Arm64 (word32OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Entails MachineRegs Reaches regsOwn)
open AtomSep.ObjLink (
  AtomId CodeAtom LinkPlacement RelocSite TargetRef
  CodeAtomLoaded relocSiteAt
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom shiftPl)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  decapsulateNeonAtom Decaps768LoadedCtx
)

theorem decapsNeon_len : decapsulateNeonAtom.bytes.length = 56724 := rfl

/-! ## 1. `subAtomRel`, `shiftPlSub`, & `slice_atom_relocs%` -/

@[expose] def subRelId (idx : Nat) : AtomId := { unit := "decaps768_rel", idx := idx }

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

elab "slice_atom_relocs%" ppSpace atomId:ident ppSpace startStx:num ppSpace lenStx:num : term => do
  let start := startStx.getNat
  let len := lenStx.getNat
  let nm ← resolveGlobalConstNoOverload atomId
  let some val := (← getConstInfo nm).value?
    | throwError "slice_atom_relocs%: `{nm}` has no value"
  let mut cur := val.getArg! 4
  let mut kept : Array Expr := #[]
  while true do
    unless cur.isAppOfArity ``List.cons 3 do
      cur ← whnf cur
    if cur.isAppOfArity ``List.cons 3 then
      let rExpr ← whnf (cur.getArg! 1)
      unless rExpr.isAppOfArity ``RelocSite.mk 4 do
        throwError "slice_atom_relocs%: expected RelocSite.mk"
      let some off ← AtomSep.SymExecImpl.evalClosedNat? (rExpr.getArg! 0)
        | throwError "slice_atom_relocs%: non-constant reloc offset"
      if start ≤ off && off < start + len then
        kept := kept.push (mkApp4 (mkConst ``RelocSite.mk)
          (mkNatLit (off - start)) (rExpr.getArg! 1) (rExpr.getArg! 2) (rExpr.getArg! 3))
      cur := cur.getArg! 2
    else
      break
  let relTy := mkConst ``RelocSite
  let mut res := mkApp (mkConst ``List.nil [0]) relTy
  let consFn := mkApp (mkConst ``List.cons [0]) relTy
  for idx in [0 : kept.size] do
    res := mkApp2 consFn kept[kept.size - 1 - idx]! res
  return res

/-! ## 2. Subslice Realization Proof (`codeAtomLoaded_subslice`) -/

private theorem word32_drop_eq (xs : List (BitVec 8)) (a b : Nat) :
    word32OfBytesLE (xs.drop a) b = word32OfBytesLE xs (a + b) := by
  unfold word32OfBytesLE
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_assoc]

private theorem word32_slice_eq (block : List (BitVec 8)) (off len sub : Nat) (hbnd : sub + 4 ≤ len) :
    word32OfBytesLE ((block.drop off).take len) sub = word32OfBytesLE block (off + sub) := by
  have htk (k : Nat) (hk : k < len) :
      ((block.drop off).take len).getD k 0#8 = (block.drop off).getD k 0#8 := by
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
    simp only [List.map_cons, List.find?_cons]
    cases (r.offset - start == subOff)
    · simpa using ih
    · rfl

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
      cases (r.offset == start + subOff)
      · exact ih
      · rfl
    · have hd : decide (start ≤ r.offset ∧ r.offset < start + len) = false := decide_eq_false hin
      have hneq : (r.offset == start + subOff) = false := by rw [beq_eq_false_iff_ne]; omega
      simp only [hd, Bool.false_eq_true, ↓reduceIte, hneq]
      exact ih

private theorem relocSiteAt_shiftRelocs (rels : List RelocSite) {start len subOff : Nat}
    (hlt : subOff < len) :
    relocSiteAt (shiftRelocs rels start len) subOff =
      (relocSiteAt rels (start + subOff)).map (fun r => { r with offset := r.offset - start }) := by
  unfold relocSiteAt shiftRelocs
  rw [find?_map_shift, find?_filter_shift rels start len subOff hlt]

theorem shiftPlSub_target_eq (pl : LinkPlacement) (subId parentId : AtomId) (start : Nat)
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

theorem shiftPlSub_atomAddr_ne (pl : LinkPlacement) (subId parentId id : AtomId) (start : Nat)
    (hne : (id != subId) = true := by decide) :
    (shiftPlSub pl subId parentId start).atomAddr id = pl.atomAddr id := by
  simp only [bne_iff_ne] at hne
  simp [shiftPlSub, hne]

theorem shiftPlSub_resolve_atom (pl : LinkPlacement) (subId parentId id : AtomId)
    (start : Nat) (off : Int) (hne : (id != subId) = true := by decide) :
    (shiftPlSub pl subId parentId start).resolveTarget (.atom id 0) off =
      pl.atomAddr id + BitVec.ofInt 64 off := by
  have ht : targetNotId subId (.atom id 0) = true := hne
  rw [(shiftPlSub_target_eq pl subId parentId start ht off).2.1]
  dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  simp only [BitVec.add_zero]

theorem shiftPlSub_resolve_atom_zero (pl : LinkPlacement) (subId parentId id : AtomId)
    (start : Nat) (hne : (id != subId) = true := by decide) :
    (shiftPlSub pl subId parentId start).resolveTarget (.atom id 0) 0 = pl.atomAddr id := by
  rw [shiftPlSub_resolve_atom pl subId parentId id start 0 hne]
  exact BitVec.add_zero _

theorem shiftPlSub_resolve_sym_zero (pl : LinkPlacement) (subId parentId : AtomId)
    (start : Nat) (s : String) :
    (shiftPlSub pl subId parentId start).resolveTarget (.sym s false) 0 = pl.symAddr s := by
  dsimp only [shiftPlSub, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  exact BitVec.add_zero _

private theorem singleRelocWord_shift {atom : CodeAtom} {pl : LinkPlacement}
    {subId : AtomId} {start subOff : Nat} {w0 wElf : BitVec 32} {r : RelocSite}
    (ht : targetNotId subId r.target = true) :
    AtomSep.ObjLink.singleRelocRealizesWord subId (shiftPlSub pl subId atom.id start)
        ((pl.atomAddr atom.id + BitVec.ofNat 64 start) + BitVec.ofNat 64 subOff)
        subOff w0 wElf { r with offset := r.offset - start } =
      AtomSep.ObjLink.singleRelocRealizesWord atom.id pl
        (pl.atomAddr atom.id + BitVec.ofNat 64 (start + subOff)) (start + subOff) w0 wElf r := by
  obtain ⟨_, hres, hweak, hgot⟩ := shiftPlSub_target_eq pl subId atom.id start ht r.addend
  have hpc : (pl.atomAddr atom.id + BitVec.ofNat 64 start) + BitVec.ofNat 64 subOff =
      pl.atomAddr atom.id + BitVec.ofNat 64 (start + subOff) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  have hven : (shiftPlSub pl subId atom.id start).veneerAt subId subOff =
      pl.veneerAt atom.id (start + subOff) := by simp [shiftPlSub]
  unfold AtomSep.ObjLink.singleRelocRealizesWord
  simp only [hpc, hres, hweak, hgot, hven]

private theorem relaxableAdrpAdd_shift {atom : CodeAtom} {idx start len subOff : Nat}
    {bs : List (BitVec 8)} {rels : List RelocSite}
    (hbs : bs = (atom.bytes.drop start).take len) (hrels : rels = shiftRelocs atom.relocs start len)
    (hbnd : subOff + 8 ≤ len) :
    AtomSep.ObjLink.relaxableAdrpAddAt (subAtomRel idx bs rels) subOff =
      (AtomSep.ObjLink.relaxableAdrpAddAt atom (start + subOff)).map
        (fun p => (p.1, { p.2 with offset := p.2.offset - start })) := by
  unfold AtomSep.ObjLink.relaxableAdrpAddAt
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
    AtomSep.ObjLink.relaxableGotPairAt (subAtomRel idx bs rels) subOff =
      (AtomSep.ObjLink.relaxableGotPairAt atom (start + subOff)).map
        (fun p => (p.1, { p.2 with offset := p.2.offset - start })) := by
  unfold AtomSep.ObjLink.relaxableGotPairAt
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
    AtomSep.ObjLink.relaxableTlsIePairAt (subAtomRel idx bs rels) subOff =
      (AtomSep.ObjLink.relaxableTlsIePairAt atom (start + subOff)).map
        (fun p => (p.1, { p.2 with offset := p.2.offset - start })) := by
  unfold AtomSep.ObjLink.relaxableTlsIePairAt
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
    (ht : AtomSep.ObjLink.relaxableTlsIePairAt atom off = some (rd, r1)) :
    relocSiteAt atom.relocs off = some r1 ∧
    r1.kind = .tlsieAdrGottprelPage21 ∧ r1.addend = 0 ∧
    ∃ r2, relocSiteAt atom.relocs (off + 4) = some r2 ∧
      r2.kind = .tlsieLd64GottprelLo12Nc ∧ r2.target = r1.target ∧ r2.addend = 0 := by
  unfold AtomSep.ObjLink.relaxableTlsIePairAt at ht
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
      (0 < d → AtomSep.ObjLink.relaxableAdrpAddAt atom (cur + 4 * (d - 1)) = none ∧
        AtomSep.ObjLink.relaxableGotPairAt atom (cur + 4 * (d - 1)) = none) →
      AtomSep.ObjLink.codeAtomRealizesWords atom pl base (d + m) cur restA restS = true →
      AtomSep.ObjLink.codeAtomRealizesWords atom pl base m (cur + 4 * d)
        (restA.drop (4 * d)) (restS.drop (4 * d)) = true
  | 0, _, _, _, _, h => by simpa using h
  | 1, cur, restA, restS, hpre, h => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨ha, hg⟩ := hpre (by omega)
    simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero] at ha hg
    have heq : 1 + (m' + 1) = m' + 2 := by omega
    rw [heq] at h; unfold AtomSep.ObjLink.codeAtomRealizesWords at h
    cases ht : AtomSep.ObjLink.relaxableTlsIePairAt atom cur with
    | none =>
      simp only [ha, hg, ht, Bool.and_eq_true] at h; simpa using h.2
    | some p =>
      rcases p with ⟨rd, r1⟩
      obtain ⟨_, _, _, r2, hr2, hk2, htg2, ha2⟩ := relaxableTlsIePairAt_relocs ht
      simp only [ha, hg, ht, Bool.and_eq_true] at h
      have hs2 : AtomSep.ObjLink.singleRelocRealizesWord atom.id pl
          (base + BitVec.ofNat 64 (cur + 4)) (cur + 4)
          (word32OfBytesLE (restA.drop 4) 0) (word32OfBytesLE (restS.drop 4) 0) r2 = true := by
        have hres2 : pl.resolveTarget r1.target r2.addend = pl.targetBase r1.target := by
          simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, ha2]
        simp only [word32_drop_eq, Nat.add_zero, AtomSep.ObjLink.singleRelocRealizesWord,
          hk2, htg2, hres2, Bool.or_eq_true, Bool.and_eq_true, and_assoc]
        simp only [Bool.or_eq_true, Bool.and_eq_true, and_assoc] at h
        rcases h.1 with ⟨hg0, _, hlo, _, hw1⟩ | ⟨hrng, _, hw1⟩
        · exact Or.inl ⟨hg0, hlo, hw1⟩
        · exact Or.inr ⟨hrng, hw1⟩
      simp only [Nat.mul_one]
      cases m' with
      | zero =>
        unfold AtomSep.ObjLink.codeAtomRealizesWords
        simpa [hr2] using hs2
      | succ m'' =>
        have ha4 : AtomSep.ObjLink.relaxableAdrpAddAt atom (cur + 4) = none := by
          simp [AtomSep.ObjLink.relaxableAdrpAddAt, hr2, hk2]
        have hg4 : AtomSep.ObjLink.relaxableGotPairAt atom (cur + 4) = none := by
          simp [AtomSep.ObjLink.relaxableGotPairAt, hr2, hk2]
        have ht4 : AtomSep.ObjLink.relaxableTlsIePairAt atom (cur + 4) = none := by
          simp [AtomSep.ObjLink.relaxableTlsIePairAt, hr2, hk2]
        unfold AtomSep.ObjLink.codeAtomRealizesWords
        simp only [ha4, hg4, ht4, hr2, Bool.and_eq_true, List.drop_drop]
        exact ⟨hs2, by simpa [Nat.add_assoc] using h.2⟩
  | d' + 2, cur, restA, restS, hpre, h => by
    have heq : d' + 2 + m = (d' + m) + 2 := by omega
    rw [heq] at h; unfold AtomSep.ObjLink.codeAtomRealizesWords at h
    cases ha : AtomSep.ObjLink.relaxableAdrpAddAt atom cur with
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
      cases hg : AtomSep.ObjLink.relaxableGotPairAt atom cur with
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
        cases ht : AtomSep.ObjLink.relaxableTlsIePairAt atom cur with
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
      AtomSep.ObjLink.relaxableAdrpAddAt atom (start + len - 4) = none ∧
      AtomSep.ObjLink.relaxableGotPairAt atom (start + len - 4) = none) :
    ∀ (m subOff : Nat),
      subOff + 4 * m = len →
      AtomSep.ObjLink.codeAtomRealizesWords atom pl (pl.atomAddr atom.id) (m + tail)
        (start + subOff) (atom.bytes.drop (start + subOff)) (slice.drop (start + subOff)) = true →
      AtomSep.ObjLink.codeAtomRealizesWords (subAtomRel idx bs rels)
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
         | some r => AtomSep.ObjLink.singleRelocRealizesWord atom.id pl
             (pl.atomAddr atom.id + BitVec.ofNat 64 (start + subOff)) (start + subOff)
             (word32OfBytesLE (atom.bytes.drop (start + subOff)) 0)
             (word32OfBytesLE (slice.drop (start + subOff)) 0) r) = true := by
      cases tail with
      | zero => rw [Nat.add_zero] at h; unfold AtomSep.ObjLink.codeAtomRealizesWords at h; exact h
      | succ t =>
        have hpos : start + subOff = start + len - 4 := by omega
        obtain ⟨ha, hg⟩ := hpost (by omega) (by omega); rw [← hpos] at ha hg
        have heq : 1 + (t + 1) = t + 2 := by omega
        rw [heq] at h; unfold AtomSep.ObjLink.codeAtomRealizesWords at h
        cases ht : AtomSep.ObjLink.relaxableTlsIePairAt atom (start + subOff) with
        | none =>
          simp only [ha, hg, ht, Bool.and_eq_true] at h; exact h.1
        | some p =>
          rcases p with ⟨rd, r1⟩
          obtain ⟨hr1, hk1, ha1, _⟩ := relaxableTlsIePairAt_relocs ht
          simp only [ha, hg, ht, Bool.and_eq_true] at h
          have hres1 : pl.resolveTarget r1.target r1.addend = pl.targetBase r1.target := by
            simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, ha1]
          simp only [hr1, AtomSep.ObjLink.singleRelocRealizesWord, hres1, hk1,
            Bool.or_eq_true, Bool.and_eq_true, and_assoc]
          simp only [Bool.or_eq_true, Bool.and_eq_true, and_assoc] at h
          rcases h.1 with ⟨hg0, hadrp, _, hw0, _⟩ | ⟨hrng, hw0, _⟩
          · exact Or.inl ⟨hg0, hadrp, hw0⟩
          · exact Or.inr ⟨hrng, hw0⟩
    unfold AtomSep.ObjLink.codeAtomRealizesWords
    change (match relocSiteAt rels subOff with | none => _ | some r => _) = true
    rw [hrels, relocSiteAt_shiftRelocs _ (by omega), hwA, hwS]
    cases hr : relocSiteAt atom.relocs (start + subOff) with
    | none => simpa [hr] using hword_parent
    | some r =>
      simp only [hr] at hword_parent; simp only [Option.map_some]
      change AtomSep.ObjLink.singleRelocRealizesWord (subRelId idx) _ _ _ _ _ _ = true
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
    rw [heq] at h; unfold AtomSep.ObjLink.codeAtomRealizesWords at h ⊢
    rw [relaxableAdrpAdd_shift hbs hrels (by omega)]
    cases ha : AtomSep.ObjLink.relaxableAdrpAddAt atom (start + subOff) with
    | some p =>
      rcases p with ⟨rd, r1⟩
      have hr1_mem : r1 ∈ atom.relocs := by
        unfold AtomSep.ObjLink.relaxableAdrpAddAt at ha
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
      cases hg : AtomSep.ObjLink.relaxableGotPairAt atom (start + subOff) with
      | some p =>
        rcases p with ⟨rd, r1⟩
        have hr1_mem : r1 ∈ atom.relocs := by
          unfold AtomSep.ObjLink.relaxableGotPairAt at hg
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
        cases ht : AtomSep.ObjLink.relaxableTlsIePairAt atom (start + subOff) with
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
              change AtomSep.ObjLink.singleRelocRealizesWord (subRelId idx) _ _ _ _ _ _ = true
              rw [singleRelocWord_shift (htgt r (List.mem_of_find?_eq_some hr))]; exact h.1
          · have heq2 : m' + tail + 1 = (m' + 1) + tail := by omega
            rw [heq2] at h
            have ih := realizesWords_subslice hbs hrels htgt hpost (m' + 1) (subOff + 4) (by omega)
              (by simpa [List.drop_drop, Nat.add_assoc] using h.2)
            simpa [List.drop_drop] using ih

theorem codeAtomLoaded_subslice {atom : CodeAtom} {pl : LinkPlacement}
    {idx start len : Nat} {bs : List (BitVec 8)} {rels : List RelocSite}
    (hbs : bs = (atom.bytes.drop start).take len)
    (hrels : rels = shiftRelocs atom.relocs start len)
    (hlen4 : len % 4 = 0 := by decide) (hstart4 : start % 4 = 0 := by decide)
    (halign : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hbnd : start + len ≤ atom.bytes.length)
    (hrel_ok : rels.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ len)) = true := by decide)
    (htgt : atom.relocs.all (fun r => targetNotId (subRelId idx) r.target) = true := by decide)
    (hpre : (!decide (4 ≤ start) ||
      ((AtomSep.ObjLink.relaxableAdrpAddAt atom (start - 4)).isNone &&
       (AtomSep.ObjLink.relaxableGotPairAt atom (start - 4)).isNone)) = true := by decide)
    (hpost : (!decide (4 ≤ len) ||
      ((AtomSep.ObjLink.relaxableAdrpAddAt atom (start + len - 4)).isNone &&
       (AtomSep.ObjLink.relaxableGotPairAt atom (start + len - 4)).isNone)) = true := by decide) :
    CodeAtomLoaded atom pl ⊢
      CodeAtomLoaded (subAtomRel idx bs rels) (shiftPlSub pl (subRelId idx) atom.id start) := by
  let sub := subAtomRel idx bs rels
  let pl' := shiftPlSub pl (subRelId idx) atom.id start
  unfold CodeAtomLoaded; apply AtomSep.sepExists_elim; intro slice
  apply AtomSep.pure_sepConj_elim_left; intro hreal
  have hb := AtomSep.ObjLink.codeAtomRealizesSlice_bounds hreal
  have hbs_len : bs.length = len := by rw [hbs, List.length_take, List.length_drop]; omega
  let subSlice := (slice.drop start).take len
  have hsub_len : subSlice.length = len := by dsimp [subSlice]; rw [List.length_take, List.length_drop]; omega
  apply Entails.trans (AtomSep.ObjLink.codeAt_subslice (off := start) (len := len) (by omega) (by omega))
  have haddr : pl'.atomAddr sub.id = pl.atomAddr atom.id + BitVec.ofNat 64 start := by
    simp [pl', sub, subAtomRel, shiftPlSub]
  refine Entails.trans ?_
    (AtomSep.sepExists_intro
      (Φ := fun s => AtomSep.pure (AtomSep.ObjLink.codeAtomRealizesSlice sub pl' s = true) ∗
        AtomSep.codeAt (pl'.atomAddr sub.id) s) subSlice)
  rw [haddr]; refine AtomSep.pure_sepConj_intro_left ?_ (Entails.refl _)
  unfold AtomSep.ObjLink.codeAtomRealizesSlice
  have hbase_al : (pl.atomAddr atom.id + BitVec.ofNat 64 start).toNat % 4 = 0 :=
    AtomSep.ObjLink.atomOffset_align4 hb.2.2.1 hstart4 halign
  have hb48 : (pl.atomAddr atom.id + BitVec.ofNat 64 start).toNat + len ≤ 2 ^ 48 := by
    rw [BitVec.toNat_add_of_lt] <;>
      (rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; have := hb.2.2.2.1; omega)
  have hwords : AtomSep.ObjLink.codeAtomRealizesWords sub pl'
      (pl.atomAddr atom.id + BitVec.ofNat 64 start) (len / 4) 0 bs subSlice = true := by
    by_cases hlen0 : len / 4 = 0
    · rw [hlen0]; rfl
    · have hwords0 : AtomSep.ObjLink.codeAtomRealizesWords atom pl (pl.atomAddr atom.id)
          (atom.bytes.length / 4) 0 atom.bytes slice = true := by
        unfold AtomSep.ObjLink.codeAtomRealizesSlice at hreal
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
          AtomSep.ObjLink.relaxableAdrpAddAt atom (start + len - 4) = none ∧
          AtomSep.ObjLink.relaxableGotPairAt atom (start + len - 4) = none := by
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

/-! ## 3. Opaque-Context `subAtom` & `subAtomRel` Framing Helpers -/

def keepLoadedCtx (pl : LinkPlacement) : SepProp :=
  Decaps768LoadedCtx pl
attribute [local irreducible] keepLoadedCtx

theorem with_decaps_subAtom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {idx start len endOff : Nat} {bs : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (hSub : CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 start)))
    (hend : start + len = endOff := by decide)
    (hstep : ∀ plSub : LinkPlacement,
      (∀ (P Q : SepProp),
        (P ⊢ CodeAtomLoaded (subAtom idx bs) plSub ∗ keepLoadedCtx pl ∗ Q) →
        Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 endOff)
          (Decaps768LoadedCtx pl ∗ Q) post →
        Reaches onExit (plSub.atomAddr (subAtom idx bs).id + BitVec.ofNat 64 len) P post) →
      Reaches onExit (plSub.atomAddr (subAtom idx bs).id + 0#64)
        (CodeAtomLoaded (subAtom idx bs) plSub ∗ keepLoadedCtx pl ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 start)
      (Decaps768LoadedCtx pl ∗ R) post := by
  let plSub := shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 start)
  have hcode : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded decapsulateNeonAtom pl := by
    unfold Decaps768LoadedCtx; sep_cancel
  have hdup : (Decaps768LoadedCtx pl ∗ R) ⊢
      CodeAtomLoaded (subAtom idx bs) plSub ∗ keepLoadedCtx pl ∗ R := by
    unfold keepLoadedCtx
    conv => lhs; rw [AtomSep.pers_dup (Decaps768LoadedCtx pl), AtomSep.sepConj_assoc]
    exact AtomSep.sepConj_mono (Entails.trans hcode hSub) (Entails.refl _)
  refine Reaches.mono_pre hdup ?_
  have h0 : plSub.atomAddr (subAtom idx bs).id + 0#64 =
      pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 start := by
    change (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 start) + 0#64 = _
    exact BitVec.add_zero _
  rw [← h0]
  refine hstep plSub fun P Q hPQ hcont => ?_
  have hpc : plSub.atomAddr (subAtom idx bs).id + BitVec.ofNat 64 len =
      pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 endOff := by
    change (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 start) + BitVec.ofNat 64 len = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hend]
  rw [hpc]
  refine Reaches.mono_pre (Entails.trans hPQ ?_) hcont
  unfold keepLoadedCtx
  exact AtomSep.sepConj_elim_right _ _

theorem with_decaps_subAtomRel {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {idx start len endOff : Nat} {bs : List (BitVec 8)} {rels : List RelocSite}
    {subCtx R : SepProp} {post : BitVec 64 → SepProp}
    (hSub : CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded (subAtomRel idx bs rels)
        (shiftPlSub pl (subRelId idx) decapsulateNeonAtom.id start))
    (hCtx : Decaps768LoadedCtx pl ⊢ subCtx)
    (hend : start + len = endOff := by decide)
    (hstep :
      let plSub := shiftPlSub pl (subRelId idx) decapsulateNeonAtom.id start
      (∀ (P Q : SepProp),
        (P ⊢ CodeAtomLoaded (subAtomRel idx bs rels) plSub ∗ keepLoadedCtx pl ∗ Q) →
        Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 endOff)
          (Decaps768LoadedCtx pl ∗ Q) post →
        Reaches onExit (plSub.atomAddr (subAtomRel idx bs rels).id + BitVec.ofNat 64 len) P post) →
      Reaches onExit
        ((shiftPlSub pl (subRelId idx) decapsulateNeonAtom.id start).atomAddr
          (subAtomRel idx bs rels).id + 0#64)
        (CodeAtomLoaded (subAtomRel idx bs rels)
          (shiftPlSub pl (subRelId idx) decapsulateNeonAtom.id start) ∗
          subCtx ∗ keepLoadedCtx pl ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 start)
      (Decaps768LoadedCtx pl ∗ R) post := by
  let plSub := shiftPlSub pl (subRelId idx) decapsulateNeonAtom.id start
  have hcode : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded decapsulateNeonAtom pl := by
    unfold Decaps768LoadedCtx; sep_cancel
  have hdup : (Decaps768LoadedCtx pl ∗ R) ⊢
      CodeAtomLoaded (subAtomRel idx bs rels) plSub ∗ subCtx ∗ keepLoadedCtx pl ∗ R := by
    unfold keepLoadedCtx
    conv =>
      lhs
      rw [AtomSep.pers_dup (Decaps768LoadedCtx pl),
          AtomSep.pers_dup (Decaps768LoadedCtx pl)]
    have h1 := Entails.trans hcode hSub
    refine Entails.trans
      (AtomSep.sepConj_mono
        (AtomSep.sepConj_mono (AtomSep.sepConj_mono h1 hCtx) (Entails.refl _))
        (Entails.refl _)) ?_
    sep_perm
  refine Reaches.mono_pre hdup ?_
  have h0 : plSub.atomAddr (subAtomRel idx bs rels).id + 0#64 =
      pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 start := by
    have ha : plSub.atomAddr (subAtomRel idx bs rels).id =
        pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 start := by
      simp only [plSub, subAtomRel, shiftPlSub, beq_self_eq_true, ↓reduceIte]
    rw [ha, BitVec.add_zero]
  rw [← h0]
  refine hstep fun P Q hPQ hcont => ?_
  have hpc : plSub.atomAddr (subAtomRel idx bs rels).id + BitVec.ofNat 64 len =
      pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 endOff := by
    have ha : plSub.atomAddr (subAtomRel idx bs rels).id =
        pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 start := by
      simp only [plSub, subAtomRel, shiftPlSub, beq_self_eq_true, ↓reduceIte]
    rw [ha, BitVec.add_assoc, ← BitVec.ofNat_add, hend]
  rw [hpc]
  refine Reaches.mono_pre (Entails.trans hPQ ?_) hcont
  unfold keepLoadedCtx
  exact AtomSep.sepConj_elim_right _ _

theorem align_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb1 rb2 : MachineRegs} {P Q R : SepProp} {post : BitVec 64 → SepProp}
    (hpull : P ⊢ regsOwn rb1 ∗ R) (hrb : rb1 = rb2) (hpush : regsOwn rb2 ∗ R ⊢ Q)
    (hcont : Reaches onExit pc Q post) :
    Reaches onExit pc P post := by
  rw [hrb] at hpull
  exact Reaches.mono_pre (Entails.trans hpull hpush) hcont

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
