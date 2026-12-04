/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public meta import Lean
public meta import ProofLib

/-!
# Relocation-Free Sub-Atom Slicing (`SqrtRatioSubslice`)

Slices relocation-free byte ranges `[start .. start + len)` of large `Curve25519` `CodeAtom`s into
offset-`0` `subAtom` segments so `sym_block` decodes instructions in `O(len)` rather than
`O(start + len)` `List` steps (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSubslice

open Arm64 (word32OfBytesLE)
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails Reaches)
open Carbon.ObjLink (CodeAtom LinkPlacement RelocSite CodeAtomLoaded)

/-- Synthetic relocation-free `CodeAtom` holding a contiguous instruction slice `bs`. -/
@[expose] def subAtom (idx : Nat) (bs : List (BitVec 8)) : CodeAtom :=
  { id := { unit := "curve25519_subslice", idx := idx }, align := 4, bytes := bs, relocs := [] }

/-- Re-anchor `pl.atomAddr` at `base = pl.atomAddr atom.id + start`.
    Kept opaque (`irreducible`, non-`@[expose]`) outside this module so `sym_block` never unfolds
    `(shiftPl pl base).atomAddr (subAtom idx bs).id` back to the parent atom. -/
def shiftPl (pl : LinkPlacement) (base : BitVec 64) : LinkPlacement :=
  { pl with atomAddr := fun _ => base }

open Lean Meta Elab Tactic in
/-- Binds `let <id> : Carbon.MachineRegs := rbExpr` for the `Carbon.regsOwn rbExpr` atom in the
    current `Reaches` goal precondition. -/
elab "let_regs " id:ident : tactic => withMainContext do
  let tgt := (← instantiateMVars (← getMainTarget)).consumeMData
  let pre := if tgt.isAppOfArity ``Carbon.Reaches 4 then tgt.getArg! 2 else tgt
  let rec findRegs (e : Expr) : Option Expr :=
    if e.isAppOfArity ``Carbon.regsOwn 1 then
      some (e.getArg! 0)
    else
      match e with
      | .mdata _ b => findRegs b
      | .app f a => (findRegs f).orElse (fun _ => findRegs a)
      | _ => none
  let some rbExpr := findRegs pre
    | throwError "let_regs: could not find `regsOwn _` in goal precondition"
  let g ← getMainGoal
  let g' ← g.define id.getId (mkConst ``Carbon.MachineRegs) rbExpr
  let (_, g'') ← g'.intro1P
  replaceMainGoal [g'']

private theorem getD_take_of_lt {α : Type} (xs : List α) (len k : Nat) (d : α) (hk : k < len) :
    (xs.take len).getD k d = xs.getD k d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk]

private theorem word32_slice_eq (block : List (BitVec 8)) (off len sub : Nat)
    (hbnd : sub + 4 ≤ len) :
    word32OfBytesLE ((block.drop off).take len) sub = word32OfBytesLE block (off + sub) := by
  unfold word32OfBytesLE
  rw [getD_take_of_lt _ len (sub + 3) 0#8 (by omega),
      getD_take_of_lt _ len (sub + 2) 0#8 (by omega),
      getD_take_of_lt _ len (sub + 1) 0#8 (by omega),
      getD_take_of_lt _ len sub 0#8 (by omega)]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_assoc]

private theorem realizesWords_empty_relocs (idx : Nat) (bs : List (BitVec 8))
    (pl : LinkPlacement) (base : BitVec 64) (k : Nat) :
    ∀ (off : Nat) (restA restS : List (BitVec 8)),
      (∀ j < k, word32OfBytesLE restS (4 * j) = word32OfBytesLE restA (4 * j)) →
      Carbon.ObjLink.codeAtomRealizesWords (subAtom idx bs) pl base k off restA restS = true := by
  match k with
  | 0 => intros; rfl
  | 1 =>
    intro off restA restS h
    have h0 : word32OfBytesLE restS 0 = word32OfBytesLE restA 0 := h 0 (by omega)
    unfold Carbon.ObjLink.codeAtomRealizesWords
    simp [subAtom, Carbon.ObjLink.relocSiteAt, h0]
  | k' + 2 =>
    intro off restA restS h
    have h0 : word32OfBytesLE restS 0 = word32OfBytesLE restA 0 := h 0 (by omega)
    have hrec := realizesWords_empty_relocs idx bs pl base (k' + 1) (off + 4)
      (restA.drop 4) (restS.drop 4) fun j hj => by
        rw [Carbon.ObjLink.word32OfBytesLE_drop, Carbon.ObjLink.word32OfBytesLE_drop]
        have hj1 := h (j + 1) (by omega)
        simpa [Nat.mul_add, Nat.add_comm 4] using hj1
    unfold Carbon.ObjLink.codeAtomRealizesWords
    have hrel_empty : (subAtom idx bs).relocs = [] := rfl
    simp [Carbon.ObjLink.relaxableAdrpAddAt, Carbon.ObjLink.relaxableGotPairAt,
      Carbon.ObjLink.relaxableTlsIePairAt, Carbon.ObjLink.relocSiteAt, hrel_empty, h0, hrec]
termination_by k

private theorem relocSiteAt_none_outside {relocs : List RelocSite}
    {start len off : Nat}
    (hall : relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true)
    (hlo : start ≤ off) (hhi : off < start + len) :
    Carbon.ObjLink.relocSiteAt relocs off = none := by
  unfold Carbon.ObjLink.relocSiteAt
  rw [List.find?_eq_none]
  intro r hr
  rw [List.all_eq_true] at hall
  have hout : r.offset < start ∨ start + len ≤ r.offset := of_decide_eq_true (hall r hr)
  simp only [beq_iff_eq]
  omega

theorem codeAtomLoaded_subslice_noRelocs {atom : CodeAtom}
    {pl : LinkPlacement} {idx totalLen : Nat} {bs : List (BitVec 8)} {start len : Nat}
    (halen : atom.bytes.length = totalLen)
    (hbs : bs = (atom.bytes.drop start).take len)
    (hlen4 : len % 4 = 0 := by decide)
    (hstart4 : start % 4 = 0 := by decide)
    (halign : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hbnd : start + len ≤ totalLen := by decide)
    (hrel : atom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true := by decide) :
    CodeAtomLoaded atom pl ⊢
      CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)) := by
  have hbnd' : start + len ≤ atom.bytes.length := halen ▸ hbnd
  unfold CodeAtomLoaded
  apply Carbon.sepExists_elim
  intro slice
  apply Carbon.pure_sepConj_elim_left
  intro hreal
  have hb := Carbon.ObjLink.codeAtomRealizesSlice_bounds hreal
  have hbs_len : bs.length = len := by
    rw [hbs, List.length_take, List.length_drop]; omega
  let subSlice := (slice.drop start).take len
  have hsub_len : subSlice.length = len := by
    dsimp [subSlice]; rw [List.length_take, List.length_drop]; omega
  apply Entails.trans
    (Carbon.ObjLink.codeAt_subslice (off := start) (len := len) (by omega) (by omega))
  refine Entails.trans ?_
    (Carbon.sepExists_intro
      (Φ := fun s => Carbon.pure (Carbon.ObjLink.codeAtomRealizesSlice (subAtom idx bs)
        (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)) s = true) ∗
        Carbon.codeAt ((shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)).atomAddr
          (subAtom idx bs).id) s) subSlice)
  refine Carbon.pure_sepConj_intro_left ?_ (Entails.refl _)
  unfold Carbon.ObjLink.codeAtomRealizesSlice
  have hbase_al : (pl.atomAddr atom.id + BitVec.ofNat 64 start).toNat % 4 = 0 :=
    Carbon.ObjLink.atomOffset_align4 hb.2.2.1 hstart4 halign
  have hwords :
      Carbon.ObjLink.codeAtomRealizesWords (subAtom idx bs)
        (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start))
        (pl.atomAddr atom.id + BitVec.ofNat 64 start) (len / 4) 0 bs subSlice = true := by
    apply realizesWords_empty_relocs
    intro j hj
    have hj4 : 4 * j + 4 ≤ len := by omega
    have h1 : word32OfBytesLE subSlice (4 * j) = word32OfBytesLE slice (start + 4 * j) :=
      word32_slice_eq slice start len (4 * j) hj4
    have h2 : word32OfBytesLE bs (4 * j) = word32OfBytesLE atom.bytes (start + 4 * j) := by
      rw [hbs]; exact word32_slice_eq atom.bytes start len (4 * j) hj4
    have hnone := relocSiteAt_none_outside hrel (off := start + 4 * j) (by omega) (by omega)
    have h3 := Carbon.ObjLink.codeAtomRealizesSlice_noReloc hreal (by omega) (by omega) hnone
    rw [h1, h2, h3]
  have hb48 : (pl.atomAddr atom.id + BitVec.ofNat 64 start).toNat + len ≤ 2 ^ 48 := by
    rw [BitVec.toNat_add_of_lt]
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have := hb.2.2.2.1; omega
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have := hb.2.2.2.1; omega
  have haddr : (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)).atomAddr
      (subAtom idx bs).id = pl.atomAddr atom.id + BitVec.ofNat 64 start := rfl
  have hal_sub : (subAtom idx bs).align.max 4 = 4 := rfl
  have hbytes_sub : (subAtom idx bs).bytes = bs := rfl
  have hrel_sub : (subAtom idx bs).relocs = [] := rfl
  rw [haddr, hal_sub, hbytes_sub, hrel_sub, hbs_len, hsub_len]
  simp only [hlen4, hbase_al, hb48, hwords, List.all_nil, beq_self_eq_true, decide_true, Bool.true_and]

theorem reaches_with_subslice {onExit : ProcessOutcome → Prop}
    {ctx Q : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement}
    {idx totalLen start len : Nat} {bs : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (halen : atom.bytes.length = totalLen)
    (hbs : bs = (atom.bytes.drop start).take len)
    (hlen4 : len % 4 = 0 := by decide)
    (hstart4 : start % 4 = 0 := by decide)
    (halign : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hbnd : start + len ≤ totalLen := by decide)
    (hrel : atom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true := by decide)
    (hbody :
      (ctx ⊢ CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start))) →
      Reaches onExit
        ((shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)).atomAddr (subAtom idx bs).id)
        Q post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 start) Q post := by
  have hpc :
      (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)).atomAddr (subAtom idx bs).id =
        pl.atomAddr atom.id + BitVec.ofNat 64 start := rfl
  rw [← hpc]
  exact hbody (Entails.trans hctx (codeAtomLoaded_subslice_noRelocs halen hbs hlen4 hstart4 halign hbnd hrel))

theorem shiftPl_pc_end (pl : LinkPlacement) (base : BitVec 64) (idx start len : Nat)
    (bs : List (BitVec 8)) :
    (shiftPl pl (base + BitVec.ofNat 64 start)).atomAddr (subAtom idx bs).id + BitVec.ofNat 64 len =
      base + BitVec.ofNat 64 (start + len) := by
  change (base + BitVec.ofNat 64 start) + BitVec.ofNat 64 len = _
  exact Carbon.atomAddr_add_off_add base start len

attribute [local irreducible] shiftPl

end LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSubslice
