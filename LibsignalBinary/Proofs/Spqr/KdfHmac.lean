/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KdfPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KdfHmacFin -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KdfHmacInit -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Proofs.Protocol.CryptoHmacKeyInit
import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto
import LibsignalBinary.Proofs.Protocol.Placement
import GeneratedLean.ProtocolAtoms

/-!
# SPQR v1.6.0 `Hmac<Sha256>::new_from_slice` & HMAC/HKDF Re-exports (`KdfHmac`)

Proves `0-sorry` `AbiCallOk` contract `hmac_new_from_slice_atom_ok` for
`<Hmac<Sha256> as KeyInit>::new_from_slice` (`hmacNewFromSliceAtom`) by `rebindPlAtom1` clone
transfer from `Protocol.CryptoHmacKeyInit.hmac_new_from_slice_atom_ok_gen` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.KdfHmac

open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU64 Reaches
  pure_sepConj_elim_left pure_sepConj_intro_left sepExists_elim sepExists_intro
)
open AtomSep.ObjLink (
  AtomId TargetRef RelocSite CodeAtom ObjDataAtom LinkPlacement
  CodeAtomLoaded RODataAtomLoaded rebindPlAtom1
  relocSiteAt relaxableAdrpAddAt relaxableGotPairAt relaxableTlsIePairAt
  singleRelocRealizesWord codeAtomRealizesWords codeAtomRealizesSlice
  dataAtomRealizesBytes dataAtomRealizesSlice
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memsetSpec memsetUninitSpec)
open CryptoGames.HMAC (ShaState sha256IV)
open LibsignalBinary.Proofs.Spqr.Defs (extMemcpySym extMemsetSym extSha256CompressSym reaches_pull_pure_4)
open LibsignalBinary.Proofs.Spqr.KdfPure (
  sha256CompressSpec hmacIpad hmacOpad HmacSha256Bytes HmacSha256Own
)
open LibsignalBinary.Proofs.Spqr.KdfHmacFin (reaches_materialize_uninit)
open LibsignalBinary.Proofs.Spqr.KdfHmacInit (hmacNewFromSliceAtom hmacNewFromSliceSpec)
open LibsignalBinary.Generated.Spqr (cst32_off40Atom)

/-! ## 1. `rebindPlAtom1` Clone-Transfer Helpers (`cst32_off40Atom` → `cst32_off100Atom`) -/

private abbrev protoNewAtom := Protocol.CryptoHmacInit.hmacNewFromSliceAtom
private abbrev protoRoAtom := LibsignalBinary.Generated.Protocol.cst32_off100Atom

set_option maxRecDepth 2048 in
private theorem new_bytes_eq : protoNewAtom.bytes = hmacNewFromSliceAtom.bytes := by rfl

private theorem ro_bytes_eq : protoRoAtom.bytes = cst32_off40Atom.bytes := by rfl

private theorem dataAtomRealizesBytes_noReloc_congr (a1 a2 : ObjDataAtom)
    (pl1 pl2 : LinkPlacement) (b1 b2 : BitVec 64)
    (hsz : a2.size = a1.size) (hr1 : a1.relocs = []) (hr2 : a2.relocs = []) :
    ∀ fuel off ar sr,
      dataAtomRealizesBytes a2 pl2 b2 fuel off ar sr =
        dataAtomRealizesBytes a1 pl1 b1 fuel off ar sr
  | 0, off, _, _ => by simp [dataAtomRealizesBytes, hsz]
  | fuel + 1, off, ar, sr => by
    simp only [dataAtomRealizesBytes, hsz, relocSiteAt, hr1, hr2, List.find?_nil]
    split
    · rfl
    · exact congrArg (_ && ·) (dataAtomRealizesBytes_noReloc_congr a1 a2 pl1 pl2 b1 b2 hsz hr1 hr2 fuel _ _ _)

private theorem roDataLoaded_cst32_rebind (pl : LinkPlacement) :
    RODataAtomLoaded cst32_off40Atom pl ⊢
      RODataAtomLoaded protoRoAtom
        (rebindPlAtom1 pl hmacNewFromSliceAtom.id protoNewAtom.id cst32_off40Atom.id protoRoAtom.id) := by
  let pl' := rebindPlAtom1 pl hmacNewFromSliceAtom.id protoNewAtom.id cst32_off40Atom.id protoRoAtom.id
  have hne : protoRoAtom.id ≠ protoNewAtom.id := by decide
  have haddr : pl'.atomAddr protoRoAtom.id = pl.atomAddr cst32_off40Atom.id :=
    AtomSep.ObjLink.rebindPlAtom1_atomAddr_callee pl _ _ _ _ hne
  unfold RODataAtomLoaded
  apply sepExists_elim; intro slice
  apply pure_sepConj_elim_left; intro hreal
  refine Entails.trans ?_ (sepExists_intro _ slice)
  rw [haddr]
  refine pure_sepConj_intro_left ?_ Entails.rfl
  unfold dataAtomRealizesSlice at hreal ⊢
  dsimp only at hreal ⊢
  rw [haddr, ro_bytes_eq]
  rw [dataAtomRealizesBytes_noReloc_congr cst32_off40Atom protoRoAtom pl pl'
    (pl.atomAddr cst32_off40Atom.id) (pl.atomAddr cst32_off40Atom.id) rfl rfl rfl]
  exact hreal

private def remapRoTarget (t : TargetRef) : TargetRef :=
  match t with
  | .atom id secOff => if id == cst32_off40Atom.id then .atom protoRoAtom.id secOff else .atom id secOff
  | .sym name weak => .sym name weak

private def remapRoSite (r : RelocSite) : RelocSite :=
  { r with target := remapRoTarget r.target }

private def okNewFromSliceSite (r : RelocSite) : Bool :=
  match r.target with
  | .atom id _ => id == cst32_off40Atom.id && (r.kind == .adrpHi21 || r.kind == .addLo12)
  | .sym _ _ => r.kind == .call26 || r.kind == .jump26

private theorem relocSiteAt_map_remap (rs : List RelocSite) (off : Nat) :
    relocSiteAt (rs.map remapRoSite) off = (relocSiteAt rs off).map remapRoSite := by
  unfold relocSiteAt
  induction rs with
  | nil => rfl
  | cons r tl ih =>
    simp only [List.map_cons, List.find?_cons]
    have hoff : ((remapRoSite r).offset == off) = (r.offset == off) := rfl
    rw [hoff]
    cases (r.offset == off) <;> simp [ih]

private theorem remapRoTarget_resolve (pl : LinkPlacement) (r : RelocSite)
    (hok : okNewFromSliceSite r = true) :
    let pl' := rebindPlAtom1 pl hmacNewFromSliceAtom.id protoNewAtom.id cst32_off40Atom.id protoRoAtom.id
    pl'.resolveTarget (remapRoTarget r.target) r.addend = pl.resolveTarget r.target r.addend := by
  have hne : protoRoAtom.id ≠ protoNewAtom.id := by decide
  cases ht : r.target with
  | sym name weak =>
    simp [remapRoTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase, rebindPlAtom1]
  | atom id secOff =>
    simp only [okNewFromSliceSite, ht, Bool.and_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨hid, _⟩
    subst hid
    simp [remapRoTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
      AtomSep.ObjLink.rebindPlAtom1_atomAddr_callee pl _ _ _ _ hne]

private theorem singleRelocRealizesWord_rebindAtom1 (pl : LinkPlacement) (pc : BitVec 64)
    (off : Nat) (w0 wElf : BitVec 32) (r : RelocSite) (hok : okNewFromSliceSite r = true) :
    let pl' := rebindPlAtom1 pl hmacNewFromSliceAtom.id protoNewAtom.id cst32_off40Atom.id protoRoAtom.id
    singleRelocRealizesWord protoNewAtom.id pl' pc off w0 wElf (remapRoSite r) =
      singleRelocRealizesWord hmacNewFromSliceAtom.id pl pc off w0 wElf r := by
  dsimp only [singleRelocRealizesWord, remapRoSite]
  have hres := remapRoTarget_resolve pl r hok
  dsimp only at hres
  rw [hres]
  have hwk : (rebindPlAtom1 pl hmacNewFromSliceAtom.id protoNewAtom.id cst32_off40Atom.id protoRoAtom.id).isUndefWeakTarget
      (remapRoTarget r.target) = pl.isUndefWeakTarget r.target := by
    cases r.target with
    | sym _ _ => simp [remapRoTarget, LinkPlacement.isUndefWeakTarget, rebindPlAtom1]
    | atom id secOff => dsimp only [remapRoTarget]; split <;> rfl
  rw [hwk, AtomSep.ObjLink.rebindPlAtom1_veneerAt_caller]
  cases ht : r.target <;> cases hk : r.kind <;> simp [okNewFromSliceSite, ht, hk] at hok ⊢

private theorem okSite_ne_got (r : RelocSite) (hok : okNewFromSliceSite r = true) :
    (r.kind != .adrGotPage) = true ∧ (r.kind != .tlsieAdrGottprelPage21) = true := by
  cases ht : r.target <;> cases hk : r.kind <;> simp [okNewFromSliceSite, ht, hk] at hok ⊢

private theorem relaxableGotPairAt_none_of_ok (a : CodeAtom)
    (hall : a.relocs.all okNewFromSliceSite = true) (off : Nat) :
    relaxableGotPairAt a off = none := by
  unfold relaxableGotPairAt
  cases hr : relocSiteAt a.relocs off with
  | none => rfl
  | some r =>
    have hne := (okSite_ne_got r (List.all_eq_true.mp hall r (List.mem_of_find?_eq_some hr))).1
    simp [hne]

private theorem relaxableTlsIePairAt_none_of_ok (a : CodeAtom)
    (hall : a.relocs.all okNewFromSliceSite = true) (off : Nat) :
    relaxableTlsIePairAt a off = none := by
  unfold relaxableTlsIePairAt
  cases hr : relocSiteAt a.relocs off with
  | none => rfl
  | some r =>
    have hne := (okSite_ne_got r (List.all_eq_true.mp hall r (List.mem_of_find?_eq_some hr))).2
    simp [hne]

private theorem relaxableGotPairAt_proto_none (off : Nat) :
    relaxableGotPairAt protoNewAtom off = none := by
  unfold relaxableGotPairAt
  have hmap : protoNewAtom.relocs = hmacNewFromSliceAtom.relocs.map remapRoSite := by decide
  have hall : hmacNewFromSliceAtom.relocs.all okNewFromSliceSite = true := by decide
  rw [hmap, relocSiteAt_map_remap]
  cases hr : relocSiteAt hmacNewFromSliceAtom.relocs off with
  | none => rfl
  | some r =>
    have hne := (okSite_ne_got r (List.all_eq_true.mp hall r (List.mem_of_find?_eq_some hr))).1
    simp [remapRoSite, hne]

private theorem relaxableTlsIePairAt_proto_none (off : Nat) :
    relaxableTlsIePairAt protoNewAtom off = none := by
  unfold relaxableTlsIePairAt
  have hmap : protoNewAtom.relocs = hmacNewFromSliceAtom.relocs.map remapRoSite := by decide
  have hall : hmacNewFromSliceAtom.relocs.all okNewFromSliceSite = true := by decide
  rw [hmap, relocSiteAt_map_remap]
  cases hr : relocSiteAt hmacNewFromSliceAtom.relocs off with
  | none => rfl
  | some r =>
    have hne := (okSite_ne_got r (List.all_eq_true.mp hall r (List.mem_of_find?_eq_some hr))).2
    simp [remapRoSite, hne]

private theorem relaxableAdrpAddAt_proto_eq (off : Nat) :
    relaxableAdrpAddAt protoNewAtom off =
      (relaxableAdrpAddAt hmacNewFromSliceAtom off).map fun p => (p.1, remapRoSite p.2) := by
  have hmap : protoNewAtom.relocs = hmacNewFromSliceAtom.relocs.map remapRoSite := by decide
  have hall : hmacNewFromSliceAtom.relocs.all okNewFromSliceSite = true := by decide
  unfold relaxableAdrpAddAt
  rw [new_bytes_eq, hmap, relocSiteAt_map_remap, relocSiteAt_map_remap]
  cases hr1 : relocSiteAt hmacNewFromSliceAtom.relocs off with
  | none => rfl
  | some r1 =>
    simp only [Option.map_some]
    by_cases hk1 : r1.kind != .adrpHi21
    · simp [remapRoSite, hk1]
    · simp only [remapRoSite, hk1, Bool.false_eq_true, ↓reduceIte]
      cases hr2 : relocSiteAt hmacNewFromSliceAtom.relocs (off + 4) with
      | none => rfl
      | some r2 =>
        have hok1 := List.all_eq_true.mp hall r1 (List.mem_of_find?_eq_some hr1)
        have hok2 := List.all_eq_true.mp hall r2 (List.mem_of_find?_eq_some hr2)
        have heq_t : (remapRoTarget r1.target == remapRoTarget r2.target) = (r1.target == r2.target) := by
          cases ht1 : r1.target <;> cases ht2 : r2.target <;>
            simp only [okNewFromSliceSite, ht1, ht2, Bool.and_eq_true, beq_iff_eq] at hok1 hok2
          · rcases hok1 with ⟨h1, _⟩; rcases hok2 with ⟨h2, _⟩; subst h1 h2; simp [remapRoTarget]
          · rcases hok1 with ⟨h1, _⟩; subst h1; simp [remapRoTarget]
          · rcases hok2 with ⟨h2, _⟩; subst h2; simp [remapRoTarget]
          · simp [remapRoTarget]
        simp only [Option.map_some, remapRoSite, heq_t]
        split <;> rfl

private theorem codeAtomRealizesWords_newFromSlice_rebind (pl : LinkPlacement) (base : BitVec 64) :
    let pl' := rebindPlAtom1 pl hmacNewFromSliceAtom.id protoNewAtom.id cst32_off40Atom.id protoRoAtom.id
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords protoNewAtom pl' base n off atomRest sliceRest =
        codeAtomRealizesWords hmacNewFromSliceAtom pl base n off atomRest sliceRest
  | 0, _, _, _ => rfl
  | 1, off, atomRest, sliceRest => by
    have hmap : protoNewAtom.relocs = hmacNewFromSliceAtom.relocs.map remapRoSite := by decide
    have hall : hmacNewFromSliceAtom.relocs.all okNewFromSliceSite = true := by decide
    simp only [codeAtomRealizesWords, hmap, relocSiteAt_map_remap]
    cases hr : relocSiteAt hmacNewFromSliceAtom.relocs off with
    | none => rfl
    | some r =>
      exact singleRelocRealizesWord_rebindAtom1 pl _ off _ _ r
        (List.all_eq_true.mp hall r (List.mem_of_find?_eq_some hr))
  | k' + 2, off, atomRest, sliceRest => by
    have hmap : protoNewAtom.relocs = hmacNewFromSliceAtom.relocs.map remapRoSite := by decide
    have hall : hmacNewFromSliceAtom.relocs.all okNewFromSliceSite = true := by decide
    simp only [codeAtomRealizesWords, relaxableAdrpAddAt_proto_eq,
      relaxableGotPairAt_proto_none, relaxableTlsIePairAt_proto_none,
      relaxableGotPairAt_none_of_ok hmacNewFromSliceAtom hall,
      relaxableTlsIePairAt_none_of_ok hmacNewFromSliceAtom hall]
    cases hadrp : relaxableAdrpAddAt hmacNewFromSliceAtom off with
    | some p =>
      rcases p with ⟨rd, r1⟩
      have hr1_some : relocSiteAt hmacNewFromSliceAtom.relocs off = some r1 := by
        unfold relaxableAdrpAddAt at hadrp
        cases h : relocSiteAt hmacNewFromSliceAtom.relocs off with
        | none => simp [h] at hadrp
        | some r =>
          simp only [h] at hadrp
          split at hadrp
          · cases hadrp
          · cases h2 : relocSiteAt hmacNewFromSliceAtom.relocs (off + 4) with
            | none => simp [h2] at hadrp
            | some r2 =>
              simp only [h2] at hadrp
              split at hadrp
              · cases hadrp; rfl
              · cases hadrp
      have hok1 := List.all_eq_true.mp hall r1 (List.mem_of_find?_eq_some hr1_some)
      have hres := remapRoTarget_resolve pl r1 hok1
      dsimp only at hres
      simp only [Option.map_some, remapRoSite, hres,
        codeAtomRealizesWords_newFromSlice_rebind pl base k' (off + 8)]
    | none =>
      simp only [Option.map_none, hmap, relocSiteAt_map_remap]
      have hword :
          (match (relocSiteAt hmacNewFromSliceAtom.relocs off).map remapRoSite with
            | none => Arm64.word32OfBytesLE sliceRest 0 == Arm64.word32OfBytesLE atomRest 0
            | some r =>
                singleRelocRealizesWord protoNewAtom.id
                  (rebindPlAtom1 pl hmacNewFromSliceAtom.id protoNewAtom.id cst32_off40Atom.id protoRoAtom.id)
                  (base + BitVec.ofNat 64 off) off
                  (Arm64.word32OfBytesLE atomRest 0) (Arm64.word32OfBytesLE sliceRest 0) r) =
          (match relocSiteAt hmacNewFromSliceAtom.relocs off with
            | none => Arm64.word32OfBytesLE sliceRest 0 == Arm64.word32OfBytesLE atomRest 0
            | some r =>
                singleRelocRealizesWord hmacNewFromSliceAtom.id pl
                  (base + BitVec.ofNat 64 off) off
                  (Arm64.word32OfBytesLE atomRest 0) (Arm64.word32OfBytesLE sliceRest 0) r) := by
        cases hr : relocSiteAt hmacNewFromSliceAtom.relocs off with
        | none => rfl
        | some r =>
          exact singleRelocRealizesWord_rebindAtom1 pl _ off _ _ r
            (List.all_eq_true.mp hall r (List.mem_of_find?_eq_some hr))
      exact congr (congrArg (· && ·) hword)
        (codeAtomRealizesWords_newFromSlice_rebind pl base (k' + 1) (off + 4) _ _)
termination_by structural n => n

private theorem codeAtomLoaded_newFromSlice_rebind (pl : LinkPlacement) :
    CodeAtomLoaded hmacNewFromSliceAtom pl ⊢
      CodeAtomLoaded protoNewAtom
        (rebindPlAtom1 pl hmacNewFromSliceAtom.id protoNewAtom.id cst32_off40Atom.id protoRoAtom.id) := by
  have hmap : protoNewAtom.relocs = hmacNewFromSliceAtom.relocs.map remapRoSite := by decide
  unfold CodeAtomLoaded
  apply sepExists_elim; intro slice
  apply pure_sepConj_elim_left; intro hreal
  refine Entails.trans ?_ (sepExists_intro _ slice)
  rw [AtomSep.ObjLink.rebindPlAtom1_atomAddr_caller]
  refine pure_sepConj_intro_left ?_ Entails.rfl
  unfold codeAtomRealizesSlice at hreal ⊢
  simp only [AtomSep.ObjLink.rebindPlAtom1_atomAddr_caller, new_bytes_eq,
    Bool.and_eq_true, and_assoc] at hreal ⊢
  rcases hreal with ⟨h1, h2, h3, h4, h5, hwords⟩
  refine ⟨h1, h2, h3, h4, ?_, ?_⟩
  · rw [hmap, List.all_map]; exact h5
  · rw [codeAtomRealizesWords_newFromSlice_rebind pl (pl.atomAddr hmacNewFromSliceAtom.id)]
    exact hwords

/-! ## 2. Callee Spec & Postcondition Bridges -/

private theorem sha256_spec_to_proto {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx : SepProp}
    (F : ShaState → List (BitVec 8) → ShaState) (shaInv : SepProp) (csn : Nat)
    (hcomp : ∀ (stPtr blkPtr : BitVec 64) (dq : Dfrac) (st : ShaState) (bs : List (BitVec 8)),
      AbiCallOk onExit pc ctx (sha256CompressSpec F shaInv stPtr blkPtr dq st bs csn))
    (stPtr blkPtr : BitVec 64) (dqBlk : Dfrac) (st : ShaState) (n : Nat) (bs : List (BitVec 8)) :
    AbiCallOk onExit pc ctx
      (Protocol.DefsSpecsCrypto.sha256CompressBlocksCallSpec F csn shaInv stPtr blkPtr dqBlk st n bs) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  refine Reaches.mono_pre ?_ (hcomp stPtr blkPtr dqBlk st bs rb csn hsp (Nat.le_refl _))
  dsimp only [Protocol.DefsSpecsCrypto.sha256CompressBlocksCallSpec, sha256CompressSpec]
  sep_frame
  rcases hpure with ⟨hx0, hx1, hx2, hn1, hn58, hbs, hal, hst, hblk⟩
  have hxn : rb.x2.toNat = n := by
    rw [hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  exact ⟨hx0, hal, by omega, hx1, by rw [hxn]; exact hbs, by omega, hblk⟩

private theorem memset_spec_to_proto {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx : SepProp}
    (hmemset : ∀ oldBs : List (BitVec 8), AbiCallOk onExit pc ctx (memsetSpec oldBs)) :
    AbiCallOk onExit pc ctx memsetUninitSpec := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [memsetUninitSpec]
  refine reaches_pull_pure_4 fun hnw => ?_
  refine Reaches.mono_pre (P' := AtomSep.ptsToUninit rb.x0 rb.x2.toNat ∗ (ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp 0)) (by sep_perm) ?_
  refine reaches_materialize_uninit fun oldBs hlen => ?_
  refine Reaches.mono_pre ?_ (hmemset oldBs rb 0 hsp (Nat.le_refl _))
  dsimp only [memsetSpec]
  sep_frame

private theorem proto_to_spqr_hmacOwn_nil (F : ShaState → List (BitVec 8) → ShaState)
    (sret : BitVec 64) (key : List (BitVec 8))
    (hsret_al : sret.toNat % 8 = 0) (hsret_bnd : sret.toNat + 152 ≤ 2 ^ 64) :
    Protocol.CryptoHmacInit.HmacSha256Own F (sret + 8#64) key [] ⊢
      HmacSha256Own (sret + 8#64) .full []
        (F sha256IV (hmacIpad F key)) 1 (F sha256IV (hmacOpad F key)) := by
  unfold Protocol.CryptoHmacInit.HmacSha256Own Protocol.CryptoHmacInit.HmacSha256At HmacSha256Own
  apply sepExists_elim; intro tail
  apply pure_sepConj_elim_left; intro ⟨_, hbnd, htail⟩
  refine Entails.trans ?_ (sepExists_intro _ tail)
  have hal8 : (sret + 8#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (b := 2 ^ 64) (by omega)]; omega
  refine pure_sepConj_intro_left ⟨hal8, hbnd, by decide, htail, by decide⟩ ?_
  have hbytes : Protocol.CryptoHmacInit.hmacSha256Bytes F key [] tail =
      HmacSha256Bytes [] tail (F sha256IV (hmacIpad F key)) 1 (F sha256IV (hmacOpad F key)) := by
    unfold Protocol.CryptoHmacInit.hmacSha256Bytes HmacSha256Bytes
    simp [Protocol.CryptoHmacInit.chunks64_of_length_lt]; rfl
  rw [hbytes]; exact Entails.rfl

/-! ## 3. Top-Level `hmac_new_from_slice_atom_ok` -/

/-- `0-sorry` proof of `<Hmac<Sha256> as KeyInit>::new_from_slice` via clone transfer. -/
theorem hmac_new_from_slice_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaState → List (BitVec 8) → ShaState) (shaInv : SepProp)
    (sret keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8)) (compressStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded hmacNewFromSliceAtom pl)
    (hro_iv : ctx ⊢ RODataAtomLoaded cst32_off40Atom pl)
    (hven_mc0 : pl.veneerAt hmacNewFromSliceAtom.id 0x40 = none)
    (hven_c0 : pl.veneerAt hmacNewFromSliceAtom.id 0x74 = none)
    (hven_mc1 : pl.veneerAt hmacNewFromSliceAtom.id 0x88 = none)
    (hven_ms : pl.veneerAt hmacNewFromSliceAtom.id 0xd8 = none)
    (hven_c1 : pl.veneerAt hmacNewFromSliceAtom.id 0x100 = none)
    (hven_c2 : pl.veneerAt hmacNewFromSliceAtom.id 0x140 = none)
    (hven_ci : pl.veneerAt hmacNewFromSliceAtom.id 0x1dc = none)
    (hven_co : pl.veneerAt hmacNewFromSliceAtom.id 0x21c = none)
    (hmemcpy : ∀ (dq : Dfrac) (src : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec dq src))
    (hmemset : ∀ oldBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr extMemsetSym) ctx (memsetSpec oldBs))
    (hcomp : ∀ (stPtr blkPtr : BitVec 64) (dq : Dfrac) (st : ShaState) (bs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr extSha256CompressSym) ctx
        (sha256CompressSpec F shaInv stPtr blkPtr dq st bs compressStackNeed)) :
    AbiCallOk onExit (pl.atomAddr hmacNewFromSliceAtom.id) ctx
      (hmacNewFromSliceSpec F shaInv sret keyPtr dqKey key compressStackNeed) := by
  let pl' := rebindPlAtom1 pl hmacNewFromSliceAtom.id protoNewAtom.id cst32_off40Atom.id protoRoAtom.id
  have hcode' : ctx ⊢ CodeAtomLoaded protoNewAtom pl' :=
    Entails.trans hcode (codeAtomLoaded_newFromSlice_rebind pl)
  have hro' : ctx ⊢ RODataAtomLoaded protoRoAtom pl' :=
    Entails.trans hro_iv (roDataLoaded_cst32_rebind pl)
  have hgen := Protocol.CryptoHmacKeyInit.hmac_new_from_slice_atom_ok_gen (pl := pl')
    F shaInv sret keyPtr dqKey key compressStackNeed hcode' hro'
    (by simp [pl', hven_mc0]) (by simp [pl', hven_c0]) (by simp [pl', hven_mc1])
    (by simp [pl', hven_ms]) (by simp [pl', hven_c1]) (by simp [pl', hven_c2])
    (by simp [pl', hven_ci]) (by simp [pl', hven_co])
    (sha256_spec_to_proto F shaInv compressStackNeed hcomp)
    hmemcpy
    (memset_spec_to_proto hmemset)
  rw [AtomSep.ObjLink.rebindPlAtom1_atomAddr_caller] at hgen
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [hmacNewFromSliceSpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hx1, hx2, hsret_al, hsret_bnd, hkey_bnd, hkey_lt61⟩ => ?_
  refine Reaches.conseq ?_ (fun pc' => ?_) (hgen rb (544 + compressStackNeed) hsp (Nat.le_refl _))
  · dsimp only [Protocol.CryptoHmacInit.hmacNewFromSliceSpecGen]
    sep_frame
    exact ⟨hx0, hx1, hx2, by omega, by omega, hkey_bnd, hkey_lt61⟩
  · dsimp only [Protocol.CryptoHmacInit.hmacNewFromSliceSpecGen]
    sep_frame
    apply sepExists_elim; intro rb'
    refine Entails.trans ?_ (sepExists_intro _ rb')
    sep_rw [proto_to_spqr_hmacOwn_nil F sret key hsret_al hsret_bnd]
    sep_cancel

end LibsignalBinary.Proofs.Spqr.KdfHmac
