/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KdfPure -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto
import LibsignalBinary.Proofs.Protocol.Placement
import GeneratedLean.ProtocolAtoms

/-!
# SPQR v1.6.0 `Hmac<Sha256>::finalize_fixed` (`KdfHmacFin`)

Proves `0-sorry` `AbiCallOk` contract for `<Hmac<Sha256> as FixedOutput>::finalize_fixed`
(`hmacFinalizeFixedAtom`) by `rebindPlSym` clone transfer from the byte+reloc-identical
`Protocol.CryptoHmacInit.hmac_finalize_fixed_atom_ok_gen` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.KdfHmacFin

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  ptsTo ptsToUninit Reaches
  pure_sepConj_elim_left pure_sepConj_intro_left sepExists_elim sepExists_intro
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded rebindPlSym codeAtomLoaded_rebindSym)
open VerifiedLibraries.MuslRust (memsetSpec memsetUninitSpec)
open CryptoGames.HMAC (ShaState sha256IV chunks64 hmacWith)
open LibsignalBinary.Proofs.Spqr.Defs (extMemsetSym extSha256CompressSym reaches_pull_pure_4)
open LibsignalBinary.Proofs.Spqr.KdfPure (
  sha256CompressSpec hmacIpad hmacOpad length_hmacIpad
  HmacSha256Bytes HmacSha256Own
)
open LibsignalBinary.Generated.Spqr (
  rNvYINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256ENtCsc8n3Qfw3Ax5_6digest11FixedOutput14finalize_fixedCs9vWyNfiRYgx_4spqrAtom
)

abbrev hmacFinalizeFixedAtom :=
  rNvYINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256ENtCsc8n3Qfw3Ax5_6digest11FixedOutput14finalize_fixedCs9vWyNfiRYgx_4spqrAtom

/-! ## 1. Reusable `Reaches` & Pure Helpers -/

theorem reaches_of_imp {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P P' : SepProp} {post : BitVec 64 → SepProp}
    (hr : Reaches onExit pc P' post) (himp : P ⊢ P') : Reaches onExit pc P post :=
  Reaches.mono_pre himp hr

theorem reaches_materialize_uninit {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {len : Nat} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ bs : List (BitVec 8), bs.length = len → Reaches onExit pc (ptsTo addr .full bs ∗ P) post) :
    Reaches onExit pc (ptsToUninit addr len ∗ P) post :=
  Reaches.materialize_uninit addr len h

theorem ofNat8_zeroExtend64_of_le {n : Nat} (h : n ≤ 63) :
    (BitVec.ofNat 8 n).zeroExtend 64 = BitVec.ofNat 64 n :=
  (by decide : ∀ k : Fin 64, (BitVec.ofNat 8 k.val).zeroExtend 64 = BitVec.ofNat 64 k.val) ⟨n, by omega⟩

theorem copy32_exact {bs : List (BitVec 8)} (h : bs.length = 32) :
    leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) = bs := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
    Carbon.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
    List.take_of_length_le (by simp [h] : (bs.drop 16).length ≤ 16), List.take_append_drop]

theorem ubfm_ite_dec {α : Sort _} (a b : α) :
    (if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then a else b) = a := rfl

/-! ## 2. `Hmac<Sha256>::finalize_fixed` Specification & Clone-Transfer Proof -/

/-- `AbiSpec` for `<Hmac<Sha256> as FixedOutput>::finalize_fixed(out @ x0, hmac @ x1)`:
writes 32-byte `hmacWith F key (processed ++ pending)` to `outPtr`. -/
@[expose] def hmacFinalizeFixedSpec (F : ShaState → List (BitVec 8) → ShaState)
    (shaInv : SepProp) (outPtr hmacPtr : BitVec 64) (key processed pending : List (BitVec 8))
    (compressStackNeed : Nat) : AbiSpec where
  stackNeed := 144 + compressStackNeed
  pre := fun rb =>
    let innerBlocks := 1 + processed.length / 64
    let innerSt := (chunks64 (hmacIpad F key ++ processed)).foldl F sha256IV
    let opadSt := F sha256IV (hmacOpad F key)
    ⌜rb.x0 = outPtr ∧ rb.x1 = hmacPtr ∧ outPtr.toNat + 32 ≤ 2 ^ 64 ∧
      processed.length % 64 = 0 ∧ pending.length ≤ 63 ∧ 1 + processed.length / 64 < 2 ^ 55⌝ ∗
    shaInv ∗ ptsToUninit outPtr 32 ∗ HmacSha256Own hmacPtr .full pending innerSt innerBlocks opadSt
  post := fun _ _ =>
    shaInv ∗ ptsTo outPtr .full (hmacWith F key (processed ++ pending)) ∗ ptsToUninit hmacPtr 144

theorem hmacFinalizeFixedSpec_frameX16 (F : ShaState → List (BitVec 8) → ShaState)
    (shaInv : SepProp) (outPtr hmacPtr : BitVec 64) (key processed pending : List (BitVec 8)) (csn : Nat) :
    (hmacFinalizeFixedSpec F shaInv outPtr hmacPtr key processed pending csn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem hmacFinalizeFixedSpec_frameX30 (F : ShaState → List (BitVec 8) → ShaState)
    (shaInv : SepProp) (outPtr hmacPtr : BitVec 64) (key processed pending : List (BitVec 8)) (csn : Nat) :
    (hmacFinalizeFixedSpec F shaInv outPtr hmacPtr key processed pending csn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem spqr_to_proto_hmacOwn (F : ShaState → List (BitVec 8) → ShaState)
    (hmacPtr : BitVec 64) (key processed pending : List (BitVec 8))
    (hproc : processed.length % 64 = 0) (hp : pending.length ≤ 63) :
    HmacSha256Own hmacPtr .full pending
      ((chunks64 (hmacIpad F key ++ processed)).foldl F sha256IV)
      (1 + processed.length / 64) (F sha256IV (hmacOpad F key)) ⊢
    Protocol.CryptoHmacInit.HmacSha256Own F hmacPtr key (processed ++ pending) := by
  unfold HmacSha256Own Protocol.CryptoHmacInit.HmacSha256Own Protocol.CryptoHmacInit.HmacSha256At
  apply sepExists_elim; intro tail
  apply pure_sepConj_elim_left; intro ⟨hal, hbnd, _, htail, _⟩
  refine Entails.trans ?_ (sepExists_intro _ tail)
  have hdiv : (processed ++ pending).length / 64 = processed.length / 64 := by
    rw [List.length_append]; omega
  have hmod : (processed ++ pending).length % 64 = pending.length := by
    rw [List.length_append]; omega
  have htake : (processed ++ pending).take (64 * ((processed ++ pending).length / 64)) = processed := by
    rw [hdiv, show 64 * (processed.length / 64) = processed.length by omega,
      List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  have hdrop : (processed ++ pending).drop (64 * ((processed ++ pending).length / 64)) = pending := by
    rw [hdiv, show 64 * (processed.length / 64) = processed.length by omega, List.drop_append_length]
  have hinner : (chunks64 (hmacIpad F key ++ processed)).foldl F sha256IV =
      (chunks64 processed).foldl F (F sha256IV (Protocol.CryptoHmacInit.hmacIpadBlock F key)) := by
    rw [Protocol.CryptoHmacInit.chunks64_append_of_dvd _ _ (by rw [length_hmacIpad]),
      Protocol.CryptoHmacInit.chunks64_exact_one _ (length_hmacIpad F key),
      List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
  refine pure_sepConj_intro_left ⟨by omega, hbnd, by rw [hmod]; exact htail⟩ ?_
  have hbytes : HmacSha256Bytes pending tail
      ((chunks64 (hmacIpad F key ++ processed)).foldl F sha256IV)
      (1 + processed.length / 64) (F sha256IV (hmacOpad F key)) =
      Protocol.CryptoHmacInit.hmacSha256Bytes F key (processed ++ pending) tail := by
    unfold HmacSha256Bytes Protocol.CryptoHmacInit.hmacSha256Bytes
    dsimp only; rw [htake, hdrop, hdiv, hmod, hinner]; rfl
  rw [hbytes]; exact Entails.rfl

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
  refine Reaches.mono_pre (P' := ptsToUninit rb.x0 rb.x2.toNat ∗ (ctx ∗ Carbon.regsOwn rb ∗ Carbon.StackBelow rb.sp 0)) (by sep_perm) ?_
  refine reaches_materialize_uninit fun oldBs hlen => ?_
  refine Reaches.mono_pre ?_ (hmemset oldBs rb 0 hsp (Nat.le_refl _))
  dsimp only [memsetSpec]
  sep_frame

set_option maxRecDepth 2048 in
private theorem fin_bytes_eq :
    hmacFinalizeFixedAtom.bytes = Protocol.CryptoHmacInit.hmacFinalizeFixedAtom.bytes := by rfl

/-- `0-sorry` proof of `<Hmac<Sha256> as FixedOutput>::finalize_fixed` via clone transfer. -/
theorem hmac_finalize_fixed_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (F : ShaState → List (BitVec 8) → ShaState)
    (shaInv : SepProp) (outPtr hmacPtr : BitVec 64)
    (key processed pending : List (BitVec 8)) (compressStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded hmacFinalizeFixedAtom pl)
    (hven_ms : pl.veneerAt hmacFinalizeFixedAtom.id 0x48 = none)
    (hven_c1 : pl.veneerAt hmacFinalizeFixedAtom.id 0x70 = none)
    (hven_c2 : pl.veneerAt hmacFinalizeFixedAtom.id 0xb0 = none)
    (hven_c3 : pl.veneerAt hmacFinalizeFixedAtom.id 0x100 = none)
    (hmemset : ∀ oldBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr extMemsetSym) ctx (memsetSpec oldBs))
    (hcomp : ∀ (stPtr blkPtr : BitVec 64) (dq : Dfrac) (st : ShaState) (bs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr extSha256CompressSym) ctx
        (sha256CompressSpec F shaInv stPtr blkPtr dq st bs compressStackNeed)) :
    AbiCallOk onExit (pl.atomAddr hmacFinalizeFixedAtom.id) ctx
      (hmacFinalizeFixedSpec F shaInv outPtr hmacPtr key processed pending compressStackNeed) := by
  let pl' := rebindPlSym pl hmacFinalizeFixedAtom.id Protocol.CryptoHmacInit.hmacFinalizeFixedAtom.id
  have hcode' : ctx ⊢ CodeAtomLoaded Protocol.CryptoHmacInit.hmacFinalizeFixedAtom pl' :=
    Entails.trans hcode (codeAtomLoaded_rebindSym (hbytes := fin_bytes_eq) (hrelocs := by decide))
  have hgen := Protocol.CryptoHmacInit.hmac_finalize_fixed_atom_ok_gen (pl := pl')
    F shaInv outPtr hmacPtr key (processed ++ pending) compressStackNeed hcode'
    (by simp [pl', hven_ms]) (by simp [pl', hven_c1])
    (by simp [pl', hven_c2]) (by simp [pl', hven_c3])
    (sha256_spec_to_proto F shaInv compressStackNeed hcomp)
    (memset_spec_to_proto hmemset)
  rw [Carbon.ObjLink.rebindPlSym_atomAddr_self] at hgen
  apply AbiCallOk.of_exact_stack; intro rb hsp
  refine Reaches.conseq ?_ (fun pc' => ?_) (hgen rb (144 + compressStackNeed) hsp (Nat.le_refl _))
  · dsimp only [hmacFinalizeFixedSpec, Protocol.CryptoHmacInit.hmacFinalizeFixedSpecGen]
    sep_frame
    · exact ⟨hpure.1, hpure.2.1, by omega, by omega⟩
    · sep_rw [spqr_to_proto_hmacOwn F hmacPtr key processed pending hpure.2.2.2.1 hpure.2.2.2.2.1]
      sep_cancel
  · dsimp only [hmacFinalizeFixedSpec, Protocol.CryptoHmacInit.hmacFinalizeFixedSpecGen]
    sep_frame
    apply sepExists_elim; intro rb'
    refine Entails.trans ?_ (sepExists_intro _ rb')
    sep_cancel

end LibsignalBinary.Proofs.Spqr.KdfHmacFin
