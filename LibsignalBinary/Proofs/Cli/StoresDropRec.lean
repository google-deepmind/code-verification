/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import

import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5StoresDropRec1Decomp
import GeneratedLean.VDec.CliV5StoresDropRec2Decomp
import GeneratedLean.VDec.CliV5StoresDropRec3Decomp
import GeneratedLean.VDec.CliV5StoresDropRec4Decomp
import GeneratedLean.VDec.CliV5StoresDropRec5Decomp

/-!
# `libsignal_cli` Record & Message `drop_glue` Contracts (`Cli.StoresDropRec`)

Proves `0-sorry` `AbiCallOk` contracts for `drop_glue<kem::KeyPair>` (`19i`),
`drop_glue<PreKeyRecord>` (`19i`), `drop_glue<KyberPreKeyRecord>` (`24i`),
`drop_glue<SignalMessage>` (`30i`), and `drop_glue<PreKeySignalMessage>` (`41i`) in
`LibsignalBinary` using ProofLib V5 (`MidProg` / `Arm64ProgLinked`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.StoresDropRec

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Entails ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  bupd_mono bupd_frame_r pure_sepConj_elim_left pure_sepConj_intro_left sepExists_elim
)
open AtomSep.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded)
open CryptoGames.LibsignalSession (SignalMessage)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.RecordCodecs (SignedPreKeyRecordStructure)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustBoxSliceOwn OptBoxSliceOwn RustVecU8Own PublicKeyAt IdentityKeyAt KemKeyPairOwn
  PreKeyRecordOwn SignalMessageOwn
)
open LibsignalBinary.Proofs.Cli.ParseDefs (SignedPreKeyRecordStructureOwn)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  OptPreKeyIdAt OptKyberPayloadOwn PreKeySignalMessageOwn
  CliStoresDropPlacement CliStoresDropLoadedCtx
  cliDropGlueKemKeyPairAtom cliDropGluePreKeyRecordAtom cliDropGlueKyberPreKeyRecordAtom
  cliDropGlueSignalMessageAtom cliDropGluePreKeySignalMessageAtom
  freeBlockNoRefundSpec dealloc_no_refund_in_runtime_ctx uninit_of_vecHdr24 uninit_of_pair16
)
open VerifiedLibraries.RustStd (rustDeallocSym)

open ProofLib.Arm64.V5
open ProofLib.Core.V5
open ProofLib.Arm64.V4
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec matchGprList)
open ProofLib.V4
open GeneratedLean.VDec.CliV5StoresDropRec1Decomp (
  cliStoresDropRec1_ccTable cliStoresDropRec1_hints cliStoresDropRec1_l2 cliStoresDropRec1_lowerSoundWith
)
open GeneratedLean.VDec.CliV5StoresDropRec2Decomp (
  cliStoresDropRec2_ccTable cliStoresDropRec2_hints cliStoresDropRec2_l2 cliStoresDropRec2_lowerSoundWith
)
open GeneratedLean.VDec.CliV5StoresDropRec3Decomp (
  cliStoresDropRec3_ccTable cliStoresDropRec3_hints cliStoresDropRec3_l2 cliStoresDropRec3_lowerSoundWith
)
open GeneratedLean.VDec.CliV5StoresDropRec4Decomp (
  cliStoresDropRec4_ccTable cliStoresDropRec4_hints cliStoresDropRec4_l2 cliStoresDropRec4_lowerSoundWith
)
open GeneratedLean.VDec.CliV5StoresDropRec5Decomp (
  cliStoresDropRec5_ccTable cliStoresDropRec5_hints cliStoresDropRec5_l2 cliStoresDropRec5_lowerSoundWith
)

/-! ## Private `ptsToUninit`, `bupd`, & Ownership Unpack Helpers -/

private theorem sepExists_l {α : Type} {Φ : α → SepProp} {R Q : SepProp}
    (h : ∀ x, (Φ x ∗ R) ⊢ Q) : ((∃ₛ x, Φ x) ∗ R) ⊢ Q :=
  ProofLib.Core.V5.entails_unpack_exists_left (L := AtomSep.IPM.instIpmLogicAtomSep) h

private theorem bupd_uninit_merge {a b : BitVec 64} {m n k : Nat}
    (haddr : a + BitVec.ofNat 64 m = b) (hsum : m + n = k) :
    (|==> ptsToUninit a m ∗ |==> ptsToUninit b n) ⊢ |==> ptsToUninit a k :=
  Entails.trans (AtomSep.bupd_sep_pair (Entails.refl _) (Entails.refl _))
    (bupd_mono (AtomSep.IPM.EnvsEntails.ptsToUninit_merge_entails haddr hsum))

private theorem uninit_of_ptsTo_len (p : BitVec 64) {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = n) : ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  subst hlen; exact AtomSep.ptsTo_uninit_of_full p bs

private theorem uninit_of_vec_data (bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hle : bs.length ≤ cap) :
    (ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
      |==> ptsToUninit bufPtr cap :=
  Entails.trans (AtomSep.sepConj_mono_left _ (AtomSep.ptsTo_uninit_of_full bufPtr bs))
    (Entails.trans (bupd_frame_r _ _)
      (bupd_mono (AtomSep.IPM.EnvsEntails.ptsToUninit_merge_entails rfl (by omega))))

private theorem uninit_of_vecHdr24_at (p w0 w1 w2 : BitVec 64) {p1 p2 : BitVec 64}
    (h1 : p + 8#64 = p1) (h2 : p + 16#64 = p2) :
    (ptsToU64 p .full w0 ∗ ptsToU64 p1 .full w1 ∗ ptsToU64 p2 .full w2) ⊢ |==> ptsToUninit p 24 := by
  subst h1 h2; exact uninit_of_vecHdr24 p w0 w1 w2

private theorem uninit_of_pair16_at (p w0 w1 : BitVec 64) {p1 : BitVec 64}
    (h1 : p + 8#64 = p1) :
    (ptsToU64 p .full w0 ∗ ptsToU64 p1 .full w1) ⊢ |==> ptsToUninit p 16 := by
  subst h1; exact uninit_of_pair16 p w0 w1

private theorem uninit_of_niche_tail (p w0 : BitVec 64) (tail : List (BitVec 8)) {n : Nat}
    (htail : tail.length + 8 = n) :
    (ptsToU64 p .full w0 ∗ ptsTo (p + 8#64) .full tail) ⊢ |==> ptsToUninit p n :=
  Entails.trans (AtomSep.sepConj_mono (AtomSep.ptsToU64_to_uninit p w0)
    (AtomSep.ptsTo_uninit_of_full (p + 8#64) tail))
    (bupd_uninit_merge (m := 8) (n := tail.length) rfl (by omega))

private theorem uninit_of_u32_pad4 (p : BitVec 64) (idx : BitVec 32) {pad : List (BitVec 8)}
    (hpad : pad.length = 4) :
    (ptsToU32 p .full idx ∗ ptsTo (p + 4#64) .full pad) ⊢ |==> ptsToUninit p 8 :=
  Entails.trans (AtomSep.sepConj_mono (AtomSep.ptsToU32_to_uninit p idx)
    (uninit_of_ptsTo_len (p + 4#64) hpad)) (bupd_uninit_merge (m := 4) (n := 4) rfl rfl)

private theorem uninit_of_u32_u32_u8_pad7 (p : BitVec 64) (a b : BitVec 32) (c : BitVec 8)
    {pad : List (BitVec 8)} (hpad : pad.length = 7) :
    (ptsToU32 p .full a ∗ ptsToU32 (p + 4#64) .full b ∗
      ptsToU8 (p + 8#64) .full c ∗ ptsTo (p + 9#64) .full pad) ⊢ |==> ptsToUninit p 16 := by
  have h8 : (ptsToU8 (p + 8#64) .full c ∗ ptsTo (p + 9#64) .full pad) ⊢ |==> ptsToUninit (p + 8#64) 8 :=
    Entails.trans (AtomSep.sepConj_mono (AtomSep.ptsTo_uninit_of_full (p + 8#64) [c])
      (uninit_of_ptsTo_len (p + 9#64) hpad)) (bupd_uninit_merge (m := 1) (n := 7) (by bv_omega) rfl)
  have h4 : (ptsToU32 p .full a ∗ ptsToU32 (p + 4#64) .full b) ⊢ |==> ptsToUninit p 8 :=
    Entails.trans (AtomSep.sepConj_mono (AtomSep.ptsToU32_to_uninit p a)
      (AtomSep.ptsToU32_to_uninit (p + 4#64) b)) (bupd_uninit_merge (m := 4) (n := 4) rfl rfl)
  exact Entails.trans (by sep_perm)
    (Entails.trans (AtomSep.sepConj_mono h4 h8) (bupd_uninit_merge (m := 8) (n := 8) rfl rfl))

private theorem uninit_of_opt_pre_key_id (p : BitVec 64) (opt : Option (BitVec 32)) :
    OptPreKeyIdAt p .full opt ⊢ |==> ptsToUninit p 8 := by
  cases opt with
  | none =>
    dsimp only [OptPreKeyIdAt]
    exact sepExists_elim fun _ => pure_sepConj_elim_left fun ⟨_, hlen⟩ => uninit_of_u32_pad4 p 0#32 hlen
  | some id =>
    dsimp only [OptPreKeyIdAt]
    exact pure_sepConj_elim_left fun _ => Entails.trans
      (AtomSep.sepConj_mono (AtomSep.ptsToU32_to_uninit p 1#32) (AtomSep.ptsToU32_to_uninit (p + 4#64) id))
      (bupd_uninit_merge (m := 4) (n := 4) rfl rfl)

private theorem uninit_of_public_key (p : BitVec 64) (pk : CryptoGames.LibsignalSession.PublicKey) :
    PublicKeyAt p .full pk ⊢ |==> ptsToUninit p 32 := by
  dsimp only [PublicKeyAt]; exact pure_sepConj_elim_left fun _ => uninit_of_ptsTo_len p (by simp)

private theorem uninit_of_identity_key (p : BitVec 64) (ik : CryptoGames.LibsignalSession.IdentityKey) :
    IdentityKeyAt p .full ik ⊢ |==> ptsToUninit p 32 := by
  dsimp only [IdentityKeyAt, PublicKeyAt]; exact pure_sepConj_elim_left fun _ => uninit_of_ptsTo_len p (by simp)

private theorem bupd_step {P A B R Q : SepProp}
    (hupd : A ⊢ |==> B) (hperm : P ⊢ A ∗ R) (hcont : (B ∗ R) ⊢ Q) : P ⊢ |==> Q :=
  Entails.trans hperm (Entails.trans (AtomSep.sepConj_mono_left R hupd)
    (Entails.trans (bupd_frame_r B R) (bupd_mono hcont)))

private theorem entails_upd_frame {P A B R Q : SepProp}
    (hupd : A ⊢ |==> B) (hperm : P ⊢ A ∗ R) (hnext : (|==> B ∗ R) ⊢ Q) : P ⊢ Q :=
  Entails.trans hperm (Entails.trans (AtomSep.sepConj_mono_left R hupd) hnext)

private theorem entails_merge_bupd {P R Q : SepProp} (a b : BitVec 64) (m n : Nat) {k : Nat}
    (haddr : a + BitVec.ofNat 64 m = b) (hsum : m + n = k)
    (hperm : P ⊢ (|==> ptsToUninit a m ∗ |==> ptsToUninit b n) ∗ R)
    (hcont : (|==> ptsToUninit a k ∗ R) ⊢ Q) : P ⊢ Q :=
  Entails.trans hperm (Entails.trans (AtomSep.sepConj_mono_left R (bupd_uninit_merge haddr hsum)) hcont)

private theorem unpack_vec_l {block : BitVec 64 → Nat → SepProp} (hdrPtr : BitVec 64)
    (bs : List (BitVec 8)) {P R Q : SepProp}
    (hperm : P ⊢ RustVecU8Own block hdrPtr .full bs ∗ R)
    (h : ∀ (cap : Nat) (bufPtr : BitVec 64),
      hdrPtr.toNat + 24 ≤ 2 ^ 64 → bs.length ≤ cap → cap < 2 ^ 63 →
      bufPtr ≠ 0#64 → bufPtr.toNat + cap ≤ 2 ^ 64 →
      ((ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
        ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        if cap = 0 then AtomSep.emp else
          ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
          block bufPtr cap) ∗ R) ⊢ Q) : P ⊢ Q := by
  refine Entails.trans hperm ?_; dsimp only [RustVecU8Own]
  refine sepExists_l fun cap => sepExists_l fun bufPtr => ?_
  rw [AtomSep.sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5⟩ => ?_
  simpa only [↓reduceIte] using h cap bufPtr h1 h2 h3 h4 h5

private theorem unpack_box_l {block : BitVec 64 → Nat → SepProp} (hdrPtr : BitVec 64)
    (bs : List (BitVec 8)) {P R Q : SepProp}
    (hperm : P ⊢ RustBoxSliceOwn block hdrPtr .full bs ∗ R)
    (h : ∀ (bufPtr : BitVec 64),
      hdrPtr.toNat + 16 ≤ 2 ^ 64 → bs.length < 2 ^ 63 →
      bufPtr ≠ 0#64 → bufPtr.toNat + bs.length ≤ 2 ^ 64 →
      ((ptsToU64 hdrPtr .full bufPtr ∗ ptsToU64 (hdrPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
        if bs.length = 0 then AtomSep.emp else ptsTo bufPtr .full bs ∗ block bufPtr bs.length) ∗ R) ⊢ Q) : P ⊢ Q := by
  refine Entails.trans hperm ?_; dsimp only [RustBoxSliceOwn]
  refine sepExists_l fun bufPtr => ?_
  rw [AtomSep.sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4⟩ => ?_
  simpa only [↓reduceIte] using h bufPtr h1 h2 h3 h4

private theorem unpack_opt_box_none {block : BitVec 64 → Nat → SepProp} (hdrPtr : BitVec 64)
    {P R Q : SepProp} (hperm : P ⊢ OptBoxSliceOwn block hdrPtr .full none ∗ R)
    (h : ∀ (tail : List (BitVec 8)), hdrPtr.toNat + 16 ≤ 2 ^ 64 → tail.length = 8 →
      ((ptsToU64 hdrPtr .full 0#64 ∗ ptsTo (hdrPtr + 8#64) .full tail) ∗ R) ⊢ Q) : P ⊢ Q := by
  refine Entails.trans hperm ?_; dsimp only [OptBoxSliceOwn]
  refine sepExists_l fun tail => ?_
  rw [AtomSep.sepConj_assoc]; exact pure_sepConj_elim_left fun ⟨h1, h2⟩ => h tail h1 h2

/-! ## Shared V5 Polymorphic `__rust_dealloc` & Single-Atom Linking Helper -/

private def freeAnyNoRefundSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail freeSN : Nat) : AbiSpec where
  stackNeed := freeSN
  pre := fun rb =>
    ⌜rb.x0 ≠ 0#64⌝ ∗ ptsToUninit rb.x0 rb.x1.toNat ∗ block rb.x0 rb.x1.toNat ∗ heap physAvail slotsAvail
  post := fun _ _ => heap physAvail slotsAvail

private theorem freeAnyNoRefund_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (physAvail slotsAvail freeSN : Nat)
    (hdealloc : ∀ (ptr : BitVec 64) (req : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockNoRefundSpec heap block ptr req physAvail slotsAvail freeSN)) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeAnyNoRefundSpec heap block physAvail slotsAvail freeSN) := by
  intro rb0 stackCap hsp0 hcap
  refine AtomSep.Reaches.mono_pre ?_ (hdealloc rb0.x0 rb0.x1.toNat rb0 stackCap hsp0 hcap)
  dsimp only [freeAnyNoRefundSpec, freeBlockNoRefundSpec]
  have hpre :
      (⌜rb0.x0 ≠ 0#64⌝ ∗ ptsToUninit rb0.x0 rb0.x1.toNat ∗ block rb0.x0 rb0.x1.toNat ∗ heap physAvail slotsAvail) ⊢
      (⌜rb0.x0 = rb0.x0 ∧ rb0.x0 ≠ 0#64⌝ ∗ ptsToUninit rb0.x0 rb0.x1.toNat ∗ block rb0.x0 rb0.x1.toNat ∗ heap physAvail slotsAvail) :=
    pure_sepConj_elim_left fun hne => pure_sepConj_intro_left ⟨rfl, hne⟩ (Entails.refl _)
  exact AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ hpre))

private def deallocPre (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pa sa : Nat) : List (BitVec 64) → SepProp
  | [ptr, sz, _] => ⌜ptr ≠ 0#64⌝ ∗ ptsToUninit ptr sz.toNat ∗ block ptr sz.toNat ∗ heap pa sa
  | _ => ⌜False⌝

private def deallocPost (heap : Nat → Nat → SepProp) (pa sa : Nat) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | _, _ => heap pa sa

private abbrev deallocV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 1 3 0 (deallocPre heap block pa sa) (deallocPost heap pa sa)

private def dropExt (pl : LinkPlacement) (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (pa sa : Nat) : Arm64EnvCtx :=
  (Arm64EnvCtx.empty (fun s => if s == 0 then pl.symAddr rustDeallocSym else pl.atomAddr atom.id) ccTable).withCall
    0 1 (deallocV4Spec heap block pa sa)

private def dropProg (fn : V4Fn) (hints : Arm64AtomHints) : MidProg :=
  MidProg.add MidProg.empty 1 { fn := fn, cc := 0, abPred := FrameChunksAbLayout hints.frameSize hints.chunks }

private abbrev dropStackOf (freeSN : Nat) : SymId → Nat :=
  fun s => if s == 0 then freeSN else 32 + freeSN

private theorem dropExt_hasCall (pl : LinkPlacement) (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (pa sa : Nat) :
    (dropExt pl atom ccTable heap block pa sa).calls 0 1 (deallocV4Spec heap block pa sa) :=
  Arm64EnvCtx.withCall_hasCall_self _ _ _ _

private abbrev dropWpBlk (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (hints : Arm64AtomHints) (fn : V4Fn)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pa sa outSize : Nat) (selfPtr : BitVec 64) (ab : AllocaId → BitVec 64) :
    BlockId → List Val → SepProp :=
  wpBlockTerm (progArch arm64V4Arch .erased (dropProg fn hints)
      (dropExt pl atom ccTable heap block pa sa) { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased (dropExt pl atom ccTable heap block pa sa) { tlsBase := 0#64 } fn ab
    (fun rets => |==> (AtomSep.emp ∗ matchGprList 0 rets (fun _ => ptsToUninit selfPtr outSize ∗ heap pa sa)))
    (fun rets => |==> (AtomSep.emp ∗ matchGprList 0 rets (fun _ => ptsToUninit selfPtr outSize ∗ heap pa sa)))
    (fun o _ => onExit o)

private theorem bupd_dealloc_box {P F : SepProp} {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp} {pa sa req : Nat} {bufPtr sz align : BitVec 64}
    (bs : List (BitVec 8)) (hne : bufPtr ≠ 0#64) (hlen : bs.length = req) (hsz : req = sz.toNat)
    (hperm : P ⊢ (ptsTo bufPtr .full bs ∗ block bufPtr req ∗ heap pa sa) ∗ F) :
    P ⊢ |==> (deallocPre heap block pa sa [bufPtr, sz, align] ∗ F) := by
  dsimp only [deallocPre]; subst hsz
  refine bupd_step (uninit_of_ptsTo_len bufPtr hlen) (Entails.trans hperm (by sep_perm)) ?_
  exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono_left F (pure_sepConj_intro_left hne (Entails.refl _)))

private theorem bupd_dealloc_vec {P F : SepProp} {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp} {pa sa cap : Nat} {bufPtr sz align : BitVec 64}
    (bs : List (BitVec 8)) (hne : bufPtr ≠ 0#64) (hle : bs.length ≤ cap) (hsz : cap = sz.toNat)
    (hperm : P ⊢ (ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
      block bufPtr cap ∗ heap pa sa) ∗ F) :
    P ⊢ |==> (deallocPre heap block pa sa [bufPtr, sz, align] ∗ F) := by
  dsimp only [deallocPre]; subst hsz
  refine bupd_step (uninit_of_vec_data bufPtr sz.toNat bs hle) (Entails.trans hperm (by sep_perm)) ?_
  exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono_left F (pure_sepConj_intro_left hne (Entails.refl _)))

private theorem bupd_finish_1 {P : SepProp} {heap : Nat → Nat → SepProp}
    {selfPtr : BitVec 64} {outSize pa sa : Nat}
    (hperm : P ⊢ |==> ptsToUninit selfPtr outSize ∗ heap pa sa) :
    P ⊢ |==> (AtomSep.emp ∗ matchGprList 0 [] (fun _ => ptsToUninit selfPtr outSize ∗ heap pa sa)) := by
  dsimp only [matchGprList]; exact bupd_step (Entails.refl _) hperm (by sep_perm)

private theorem abiCallOk_of_dealloc_only_fn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc) (hints : Arm64AtomHints) (fn : V4Fn)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (freeSN pa sa outSize : Nat) (selfPtr : BitVec 64) (ownProp : SepProp)
    (hcc0 : ccTable.lookup 0 = some (aapcs64CallConv 1 0 0 0 false))
    (hcc1 : ccTable.lookup 1 = some (aapcs64CallConv 3 0 0 0 false))
    (hframe : hints.frameSize = 32)
    (hcallees : hints.callees = [{
      sym := 0, target := .sym rustDeallocSym false, addend := 0,
      ccId := 1, stackNeed := 0, flavor := .sysv, preserveDRegs := [] }])
    (hallocas : fn.allocas = [])
    (hpl : CliStoresDropPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hdealloc : ∀ (ptr : BitVec 64) (req : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockNoRefundSpec heap block ptr req pa sa freeSN))
    (hLowerWith : ∀ (envCtx : Arm64EnvCtx),
      ctx ⊢ CodeAtomLoaded atom pl → ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded atom pl →
      (∀ d ∈ hints.callees, (fun _ => freeSN) d ≤ freeSN) →
      (∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
          (sig : AtomSep.ABI.V2.CallSig) (spec : V4CallSpec SepProp),
        desc ∈ hints.callees → ccTable.lookup desc.ccId = some calleeCc →
        callConvToCallSig? calleeCc freeSN desc.flavor = some sig →
        envCtx.calls desc.sym desc.ccId spec →
        pl.isUndefWeakTarget desc.target = false ∧
          ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
            (V4CallSpec.toCallSpec sig spec)) →
      Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr atom.id) ctx envCtx
        (aapcs64CallConv 1 0 0 0 false) (hints.frameSize + freeSN) .sysv
        (FrameChunksAbLayout hints.frameSize hints.chunks) fn)
    (hWp : ∀ (ab : AllocaId → BitVec 64),
      (ownProp ∗ heap pa sa) ⊢
        dropWpBlk onExit pl atom ccTable hints fn heap block pa sa outSize selfPtr ab fn.entry [.int .w64 selfPtr]) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      { stackNeed := 32 + freeSN
        pre := fun rb => ⌜rb.x0 = selfPtr⌝ ∗ ownProp ∗ heap pa sa
        post := fun _ _ => ptsToUninit selfPtr outSize ∗ heap pa sa } := by
  let ext := dropExt pl atom ccTable heap block pa sa
  let P := dropProg fn hints
  let stackOf := dropStackOf freeSN
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (arm64ExtSound_empty _ ccTable stackOf)
      hcc1 (Nat.le_refl freeSN) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
      (freeAnyNoRefund_ok heap block pa sa freeSN hdealloc)
  have hVen : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded atom pl :=
    Entails.trans (by sep_cancel) (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers atom.id))
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) hcc0 fun envCtx _ _ _ hCalls => ?_
    have hlo := hLowerWith envCtx hcode hVen (fun _ _ => Nat.le_refl _) fun desc calleeCc sig spec hmem hlu hsig hc => by
      rw [hcallees] at hmem; simp only [List.mem_singleton] at hmem; subst hmem
      refine ⟨rfl, ?_⟩
      have haddr : pl.resolveTarget (.sym rustDeallocSym false) 0 = ext.symAddr 0 := by
        change pl.symAddr rustDeallocSym + BitVec.ofInt 64 0 = pl.symAddr rustDeallocSym; bv_omega
      rw [haddr]; exact hCalls 0 1 calleeCc sig spec hlu hsig hc
    have hst : hints.frameSize + freeSN = stackOf 1 := by simp [hframe, stackOf, dropStackOf]
    have ha1 : pl.atomAddr atom.id = ext.symAddr 1 := rfl
    rwa [hst, ha1] at hlo
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 1) (ccId := 0) (nArgs := 1) (nRets := 0)
    hLinked hcc0 (Nat.le_refl _)
    (fun xs => match xs with | [x0] => ⌜x0 = selfPtr⌝ ∗ ownProp ∗ heap pa sa | _ => ⌜False⌝)
    (fun _ _ => ptsToUninit selfPtr outSize ∗ heap pa sa)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs hxs; rcases xs with _ | ⟨x0, _ | _⟩ <;> simp at hxs
  refine Entails.trans (show (ctx ∗ ⌜x0 = selfPtr⌝ ∗ ownProp ∗ heap pa sa) ⊢
    (⌜x0 = selfPtr⌝ ∗ ownProp ∗ heap pa sa) by sep_cancel) ?_
  refine pure_sepConj_elim_left fun hx0 => ?_; subst hx0
  prog_inline; intro ab _; dsimp only [List.map, P, ext]
  rw [hallocas]; dsimp only [midAllocaRes, midAllocaResAux]
  change (ownProp ∗ heap pa sa) ∗ AtomSep.emp ⊢ _
  rw [AtomSep.sepConj_emp]; exact hWp ab

/-! ## Local V5 Field-Drop Tactics -/

set_option hygiene false in
local macro "v5_drop_vec_step" "(" vecPtr:term "," p1:term "," p2:term "," bs:term "," n0:num "," restF:term "," kDone:tactic ")" : tactic => `(tactic| {
  refine unpack_vec_l $vecPtr $bs (by sep_frame; exact Entails.rfl) fun cap buf _ hle hlt hne _ => ?_
  try rw [show $vecPtr + 8#64 = $p1 by bv_omega]
  try rw [show $vecPtr + 16#64 = $p2 by bv_omega]
  by_cases hc : cap = 0
  · subst hc; simp only [↓reduceIte, AtomSep.sepConj_emp]
    prog_enter; prog_steps $n0
    refine entails_upd_frame (uninit_of_vecHdr24_at $vecPtr 0#64 buf (BitVec.ofNat 64 ($bs).length)
      (p1 := $p1) (p2 := $p2) (by bv_omega) (by bv_omega)) (by sep_perm) ?_; $kDone
  · simp only [hc, ↓reduceIte]
    prog_enter; prog_steps_block; prog_branch; prog_enter; prog_steps_block
    refine wpProgOps_call_ext_gpr0_bupd (xs := [buf, BitVec.ofNat 64 cap, 1#64])
      (F := ptsToU64 $vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 $p1 .full buf ∗
            ptsToU64 $p2 .full (BitVec.ofNat 64 ($bs).length) ∗ $restF)
      rfl (dropExt_hasCall ..) rfl rfl ?_ ?_
    · exact bupd_dealloc_vec $bs hne hle (by rw [BitVec.toNat_ofNat]; omega) (by sep_perm)
    · dsimp only [deallocPost]; prog_steps 1; prog_term
      refine entails_upd_frame (uninit_of_vecHdr24_at $vecPtr (BitVec.ofNat 64 cap) buf
        (BitVec.ofNat 64 ($bs).length) (p1 := $p1) (p2 := $p2) (by bv_omega) (by bv_omega))
        (by sep_perm) ?_; $kDone })

set_option hygiene false in
local macro "v5_drop_vec_tail" "(" vecPtr:term "," p1:term "," p2:term "," bs:term "," restF:term "," kDone:tactic ")" : tactic => `(tactic| {
  refine unpack_vec_l $vecPtr $bs (by sep_frame; exact Entails.rfl) fun cap buf _ hle hlt hne _ => ?_
  try rw [show $vecPtr + 8#64 = $p1 by bv_omega]
  try rw [show $vecPtr + 16#64 = $p2 by bv_omega]
  by_cases hc : cap = 0
  · subst hc; simp only [↓reduceIte, AtomSep.sepConj_emp]
    prog_enter; prog_steps
    refine entails_upd_frame (uninit_of_vecHdr24_at $vecPtr 0#64 buf (BitVec.ofNat 64 ($bs).length)
      (p1 := $p1) (p2 := $p2) (by bv_omega) (by bv_omega)) (by sep_perm) ?_; $kDone
  · simp only [hc, ↓reduceIte]
    prog_enter; prog_steps; prog_branch; prog_enter; prog_steps
    refine wpProgTerm_tailCall_ext_gpr0_bupd (xs := [buf, BitVec.ofNat 64 cap, 1#64])
      (F := ptsToU64 $vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 $p1 .full buf ∗
            ptsToU64 $p2 .full (BitVec.ofNat 64 ($bs).length) ∗ $restF)
      rfl (dropExt_hasCall ..) rfl rfl ?_ ?_
    · exact bupd_dealloc_vec $bs hne hle (by rw [BitVec.toNat_ofNat]; omega) (by sep_perm)
    · dsimp only [deallocPost]
      refine entails_upd_frame (uninit_of_vecHdr24_at $vecPtr (BitVec.ofNat 64 cap) buf
        (BitVec.ofNat 64 ($bs).length) (p1 := $p1) (p2 := $p2) (by bv_omega) (by bv_omega))
        (by sep_perm) ?_; $kDone })

set_option hygiene false in
local macro "v5_drop_box_step" "(" boxPtr:term "," p1:term "," bs:term "," n0:num "," restF:term "," kDone:tactic ")" : tactic => `(tactic| {
  refine unpack_box_l $boxPtr $bs (by sep_frame; exact Entails.rfl) fun buf _ hlt hne _ => ?_
  try rw [show $boxPtr + 8#64 = $p1 by bv_omega]
  by_cases hl : ($bs).length = 0
  · simp only [hl, ↓reduceIte, AtomSep.sepConj_emp]
    prog_enter; prog_steps $n0
    refine entails_upd_frame (uninit_of_pair16_at $boxPtr buf 0#64 (p1 := $p1) (by bv_omega))
      (by sep_perm) ?_; $kDone
  · simp only [hl, ↓reduceIte]
    prog_enter; prog_steps_block; prog_branch; prog_enter; prog_steps_block
    refine wpProgOps_call_ext_gpr0_bupd (xs := [buf, BitVec.ofNat 64 ($bs).length, 1#64])
      (F := ptsToU64 $boxPtr .full buf ∗ ptsToU64 $p1 .full (BitVec.ofNat 64 ($bs).length) ∗ $restF)
      rfl (dropExt_hasCall ..) rfl rfl ?_ ?_
    · exact bupd_dealloc_box $bs hne rfl (by rw [BitVec.toNat_ofNat]; omega) (by sep_perm)
    · dsimp only [deallocPost]; prog_steps 1; prog_term
      refine entails_upd_frame (uninit_of_pair16_at $boxPtr buf (BitVec.ofNat 64 ($bs).length)
        (p1 := $p1) (by bv_omega)) (by sep_perm) ?_; $kDone })

set_option hygiene false in
local macro "v5_drop_box_tail" "(" boxPtr:term "," p1:term "," bs:term "," restF:term "," kDone:tactic ")" : tactic => `(tactic| {
  refine unpack_box_l $boxPtr $bs (by sep_frame; exact Entails.rfl) fun buf _ hlt hne _ => ?_
  try rw [show $boxPtr + 8#64 = $p1 by bv_omega]
  by_cases hl : ($bs).length = 0
  · simp only [hl, ↓reduceIte, AtomSep.sepConj_emp]
    prog_enter; prog_steps
    refine entails_upd_frame (uninit_of_pair16_at $boxPtr buf 0#64 (p1 := $p1) (by bv_omega))
      (by sep_perm) ?_; $kDone
  · simp only [hl, ↓reduceIte]
    prog_enter; prog_steps; prog_branch; prog_enter; prog_steps
    refine wpProgTerm_tailCall_ext_gpr0_bupd (xs := [buf, BitVec.ofNat 64 ($bs).length, 1#64])
      (F := ptsToU64 $boxPtr .full buf ∗ ptsToU64 $p1 .full (BitVec.ofNat 64 ($bs).length) ∗ $restF)
      rfl (dropExt_hasCall ..) rfl rfl ?_ ?_
    · exact bupd_dealloc_box $bs hne rfl (by rw [BitVec.toNat_ofNat]; omega) (by sep_perm)
    · dsimp only [deallocPost]
      refine entails_upd_frame (uninit_of_pair16_at $boxPtr buf (BitVec.ofNat 64 ($bs).length)
        (p1 := $p1) (by bv_omega)) (by sep_perm) ?_; $kDone })

set_option hygiene false in
local macro "v5_drop_opt_box_step" "(" optPtr:term "," p1:term "," optVal:ident "," restF:term "," kDone:tactic ")" : tactic => `(tactic| {
  cases $optVal:ident with
  | none =>
    refine unpack_opt_box_none $optPtr (by sep_frame; exact Entails.rfl) fun tail _ htail => ?_
    prog_enter; prog_steps 4
    refine entails_upd_frame (uninit_of_niche_tail $optPtr 0#64 tail (n := 16) (by omega)) (by sep_perm) ?_
    $kDone
  | some bsOpt =>
    dsimp only [OptBoxSliceOwn]
    refine unpack_box_l $optPtr bsOpt (by sep_frame; exact Entails.rfl) fun buf _ hlt hne _ => ?_
    try rw [show $optPtr + 8#64 = $p1 by bv_omega]
    by_cases hl : bsOpt.length = 0
    · simp only [hl, ↓reduceIte, AtomSep.sepConj_emp]
      prog_enter; prog_steps_block; prog_branch; prog_enter; prog_steps 4
      refine entails_upd_frame (uninit_of_pair16_at $optPtr buf 0#64 (p1 := $p1) (by bv_omega))
        (by sep_perm) ?_; $kDone
    · simp only [hl, ↓reduceIte]
      prog_enter; prog_steps_block; prog_branch
      prog_enter; prog_steps_block; prog_branch; prog_enter; prog_steps_block
      refine wpProgOps_call_ext_gpr0_bupd (xs := [buf, BitVec.ofNat 64 bsOpt.length, 1#64])
        (F := ptsToU64 $optPtr .full buf ∗ ptsToU64 $p1 .full (BitVec.ofNat 64 bsOpt.length) ∗ $restF)
        rfl (dropExt_hasCall ..) rfl rfl ?_ ?_
      · exact bupd_dealloc_box bsOpt hne rfl (by rw [BitVec.toNat_ofNat]; omega) (by sep_perm)
      · dsimp only [deallocPost]; prog_steps 1; prog_term
        refine entails_upd_frame (uninit_of_pair16_at $optPtr buf (BitVec.ofNat 64 bsOpt.length)
          (p1 := $p1) (by bv_omega)) (by sep_perm) ?_; $kDone })

/-! ## 1. `drop_glue<kem::KeyPair>` (`cliDropGlueKemKeyPairAtom`, `19i`, `32` B) -/

@[expose] def dropGlueKemKeyPairSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (ek dk : List (BitVec 8)) (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + freeStackNeed
  pre := fun rb => ⌜rb.x0 = selfPtr⌝ ∗ KemKeyPairOwn block selfPtr .full ek dk ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit selfPtr 32 ∗ heap physAvail slotsAvail

#derive_abi_frames dropGlueKemKeyPairSpec

theorem cli_drop_glue_kem_key_pair_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (freeSN : Nat)
    (selfPtr : BitVec 64) (ek dk : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliStoresDropPlacement pl) (hctx : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hdealloc : ∀ (ptr : BitVec 64) (req : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockNoRefundSpec heap block ptr req physAvail slotsAvail freeSN)) :
    AbiCallOk onExit (pl.atomAddr cliDropGlueKemKeyPairAtom.id) ctx
      (dropGlueKemKeyPairSpec heap block selfPtr ek dk physAvail slotsAvail freeSN) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliDropGlueKemKeyPairAtom pl :=
    Entails.trans hctx (by unfold CliStoresDropLoadedCtx; sep_cancel)
  refine abiCallOk_of_dealloc_only_fn cliDropGlueKemKeyPairAtom cliStoresDropRec1_ccTable
    cliStoresDropRec1_hints cliStoresDropRec1_l2 heap block freeSN physAvail slotsAvail 32 selfPtr
    (KemKeyPairOwn block selfPtr .full ek dk) rfl rfl rfl rfl rfl hpl hcode hdealloc
    (fun envCtx => cliStoresDropRec1_lowerSoundWith onExit pl ctx envCtx freeSN (fun _ => freeSN))
    fun ab => ?_
  dsimp only [KemKeyPairOwn]; rw [AtomSep.sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨_, hekLen, hdkLen⟩ => ?_
  refine unpack_box_l selfPtr ek (by sep_frame; exact Entails.rfl) fun bufEk _ _ hbufEkNe _ => ?_
  refine unpack_box_l (selfPtr + 16#64) dk (by sep_frame; exact Entails.rfl) fun bufDk _ _ hbufDkNe _ => ?_
  simp only [hekLen, hdkLen, show (selfPtr + 16#64) + 8#64 = selfPtr + 24#64 by bv_omega,
    show (1568 : Nat) ≠ 0 by decide, show (3168 : Nat) ≠ 0 by decide, ↓reduceIte]
  prog_enter; prog_steps
  refine wpProgOps_call_ext_gpr0_bupd (xs := [bufEk, 1568#64, 1#64])
    (F := ptsToU64 selfPtr .full bufEk ∗ ptsToU64 (selfPtr + 8#64) .full 1568#64 ∗
          ptsToU64 (selfPtr + 16#64) .full bufDk ∗ ptsToU64 (selfPtr + 24#64) .full 3168#64 ∗
          ptsTo bufDk .full dk ∗ block bufDk 3168)
    rfl (dropExt_hasCall ..) rfl rfl ?_ ?_
  · exact bupd_dealloc_box ek hbufEkNe hekLen rfl (by sep_perm)
  · dsimp only [deallocPost]; prog_steps
    refine wpProgTerm_tailCall_ext_gpr0_bupd (xs := [bufDk, 3168#64, 1#64])
      (F := ptsToU64 selfPtr .full bufEk ∗ ptsToU64 (selfPtr + 8#64) .full 1568#64 ∗
            ptsToU64 (selfPtr + 16#64) .full bufDk ∗ ptsToU64 (selfPtr + 24#64) .full 3168#64)
      rfl (dropExt_hasCall ..) rfl rfl ?_ ?_
    · exact bupd_dealloc_box dk hbufDkNe hdkLen rfl (by sep_perm)
    · dsimp only [deallocPost]
      refine entails_upd_frame (uninit_of_pair16 selfPtr bufEk 1568#64) (by sep_perm) ?_
      refine entails_upd_frame (uninit_of_pair16_at (selfPtr + 16#64) bufDk 3168#64
        (p1 := selfPtr + 24#64) (by bv_omega)) (by sep_perm) ?_
      refine entails_merge_bupd selfPtr (selfPtr + 16#64) 16 16 rfl rfl (by sep_perm) ?_
      exact bupd_finish_1 (by sep_perm)

theorem cli_drop_glue_kem_key_pair_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfPtr : BitVec 64) (ek dk : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliStoresDropPlacement pl) (hctx : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliDropGlueKemKeyPairAtom.id) ctx
      (dropGlueKemKeyPairSpec m.Heap m.Block selfPtr ek dk physAvail slotsAvail m.freeStackNeed) :=
  cli_drop_glue_kem_key_pair_gen_ok m.Heap m.Block m.freeStackNeed selfPtr ek dk physAvail slotsAvail hpl hctx
    (fun p req => dealloc_no_refund_in_runtime_ctx m p req physAvail slotsAvail hpl hrt hm)

/-! ## 2. `drop_glue<PreKeyRecord>` (`cliDropGluePreKeyRecordAtom`, `19i`, `56` B) -/

@[expose] def dropGluePreKeyRecordSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (pubBytes privBytes : List (BitVec 8)) (preKeyId : BitVec 32)
    (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr⌝ ∗ PreKeyRecordOwn block selfPtr .full pubBytes privBytes preKeyId ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit selfPtr 56 ∗ heap physAvail slotsAvail

#derive_abi_frames dropGluePreKeyRecordSpec

theorem cli_drop_glue_pre_key_record_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (freeSN : Nat)
    (selfPtr : BitVec 64) (pubBytes privBytes : List (BitVec 8)) (preKeyId : BitVec 32)
    (physAvail slotsAvail : Nat) (hpl : CliStoresDropPlacement pl)
    (hctx : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hdealloc : ∀ (ptr : BitVec 64) (req : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockNoRefundSpec heap block ptr req physAvail slotsAvail freeSN)) :
    AbiCallOk onExit (pl.atomAddr cliDropGluePreKeyRecordAtom.id) ctx
      (dropGluePreKeyRecordSpec heap block selfPtr pubBytes privBytes preKeyId
        physAvail slotsAvail freeSN) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliDropGluePreKeyRecordAtom pl :=
    Entails.trans hctx (by unfold CliStoresDropLoadedCtx; sep_cancel)
  refine abiCallOk_of_dealloc_only_fn cliDropGluePreKeyRecordAtom cliStoresDropRec5_ccTable
    cliStoresDropRec5_hints cliStoresDropRec5_l2 heap block freeSN physAvail slotsAvail 56 selfPtr
    (PreKeyRecordOwn block selfPtr .full pubBytes privBytes preKeyId) rfl rfl rfl rfl rfl hpl hcode hdealloc
    (fun envCtx => cliStoresDropRec5_lowerSoundWith onExit pl ctx envCtx freeSN (fun _ => freeSN))
    fun ab => ?_
  let blk := dropWpBlk onExit pl cliDropGluePreKeyRecordAtom cliStoresDropRec5_ccTable
    cliStoresDropRec5_hints cliStoresDropRec5_l2 heap block physAvail slotsAvail 56 selfPtr ab
  have hBlk2 : (|==> ptsToUninit selfPtr 24 ∗ RustVecU8Own block (selfPtr + 24#64) .full privBytes ∗
      |==> ptsToUninit (selfPtr + 48#64) 8 ∗ heap physAvail slotsAvail) ⊢ blk 2 [.int .w64 selfPtr] := by
    v5_drop_vec_tail (selfPtr + 24#64, selfPtr + 32#64, selfPtr + 40#64, privBytes,
      |==> ptsToUninit selfPtr 24 ∗ |==> ptsToUninit (selfPtr + 48#64) 8,
      (refine entails_merge_bupd selfPtr (selfPtr + 24#64) 24 24 rfl rfl (by sep_perm) ?_;
       refine entails_merge_bupd selfPtr (selfPtr + 48#64) 48 8 rfl rfl (by sep_perm) ?_;
       exact bupd_finish_1 (by sep_perm)))
  dsimp only [PreKeyRecordOwn]; refine sepExists_l fun pad => ?_; rw [AtomSep.sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨_, hpad⟩ => ?_
  rw [show selfPtr + 52#64 = (selfPtr + 48#64) + 4#64 by bv_omega]
  refine entails_upd_frame (uninit_of_u32_pad4 (selfPtr + 48#64) preKeyId hpad) (by sep_perm) ?_
  v5_drop_vec_step (selfPtr, selfPtr + 8#64, selfPtr + 16#64, pubBytes, 3,
    RustVecU8Own block (selfPtr + 24#64) .full privBytes ∗ |==> ptsToUninit (selfPtr + 48#64) 8,
    exact Entails.trans (by sep_perm) hBlk2)

theorem cli_drop_glue_pre_key_record_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfPtr : BitVec 64) (pubBytes privBytes : List (BitVec 8)) (preKeyId : BitVec 32)
    (physAvail slotsAvail : Nat) (hpl : CliStoresDropPlacement pl)
    (hctx : ctx ⊢ CliStoresDropLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliDropGluePreKeyRecordAtom.id) ctx
      (dropGluePreKeyRecordSpec m.Heap m.Block selfPtr pubBytes privBytes preKeyId
        physAvail slotsAvail m.freeStackNeed) :=
  cli_drop_glue_pre_key_record_gen_ok m.Heap m.Block m.freeStackNeed selfPtr pubBytes privBytes preKeyId
    physAvail slotsAvail hpl hctx (fun p req => dealloc_no_refund_in_runtime_ctx m p req physAvail slotsAvail hpl hrt hm)

/-! ## 3. `drop_glue<KyberPreKeyRecord>` (`cliDropGlueKyberPreKeyRecordAtom`, `24i`, `88` B) -/

@[expose] def dropGlueKyberPreKeyRecordSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (rec : SignedPreKeyRecordStructure) (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr⌝ ∗ SignedPreKeyRecordStructureOwn block selfPtr .full rec ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit selfPtr 88 ∗ heap physAvail slotsAvail

#derive_abi_frames dropGlueKyberPreKeyRecordSpec

theorem cli_drop_glue_kyber_pre_key_record_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (freeSN : Nat)
    (selfPtr : BitVec 64) (rec : SignedPreKeyRecordStructure) (physAvail slotsAvail : Nat)
    (hpl : CliStoresDropPlacement pl) (hctx : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hdealloc : ∀ (ptr : BitVec 64) (req : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockNoRefundSpec heap block ptr req physAvail slotsAvail freeSN)) :
    AbiCallOk onExit (pl.atomAddr cliDropGlueKyberPreKeyRecordAtom.id) ctx
      (dropGlueKyberPreKeyRecordSpec heap block selfPtr rec physAvail slotsAvail freeSN) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliDropGlueKyberPreKeyRecordAtom pl :=
    Entails.trans hctx (by unfold CliStoresDropLoadedCtx; sep_cancel)
  refine abiCallOk_of_dealloc_only_fn cliDropGlueKyberPreKeyRecordAtom cliStoresDropRec4_ccTable
    cliStoresDropRec4_hints cliStoresDropRec4_l2 heap block freeSN physAvail slotsAvail 88 selfPtr
    (SignedPreKeyRecordStructureOwn block selfPtr .full rec) rfl rfl rfl rfl rfl hpl hcode hdealloc
    (fun envCtx => cliStoresDropRec4_lowerSoundWith onExit pl ctx envCtx freeSN (fun _ => freeSN))
    fun ab => ?_
  let blk := dropWpBlk onExit pl cliDropGlueKyberPreKeyRecordAtom cliStoresDropRec4_ccTable
    cliStoresDropRec4_hints cliStoresDropRec4_l2 heap block physAvail slotsAvail 88 selfPtr ab
  let tailRes := RustVecU8Own block (selfPtr + 48#64) .full rec.signature ∗ |==> ptsToUninit (selfPtr + 72#64) 16
  have hBlk4 : (|==> ptsToUninit selfPtr 48 ∗ tailRes ∗ heap physAvail slotsAvail) ⊢ blk 4 [.int .w64 selfPtr] := by
    dsimp only [tailRes]
    v5_drop_vec_tail (selfPtr + 48#64, selfPtr + 56#64, selfPtr + 64#64, rec.signature,
      |==> ptsToUninit selfPtr 48 ∗ |==> ptsToUninit (selfPtr + 72#64) 16,
      (refine entails_merge_bupd selfPtr (selfPtr + 48#64) 48 24 rfl rfl (by sep_perm) ?_;
       refine entails_merge_bupd selfPtr (selfPtr + 72#64) 72 16 rfl rfl (by sep_perm) ?_;
       exact bupd_finish_1 (by sep_perm)))
  have hBlk2 : (|==> ptsToUninit selfPtr 24 ∗ RustVecU8Own block (selfPtr + 24#64) .full rec.privateKey ∗
      tailRes ∗ heap physAvail slotsAvail) ⊢ blk 2 [.int .w64 selfPtr] := by
    v5_drop_vec_step (selfPtr + 24#64, selfPtr + 32#64, selfPtr + 40#64, rec.privateKey, 4,
      |==> ptsToUninit selfPtr 24 ∗ tailRes,
      (refine entails_merge_bupd selfPtr (selfPtr + 24#64) 24 24 rfl rfl (by sep_perm) ?_;
       exact Entails.trans (by sep_perm) hBlk4))
  dsimp only [SignedPreKeyRecordStructureOwn]; refine sepExists_l fun pad4 => ?_; rw [AtomSep.sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨_, hpad4⟩ => ?_
  rw [show selfPtr + 84#64 = (selfPtr + 80#64) + 4#64 by bv_omega]
  refine entails_upd_frame (AtomSep.ptsToU64_to_uninit (selfPtr + 72#64) rec.timestamp) (by sep_perm) ?_
  refine entails_upd_frame (uninit_of_u32_pad4 (selfPtr + 80#64) rec.id hpad4) (by sep_perm) ?_
  refine entails_merge_bupd (selfPtr + 72#64) (selfPtr + 80#64) 8 8 (k := 16) (by bv_omega) rfl (by sep_perm) ?_
  refine Entails.trans (show _ ⊢ RustVecU8Own block selfPtr .full rec.publicKey ∗
    RustVecU8Own block (selfPtr + 24#64) .full rec.privateKey ∗ tailRes ∗ heap physAvail slotsAvail by
      dsimp only [tailRes]; sep_perm) ?_
  v5_drop_vec_step (selfPtr, selfPtr + 8#64, selfPtr + 16#64, rec.publicKey, 3,
    RustVecU8Own block (selfPtr + 24#64) .full rec.privateKey ∗ tailRes,
    exact Entails.trans (by sep_perm) hBlk2)

theorem cli_drop_glue_kyber_pre_key_record_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfPtr : BitVec 64) (rec : SignedPreKeyRecordStructure) (physAvail slotsAvail : Nat)
    (hpl : CliStoresDropPlacement pl) (hctx : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliDropGlueKyberPreKeyRecordAtom.id) ctx
      (dropGlueKyberPreKeyRecordSpec m.Heap m.Block selfPtr rec physAvail slotsAvail m.freeStackNeed) :=
  cli_drop_glue_kyber_pre_key_record_gen_ok m.Heap m.Block m.freeStackNeed selfPtr rec physAvail slotsAvail
    hpl hctx (fun p req => dealloc_no_refund_in_runtime_ctx m p req physAvail slotsAvail hpl hrt hm)

/-! ## 4. `drop_glue<SignalMessage>` (`cliDropGlueSignalMessageAtom`, `30i`, `120` B) -/

@[expose] def dropGlueSignalMessageSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (sm : SignalMessage) (addrs : Option (List (BitVec 8)))
    (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr⌝ ∗ SignalMessageOwn block selfPtr .full sm addrs ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit selfPtr 120 ∗ heap physAvail slotsAvail

#derive_abi_frames dropGlueSignalMessageSpec

theorem cli_drop_glue_signal_message_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfPtr : BitVec 64) (sm : SignalMessage) (addrs : Option (List (BitVec 8)))
    (physAvail slotsAvail : Nat) (hpl : CliStoresDropPlacement pl)
    (hctx : ctx ⊢ CliStoresDropLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliDropGlueSignalMessageAtom.id) ctx
      (dropGlueSignalMessageSpec m.Heap m.Block selfPtr sm addrs physAvail slotsAvail m.freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliDropGlueSignalMessageAtom pl :=
    Entails.trans hctx (by unfold CliStoresDropLoadedCtx; sep_cancel)
  refine abiCallOk_of_dealloc_only_fn cliDropGlueSignalMessageAtom cliStoresDropRec2_ccTable
    cliStoresDropRec2_hints cliStoresDropRec2_l2 m.Heap m.Block m.freeStackNeed physAvail slotsAvail 120 selfPtr
    (SignalMessageOwn m.Block selfPtr .full sm addrs) rfl rfl rfl rfl rfl hpl hcode
    (fun p req => dealloc_no_refund_in_runtime_ctx m p req physAvail slotsAvail hpl hrt hm)
    (fun envCtx => cliStoresDropRec2_lowerSoundWith onExit pl ctx envCtx m.freeStackNeed (fun _ => m.freeStackNeed))
    fun ab => ?_
  let blk := dropWpBlk onExit pl cliDropGlueSignalMessageAtom cliStoresDropRec2_ccTable
    cliStoresDropRec2_hints cliStoresDropRec2_l2 m.Heap m.Block physAvail slotsAvail 120 selfPtr ab
  let tailRes := RustBoxSliceOwn m.Block (selfPtr + 0x28#64) .full sm.serialized ∗
    |==> ptsToUninit (selfPtr + 0x38#64) 32 ∗ OptBoxSliceOwn m.Block (selfPtr + 0x58#64) .full addrs ∗
    |==> ptsToUninit (selfPtr + 0x68#64) 16
  have hBlk7 : (|==> ptsToUninit selfPtr 40 ∗ RustBoxSliceOwn m.Block (selfPtr + 0x28#64) .full sm.serialized ∗
      |==> ptsToUninit (selfPtr + 0x38#64) 64 ∗ m.Heap physAvail slotsAvail) ⊢ blk 7 [.int .w64 selfPtr] := by
    v5_drop_box_tail (selfPtr + 0x28#64, selfPtr + 0x30#64, sm.serialized,
      |==> ptsToUninit selfPtr 40 ∗ |==> ptsToUninit (selfPtr + 0x38#64) 64,
      (refine entails_merge_bupd selfPtr (selfPtr + 0x28#64) 40 16 rfl rfl (by sep_perm) ?_;
       refine entails_merge_bupd selfPtr (selfPtr + 0x38#64) 56 64 rfl rfl (by sep_perm) ?_;
       exact bupd_finish_1 (by sep_perm)))
  have hBlk4 : (|==> ptsToUninit selfPtr 40 ∗ tailRes ∗ m.Heap physAvail slotsAvail) ⊢ blk 4 [.int .w64 selfPtr] := by
    dsimp only [tailRes]
    v5_drop_opt_box_step (selfPtr + 0x58#64, selfPtr + 0x60#64, addrs,
      |==> ptsToUninit selfPtr 40 ∗ RustBoxSliceOwn m.Block (selfPtr + 0x28#64) .full sm.serialized ∗
        |==> ptsToUninit (selfPtr + 0x38#64) 32 ∗ |==> ptsToUninit (selfPtr + 0x68#64) 16,
      (refine entails_merge_bupd (selfPtr + 0x38#64) (selfPtr + 0x58#64) 32 16 (by bv_omega) rfl (by sep_perm) ?_;
       refine entails_merge_bupd (selfPtr + 0x38#64) (selfPtr + 0x68#64) 48 16 (by bv_omega) rfl (by sep_perm) ?_;
       exact Entails.trans (by sep_perm) hBlk7))
  have hBlk2 : (RustVecU8Own m.Block selfPtr .full sm.pqRatchet ∗ |==> ptsToUninit (selfPtr + 0x18#64) 16 ∗
      tailRes ∗ m.Heap physAvail slotsAvail) ⊢ blk 2 [.int .w64 selfPtr] := by
    v5_drop_vec_step (selfPtr, selfPtr + 8#64, selfPtr + 16#64, sm.pqRatchet, 3,
      |==> ptsToUninit (selfPtr + 0x18#64) 16 ∗ tailRes,
      (refine entails_merge_bupd selfPtr (selfPtr + 0x18#64) 24 16 rfl rfl (by sep_perm) ?_;
       exact Entails.trans (by sep_perm) hBlk4))
  dsimp only [SignalMessageOwn]; refine sepExists_l fun pad => ?_; rw [AtomSep.sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨_, hpad⟩ => ?_
  rw [show selfPtr + 108#64 = (selfPtr + 0x68#64) + 4#64 by bv_omega,
    show selfPtr + 112#64 = (selfPtr + 0x68#64) + 8#64 by bv_omega,
    show selfPtr + 113#64 = (selfPtr + 0x68#64) + 9#64 by bv_omega]
  refine entails_upd_frame (uninit_of_public_key (selfPtr + 0x38#64) sm.senderRatchetKey) (by sep_perm) ?_
  refine entails_upd_frame (uninit_of_u32_u32_u8_pad7 (selfPtr + 0x68#64) sm.counter sm.previousCounter
    sm.messageVersion hpad) (by sep_perm) ?_
  refine Entails.trans (show _ ⊢ RustVecU8Own m.Block selfPtr .full sm.pqRatchet ∗
    RustBoxSliceOwn m.Block (selfPtr + 0x18#64) .full sm.ciphertext ∗ tailRes ∗ m.Heap physAvail slotsAvail by
      dsimp only [tailRes]; sep_perm) ?_
  v5_drop_box_step (selfPtr + 0x18#64, selfPtr + 0x20#64, sm.ciphertext, 4,
    RustVecU8Own m.Block selfPtr .full sm.pqRatchet ∗ tailRes,
    exact Entails.trans (by sep_perm) hBlk2)

/-! ## 5. `drop_glue<PreKeySignalMessage>` (`cliDropGluePreKeySignalMessageAtom`, `41i`, `248` B) -/

@[expose] def dropGluePreKeySignalMessageSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr⌝ ∗ PreKeySignalMessageOwn block selfPtr .full pm innerAddrs ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit selfPtr 248 ∗ heap physAvail slotsAvail

#derive_abi_frames dropGluePreKeySignalMessageSpec

theorem cli_drop_glue_pre_key_signal_message_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfPtr : BitVec 64) (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (physAvail slotsAvail : Nat) (hpl : CliStoresDropPlacement pl)
    (hctx : ctx ⊢ CliStoresDropLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliDropGluePreKeySignalMessageAtom.id) ctx
      (dropGluePreKeySignalMessageSpec m.Heap m.Block selfPtr pm innerAddrs physAvail slotsAvail m.freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliDropGluePreKeySignalMessageAtom pl :=
    Entails.trans hctx (by unfold CliStoresDropLoadedCtx; sep_cancel)
  refine abiCallOk_of_dealloc_only_fn cliDropGluePreKeySignalMessageAtom cliStoresDropRec3_ccTable
    cliStoresDropRec3_hints cliStoresDropRec3_l2 m.Heap m.Block m.freeStackNeed physAvail slotsAvail 248 selfPtr
    (PreKeySignalMessageOwn m.Block selfPtr .full pm innerAddrs) rfl rfl rfl rfl rfl hpl hcode
    (fun p req => dealloc_no_refund_in_runtime_ctx m p req physAvail slotsAvail hpl hrt hm)
    (fun envCtx => cliStoresDropRec3_lowerSoundWith onExit pl ctx envCtx m.freeStackNeed (fun _ => m.freeStackNeed))
    fun ab => ?_
  let blk := dropWpBlk onExit pl cliDropGluePreKeySignalMessageAtom cliStoresDropRec3_ccTable
    cliStoresDropRec3_hints cliStoresDropRec3_l2 m.Heap m.Block physAvail slotsAvail 248 selfPtr ab
  let outerRes := RustBoxSliceOwn m.Block (selfPtr + 0x80#64) .full pm.serialized ∗
    |==> ptsToUninit (selfPtr + 0x90#64) 104
  let midRes := RustBoxSliceOwn m.Block (selfPtr + 0x28#64) .full pm.message.serialized ∗
    |==> ptsToUninit (selfPtr + 0x38#64) 32 ∗ OptBoxSliceOwn m.Block (selfPtr + 0x58#64) .full innerAddrs ∗
    |==> ptsToUninit (selfPtr + 0x68#64) 24 ∗ outerRes
  have hBlk12 : (|==> ptsToUninit selfPtr 128 ∗ outerRes ∗ m.Heap physAvail slotsAvail) ⊢ blk 12 [.int .w64 selfPtr] := by
    dsimp only [outerRes]
    v5_drop_box_tail (selfPtr + 0x80#64, selfPtr + 0x88#64, pm.serialized,
      |==> ptsToUninit selfPtr 128 ∗ |==> ptsToUninit (selfPtr + 0x90#64) 104,
      (refine entails_merge_bupd selfPtr (selfPtr + 0x80#64) 128 16 rfl rfl (by sep_perm) ?_;
       refine entails_merge_bupd selfPtr (selfPtr + 0x90#64) 144 104 rfl rfl (by sep_perm) ?_;
       exact bupd_finish_1 (by sep_perm)))
  have hBlk10 : (|==> ptsToUninit selfPtr 40 ∗ RustBoxSliceOwn m.Block (selfPtr + 0x28#64) .full pm.message.serialized ∗
      |==> ptsToUninit (selfPtr + 0x38#64) 72 ∗ outerRes ∗ m.Heap physAvail slotsAvail) ⊢ blk 10 [.int .w64 selfPtr] := by
    v5_drop_box_step (selfPtr + 0x28#64, selfPtr + 0x30#64, pm.message.serialized, 4,
      |==> ptsToUninit selfPtr 40 ∗ |==> ptsToUninit (selfPtr + 0x38#64) 72 ∗ outerRes,
      (refine entails_merge_bupd selfPtr (selfPtr + 0x28#64) 40 16 rfl rfl (by sep_perm) ?_;
       refine entails_merge_bupd selfPtr (selfPtr + 0x38#64) 56 72 rfl rfl (by sep_perm) ?_;
       exact Entails.trans (by sep_perm) hBlk12))
  have hBlk7 : (|==> ptsToUninit selfPtr 40 ∗ midRes ∗ m.Heap physAvail slotsAvail) ⊢ blk 7 [.int .w64 selfPtr] := by
    dsimp only [midRes]
    v5_drop_opt_box_step (selfPtr + 0x58#64, selfPtr + 0x60#64, innerAddrs,
      |==> ptsToUninit selfPtr 40 ∗ RustBoxSliceOwn m.Block (selfPtr + 0x28#64) .full pm.message.serialized ∗
        |==> ptsToUninit (selfPtr + 0x38#64) 32 ∗ |==> ptsToUninit (selfPtr + 0x68#64) 24 ∗ outerRes,
      (refine entails_merge_bupd (selfPtr + 0x38#64) (selfPtr + 0x58#64) 32 16 (by bv_omega) rfl (by sep_perm) ?_;
       refine entails_merge_bupd (selfPtr + 0x38#64) (selfPtr + 0x68#64) 48 24 (by bv_omega) rfl (by sep_perm) ?_;
       exact Entails.trans (by sep_perm) hBlk10))
  have hBlk5 : (RustVecU8Own m.Block selfPtr .full pm.message.pqRatchet ∗ |==> ptsToUninit (selfPtr + 0x18#64) 16 ∗
      midRes ∗ m.Heap physAvail slotsAvail) ⊢ blk 5 [.int .w64 selfPtr] := by
    v5_drop_vec_step (selfPtr, selfPtr + 8#64, selfPtr + 16#64, pm.message.pqRatchet, 3,
      |==> ptsToUninit (selfPtr + 0x18#64) 16 ∗ midRes,
      (refine entails_merge_bupd selfPtr (selfPtr + 0x18#64) 24 16 rfl rfl (by sep_perm) ?_;
       exact Entails.trans (by sep_perm) hBlk7))
  have hBlk3 : (RustVecU8Own m.Block selfPtr .full pm.message.pqRatchet ∗
      RustBoxSliceOwn m.Block (selfPtr + 0x18#64) .full pm.message.ciphertext ∗
      midRes ∗ m.Heap physAvail slotsAvail) ⊢ blk 3 [.int .w64 selfPtr] := by
    v5_drop_box_step (selfPtr + 0x18#64, selfPtr + 0x20#64, pm.message.ciphertext, 4,
      RustVecU8Own m.Block selfPtr .full pm.message.pqRatchet ∗ midRes,
      exact Entails.trans (by sep_perm) hBlk5)
  dsimp only [PreKeySignalMessageOwn, SignalMessageOwn]
  refine sepExists_l fun pad7 => ?_; rw [AtomSep.sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨_, hpad7⟩ => ?_; rw [AtomSep.sepConj_assoc]
  refine sepExists_l fun pad => ?_; rw [AtomSep.sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨_, hpad⟩ => ?_
  rw [show selfPtr + 108#64 = (selfPtr + 0x68#64) + 4#64 by bv_omega,
    show selfPtr + 112#64 = (selfPtr + 0x68#64) + 8#64 by bv_omega,
    show selfPtr + 113#64 = (selfPtr + 0x68#64) + 9#64 by bv_omega,
    show selfPtr + 236#64 = (selfPtr + 0xe8#64) + 4#64 by bv_omega,
    show selfPtr + 240#64 = (selfPtr + 0xe8#64) + 8#64 by bv_omega,
    show selfPtr + 241#64 = (selfPtr + 0xe8#64) + 9#64 by bv_omega]
  refine entails_upd_frame (uninit_of_public_key (selfPtr + 0x38#64) pm.message.senderRatchetKey) (by sep_perm) ?_
  refine entails_upd_frame (uninit_of_u32_u32_u8_pad7 (selfPtr + 0x68#64) pm.message.counter
    pm.message.previousCounter pm.message.messageVersion hpad) (by sep_perm) ?_
  refine entails_upd_frame (uninit_of_opt_pre_key_id (selfPtr + 0x78#64) pm.preKeyId) (by sep_perm) ?_
  refine entails_merge_bupd (selfPtr + 0x68#64) (selfPtr + 0x78#64) 16 8 (k := 24) (by bv_omega) rfl (by sep_perm) ?_
  refine entails_upd_frame (uninit_of_public_key (selfPtr + 0xa8#64) pm.baseKey) (by sep_perm) ?_
  refine entails_upd_frame (uninit_of_identity_key (selfPtr + 0xc8#64) pm.identityKey) (by sep_perm) ?_
  refine entails_upd_frame (uninit_of_u32_u32_u8_pad7 (selfPtr + 0xe8#64) pm.registrationId
    pm.signedPreKeyId pm.messageVersion hpad7) (by sep_perm) ?_
  refine entails_merge_bupd (selfPtr + 0xa8#64) (selfPtr + 0xc8#64) 32 32 (k := 64) (by bv_omega) rfl (by sep_perm) ?_
  refine entails_merge_bupd (selfPtr + 0xa8#64) (selfPtr + 0xe8#64) 64 16 (k := 80) (by bv_omega) rfl (by sep_perm) ?_
  let prefixRes := RustVecU8Own m.Block selfPtr .full pm.message.pqRatchet ∗
    RustBoxSliceOwn m.Block (selfPtr + 0x18#64) .full pm.message.ciphertext ∗
    RustBoxSliceOwn m.Block (selfPtr + 0x28#64) .full pm.message.serialized ∗
    |==> ptsToUninit (selfPtr + 0x38#64) 32 ∗ OptBoxSliceOwn m.Block (selfPtr + 0x58#64) .full innerAddrs ∗
    |==> ptsToUninit (selfPtr + 0x68#64) 24 ∗ RustBoxSliceOwn m.Block (selfPtr + 0x80#64) .full pm.serialized
  have hToBlk3 : (prefixRes ∗ |==> ptsToUninit (selfPtr + 0x90#64) 104 ∗ m.Heap physAvail slotsAvail) ⊢
      blk 3 [.int .w64 selfPtr] :=
    Entails.trans (by dsimp only [prefixRes, midRes, outerRes]; sep_perm) hBlk3
  refine Entails.trans (show _ ⊢ prefixRes ∗ OptKyberPayloadOwn m.Block (selfPtr + 0x90#64) .full pm.kyberPayload ∗
    |==> ptsToUninit (selfPtr + 0xa8#64) 80 ∗ m.Heap physAvail slotsAvail by
      dsimp only [prefixRes]; sep_perm) ?_
  cases hkp : pm.kyberPayload with
  | none =>
    dsimp only [OptKyberPayloadOwn]
    refine Entails.trans (by sep_frame; exact Entails.rfl) (sepExists_l fun tail16 => ?_)
    rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, htail16⟩ => ?_
    prog_enter; prog_steps 4
    refine entails_upd_frame (uninit_of_niche_tail (selfPtr + 0x90#64) 0#64 tail16 (n := 24) (by omega)) (by sep_perm) ?_
    refine entails_merge_bupd (selfPtr + 0x90#64) (selfPtr + 0xa8#64) 24 80 (k := 104) (by bv_omega) rfl (by sep_perm) ?_
    exact Entails.trans (by sep_perm) hToBlk3
  | some kp =>
    dsimp only [OptKyberPayloadOwn]
    refine Entails.trans (by sep_frame; exact Entails.rfl) (sepExists_l fun pad4 => ?_)
    rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hpad4⟩ => ?_
    rw [show (selfPtr + 0x90#64) + 20#64 = (selfPtr + 0xa0#64) + 4#64 by bv_omega,
      show (selfPtr + 0x90#64) + 16#64 = selfPtr + 0xa0#64 by bv_omega]
    refine entails_upd_frame (uninit_of_u32_pad4 (selfPtr + 0xa0#64) kp.preKeyId hpad4) (by sep_perm) ?_
    refine entails_merge_bupd (selfPtr + 0xa0#64) (selfPtr + 0xa8#64) 8 80 (k := 88) (by bv_omega) rfl (by sep_perm) ?_
    refine unpack_box_l (selfPtr + 0x90#64) kp.ciphertext (by sep_frame; exact Entails.rfl)
      fun bufK _ hltK hneK _ => ?_
    rw [show (selfPtr + 0x90#64) + 8#64 = selfPtr + 0x98#64 by bv_omega]
    by_cases hlK : kp.ciphertext.length = 0
    · simp only [hlK, ↓reduceIte, AtomSep.sepConj_emp]
      prog_enter; prog_steps_block; prog_branch; prog_enter; prog_steps 4
      refine entails_upd_frame (uninit_of_pair16_at (selfPtr + 0x90#64) bufK 0#64
        (p1 := selfPtr + 0x98#64) (by bv_omega)) (by sep_perm) ?_
      refine entails_merge_bupd (selfPtr + 0x90#64) (selfPtr + 0xa0#64) 16 88 (k := 104) (by bv_omega) rfl (by sep_perm) ?_
      exact Entails.trans (by sep_perm) hToBlk3
    · simp only [hlK, ↓reduceIte]
      prog_enter; prog_steps_block; prog_branch
      prog_enter; prog_steps_block; prog_branch; prog_enter; prog_steps_block
      refine wpProgOps_call_ext_gpr0_bupd (xs := [bufK, BitVec.ofNat 64 kp.ciphertext.length, 1#64])
        (F := prefixRes ∗ ptsToU64 (selfPtr + 0x90#64) .full bufK ∗
              ptsToU64 (selfPtr + 0x98#64) .full (BitVec.ofNat 64 kp.ciphertext.length) ∗
              |==> ptsToUninit (selfPtr + 0xa0#64) 88)
        rfl (dropExt_hasCall ..) rfl rfl ?_ ?_
      · exact bupd_dealloc_box kp.ciphertext hneK rfl (by rw [BitVec.toNat_ofNat]; omega) (by sep_perm)
      · dsimp only [deallocPost]; prog_steps 1; prog_term
        refine entails_upd_frame (uninit_of_pair16_at (selfPtr + 0x90#64) bufK
          (BitVec.ofNat 64 kp.ciphertext.length) (p1 := selfPtr + 0x98#64) (by bv_omega)) (by sep_perm) ?_
        refine entails_merge_bupd (selfPtr + 0x90#64) (selfPtr + 0xa0#64) 16 88 (k := 104) (by bv_omega) rfl (by sep_perm) ?_
        exact Entails.trans (by sep_perm) hToBlk3

end LibsignalBinary.Proofs.Cli.StoresDropRec
