/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase
import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5StatesFromPbG2Decomp
import LibsignalBinary.Proofs.Cli.SpqrSendOwn

/-!
# SPQR v1.6.0 `unchunked::Ct1Sent::from_pb` (`StatesFromPbUnchunkedCt`)

Defines `ct1SentFromPbSpec` and proves `0-sorry` `ct1_sent_from_pb_atom_ok`
(`Ct1Sent::from_pb`, `108` insns, `0x80` B) via ProofLib V5.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunkedCt

open Arm64.Process (ProcessOutcome)
open AsmCore (leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open AtomSep (
  AbiSpec AbiCallOk AbiFlavor SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreservedFor
  Reaches regsOwn StackBelow
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit tpidrOwn
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_assoc sepConj_comm
  emp_sepConj sepConj_emp bupd_intro bupd_mono bupd_trans bupd_frame_l bupd_frame_r
  ptsTo_append ptsToUninit_add ptsTo_halve ptsTo_uninit_of_full
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (FnSpecAt CallSig atomVeneersLoaded_of_relocs)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Authenticator ProtoAuthenticator V1State
  HEADER_SIZE ENCAPSULATION_STATE_SIZE CIPHERTEXT1_SIZE spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1Sent)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn AuthenticatorOwn ProtoAuthenticatorOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  OptProtoAuthenticatorOwn UnchunkedCt1SentPBOwn UnchunkedCt1SentEkReceivedPBOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (UnchunkedCt1SentOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  Ct1SentResultOwn authFromPbCallSpec dropGlueSpec
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  ct1SentFromPbAtom authFromPbAtom dropGluePbCt1SentEkRecvAtom
  SpqrStatesFromPbPlacement SpqrStatesFromPbDeps
  OptAuthMaxOk auth_keys_le_max_of_phys
  freeBlockNoRefundSpec dealloc_no_refund_ok forget_vec_hdr24 pack_stateDecode_err
  ofNat64_eq_zero_iff_of_lt add_ofNat_bound unchunkedCt1SentPB_eq_ct1SentEkRecvPB
  dqHalf BorrowedVecHalf split_byteVec_half rejoin_byteVec_half_reclaim
  pack_byteVec_hdr leBytes128_pair64 ptsTo_leBytes64_pair leBytes64_length
)
open ProofLib.V4 (
  AllocaId BlockId CallConv CallConvId Op Term V4Block V4CallSpec V4Fn Val
  envGetList wpBlockTerm wpFnTerm wpOps wpTerm
)
open ProofLib.Arm64.V4 (
  Arm64AtomCalleeDesc Arm64AtomHints Arm64CallCfg Arm64EnvCtx Arm64Loc
  Arm64AbiLowerSoundTermTpidrWithEnv FrameChunksAbLayout
  allocaRes arm64V4Arch checkArm64Atom callConvToCallSig?
  arm64AtomBridge_abiLowerSoundTermTpidrWith_tailAlloc
  abiCallOk_of_abiLowerSoundTermTpidrWithEnv_ctx
)
open ProofLib.Arm64.V4.Bridges (
  mkV4GprSpec matchGprList_sep_elim2
  wpOps_call_mkV4GprSpec_void_erased wpOps_call_mkV4GprSpec_ret64_erased
)
open ProofLib.Arm64.V5 (aapcs64GprVals fnSpecAt_of_abiCallOk_gpr)
open ProofLib.V4.Tactics (wpTerm_tailCall_erased)
open GeneratedLean.VDec.SpqrV5StatesFromPbG2Decomp (
  spqrStatesFromPbG2_cc spqrStatesFromPbG2_ccTable spqrStatesFromPbG2_hints
  spqrStatesFromPbG2_l1
)

/-! ## 1. `Ct1Sent::from_pb` `AbiSpec` & Cost Helpers -/

@[expose] def ct1SentFromPbPhysNeed {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) (pb : V1State.Unchunked.Ct1Sent) : Nat :=
  match pb.auth with | none => 0 | some a => deps.authPhysNeed a

@[expose] def ct1SentFromPbSlotsNeed {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) (pb : V1State.Unchunked.Ct1Sent) : Nat :=
  match pb.auth with | none => 0 | some a => deps.authSlotsNeed a

@[expose] def ct1SentFromPbStackNeed {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) : Nat :=
  0xb0 + max (max deps.authStackNeed deps.deallocSN) deps.dropPbCt1EkSN

/-- Internal Rust ABI contract for `Ct1Sent::from_pb(outPtr @ x0, pbPtr @ x1)`. -/
@[expose] def ct1SentFromPbSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr pbPtr : BitVec 64) (pb : V1State.Unchunked.Ct1Sent)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = pbPtr ∧
      outPtr.toNat + 0x80 ≤ 2 ^ 64 ∧ pbPtr.toNat + 0x80 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x80 ∗
    UnchunkedCt1SentPBOwn block pbPtr .full pb ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      Ct1SentResultOwn (F := F) block outPtr .full (Ct1Sent.from_pb (spqrAuthApi F) pb) ∗
      ptsToUninit pbPtr 0x80 ∗
      heap physAfter slotsAfter

#derive_abi_frames ct1SentFromPbSpec

/-! ## 2. Clean-Room SL & V4 Callee Helpers -/

private abbrev ct1SubSN {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) : Nat :=
  max (max deps.authStackNeed deps.deallocSN) deps.dropPbCt1EkSN

private theorem elim_bupd_in {A B P R G : SepProp} [hE : AtomSep.IPM.ElimBupd G]
    (h : A ⊢ |==> B) (hsplit : P ⊢ A ∗ R) (hnext : (B ∗ R) ⊢ G) : P ⊢ G :=
  Entails.trans hsplit (Entails.trans (sepConj_mono_left _ h)
    (Entails.trans (bupd_frame_r _ _) (Entails.trans (bupd_mono hnext) hE.elim_bupd)))

private theorem wp_bupd_enter {P Q G : SepProp} [hE : AtomSep.IPM.ElimBupd G]
    (hb : P ⊢ |==> Q) (h : Q ⊢ G) : P ⊢ G :=
  Entails.trans hb (Entails.trans (bupd_mono h) hE.elim_bupd)

private theorem bupd_in {A B P R Q : SepProp}
    (h : A ⊢ |==> B) (hsplit : P ⊢ A ∗ R) (hnext : (B ∗ R) ⊢ |==> Q) : P ⊢ |==> Q := by
  refine Entails.trans hsplit (Entails.trans (sepConj_mono_left _ h) (Entails.trans (bupd_frame_r _ _) ?_))
  rw [← bupd_trans Q]; exact bupd_mono hnext

private theorem unpack_vec_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {P R G : SepProp} (ptr : BitVec 64) (bs : List (BitVec 8))
    (hsplit : P ⊢ SpqrByteVecOwn m.Block ptr .full bs ∗ R)
    (hnext : ∀ (cap : Nat) (buf : BitVec 64),
      ptr.toNat + 24 ≤ 2 ^ 64 → bs.length ≤ cap → cap < 2 ^ 63 →
      buf ≠ 0#64 → buf.toNat + cap ≤ 2 ^ 64 →
      (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full buf ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        (if cap = 0 then emp else ptsTo buf .full bs ∗
          ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ m.Block buf cap) ∗ R) ⊢ G) :
    P ⊢ G := by
  refine Entails.trans hsplit ?_
  dsimp only [SpqrByteVecOwn]; simp only [↓reduceIte]
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun cap => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun buf => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨h24, hle, h63, hne, hbnd⟩ => ?_
  exact Entails.trans (by sep_perm) (hnext cap buf h24 hle h63 hne hbnd)

private theorem pack_ct1Sent_err {F : ShaCompress} (block : BitVec 64 → Nat → SepProp)
    (outPtr : BitVec 64) (bs23 tail : List (BitVec 8))
    (hbnd : outPtr.toNat + 0x80 ≤ 2 ^ 64) (h23 : bs23.length = 23) (htail : tail.length = 96) :
    (ptsToU64 outPtr .full vecNoneNicheWord ∗ ptsToU8 (outPtr + 8#64) .full 0#8 ∗
      ptsTo (outPtr + 9#64) .full bs23 ∗ ptsTo (outPtr + 0x20#64) .full tail) ⊢
      Ct1SentResultOwn (F := F) block outPtr .full (.error (.err .stateDecode)) := by
  have herr := pack_stateDecode_err (outPtr + 8#64) bs23 (add_ofNat_bound hbnd (by decide)) h23
  rw [show (outPtr + 8#64) + 1#64 = outPtr + 9#64 by rw [BitVec.add_assoc]; rfl] at herr
  dsimp only [Ct1SentResultOwn]
  refine Entails.trans ?_ (sepExists_intro _ tail)
  refine pure_sepConj_intro_left ⟨hbnd, htail⟩ ?_
  sep_rw [herr]; sep_cancel

private theorem split_ptsTo128 (addr : BitVec 64) (hi lo : BitVec 64) :
    ptsTo addr .full (leBytes128 (hi ++ lo)) =
      (ptsToU64 addr .full lo ∗ ptsToU64 (addr + 8#64) .full hi) := by
  rw [leBytes128_pair64, ptsTo_leBytes64_pair]

private theorem forget_u64 (addr w : BitVec 64) :
    ptsToU64 addr .full w ⊢ |==> ptsToUninit addr 8 := by
  have h := ptsTo_uninit_of_full addr (leBytes64 w)
  rw [leBytes64_length] at h; exact h

private theorem forget_u128 (addr : BitVec 64) (v : BitVec 128) :
    ptsTo addr .full (leBytes128 v) ⊢ |==> ptsToUninit addr 16 := by
  have h := ptsTo_uninit_of_full addr (leBytes128 v)
  have hl : (leBytes128 v).length = 16 := by simp [leBytes128]
  rw [hl] at h; exact h

private theorem forget_optProtoAuth_none (ptr : BitVec 64) (tail : List (BitVec 8))
    (htail : tail.length = 40) :
    (ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full tail) ⊢
      |==> ptsToUninit ptr 0x30 := by
  have h2 := ptsTo_uninit_of_full (ptr + 8#64) tail
  rw [htail] at h2
  refine Entails.trans (AtomSep.bupd_sep_pair (forget_u64 ptr vecNoneNicheWord) h2) (bupd_mono ?_)
  rw [← ptsToUninit_add (addr := ptr) (m := 8) (n := 40) (by decide)]
  exact Entails.rfl

private theorem merge_uninit_hdr24 (base : BitVec 64) (off : Nat) (w0 w1 w2 : BitVec 64)
    (hoff : off + 24 ≤ 2 ^ 64) (hbnd : (base + BitVec.ofNat 64 off).toNat + 24 ≤ 2 ^ 64) :
    (ptsToUninit base off ∗
      ptsToU64 (base + BitVec.ofNat 64 off) .full w0 ∗
      ptsToU64 (base + BitVec.ofNat 64 (off + 8)) .full w1 ∗
      ptsToU64 (base + BitVec.ofNat 64 (off + 16)) .full w2) ⊢
      |==> ptsToUninit base (off + 24) := by
  have h1 : base + BitVec.ofNat 64 (off + 8) = (base + BitVec.ofNat 64 off) + 8#64 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h2 : base + BitVec.ofNat 64 (off + 16) = (base + BitVec.ofNat 64 off) + 16#64 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [h1, h2]
  refine Entails.trans (AtomSep.bupd_sep_pair (bupd_intro _)
    (forget_vec_hdr24 (base + BitVec.ofNat 64 off) w0 w1 w2 hbnd)) (bupd_mono ?_)
  rw [← ptsToUninit_add (addr := base) (m := off) (n := 24) hoff]
  exact Entails.rfl

private theorem weaken_ite_buf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (bufPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (hle : bs.length ≤ cap) (hcap : cap ≤ 2 ^ 64) :
    (if cap = 0 then emp
      else ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
        m.Block bufPtr cap) ⊢
      |==> (if cap = 0 then emp else ptsToUninit bufPtr cap ∗ m.Block bufPtr cap) := by
  by_cases h0 : cap = 0
  · simp only [h0, ↓reduceIte]; exact bupd_intro _
  · simp only [h0, ↓reduceIte]
    refine Entails.trans (show _ ⊢ (ptsTo bufPtr .full bs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ∗ m.Block bufPtr cap by sep_perm) ?_
    refine Entails.trans (AtomSep.bupd_sep_pair
      (AtomSep.bupd_sep_pair (ptsTo_uninit_of_full bufPtr bs) (bupd_intro _)) (bupd_intro _)) (bupd_mono ?_)
    have hadd := ptsToUninit_add (addr := bufPtr) (m := bs.length) (n := cap - bs.length) (by omega)
    rw [Nat.add_sub_cancel' hle] at hadd
    rw [← hadd]; exact Entails.rfl

private theorem split_out128_for_err (outPtr : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 0x80) :
    ptsTo outPtr .full bs ⊢
      ∃ₛ (u0 : BitVec 64) (b8 : BitVec 8) (bs23 tail96 : List (BitVec 8)),
        ⌜bs23.length = 23 ∧ tail96.length = 96⌝ ∗
        ptsToU64 outPtr .full u0 ∗ ptsToU8 (outPtr + 8#64) .full b8 ∗
        ptsTo (outPtr + 9#64) .full bs23 ∗ ptsTo (outPtr + 0x20#64) .full tail96 := by
  let u0 := word64OfBytesLE bs 0
  let b8 := bs.getD 8 0#8
  let bs23 := (bs.drop 9).take 23
  let tail96 := bs.drop 32
  have hl23 : bs23.length = 23 := by simp [bs23, hbs]
  have hl96 : tail96.length = 96 := by simp [tail96, hbs]
  refine Entails.trans ?_ (sepExists_intro _ u0)
  refine Entails.trans ?_ (sepExists_intro _ b8)
  refine Entails.trans ?_ (sepExists_intro _ bs23)
  refine Entails.trans ?_ (sepExists_intro _ tail96)
  refine pure_sepConj_intro_left ⟨hl23, hl96⟩ ?_
  have h8 : leBytes64 u0 = bs.take 8 := by
    have := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)
    simpa [u0] using this
  have h1 : [b8] = (bs.drop 8).take 1 := by
    have hlt : 8 < bs.length := by omega
    have hdrop : bs.drop 8 = bs[8] :: bs.drop 9 := List.drop_eq_getElem_cons hlt
    have hgd : bs.getD 8 0#8 = bs[8] := by simp [List.getD, hlt]
    dsimp only [b8]; rw [hgd, hdrop]; rfl
  have hsplit : bs = leBytes64 u0 ++ ([b8] ++ (bs23 ++ tail96)) := by
    rw [h8, h1]
    have h12 : (bs.drop 8).take 1 ++ (bs.drop 9).take 23 = (bs.drop 8).take 24 := by
      have hlt : 8 < bs.length := by omega
      rw [List.drop_eq_getElem_cons hlt]; rfl
    have h32 : bs.take 8 ++ (bs.drop 8).take 24 = bs.take 32 :=
      (List.take_add (l := bs) (i := 8) (j := 24)).symm
    calc bs = bs.take 32 ++ bs.drop 32 := (List.take_append_drop 32 bs).symm
      _ = (bs.take 8 ++ (bs.drop 8).take 24) ++ tail96 := by rw [← h32]
      _ = (bs.take 8 ++ ((bs.drop 8).take 1 ++ bs23)) ++ tail96 := by rw [← h12]
      _ = bs.take 8 ++ ((bs.drop 8).take 1 ++ (bs23 ++ tail96)) := by simp only [List.append_assoc]
  conv_lhs => rw [hsplit]
  rw [ptsTo_append (by simp [hl23, hl96]),
      leBytes64_length,
      ptsTo_append (by simp [hl23, hl96]),
      List.length_cons, List.length_nil,
      show (outPtr + 8#64) + 1#64 = outPtr + 9#64 by rw [BitVec.add_assoc]; rfl,
      ptsTo_append (by simp [hl23, hl96]),
      hl23,
      show (outPtr + 9#64) + 23#64 = outPtr + 0x20#64 by rw [BitVec.add_assoc]; rfl]
  dsimp only [ptsToU64, ptsToU8]
  exact Entails.rfl

private theorem split_out128_for_ok (outPtr : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 0x80) :
    ptsTo outPtr .full bs ⊢
      ∃ₛ (o0 o1 o2 o3 o4 o5 o6 : BitVec 128) (o7 o8 : BitVec 64),
        ptsTo outPtr .full (leBytes128 o0) ∗ ptsTo (outPtr + 0x10#64) .full (leBytes128 o1) ∗
        ptsTo (outPtr + 0x20#64) .full (leBytes128 o2) ∗ ptsTo (outPtr + 0x30#64) .full (leBytes128 o3) ∗
        ptsTo (outPtr + 0x40#64) .full (leBytes128 o4) ∗ ptsTo (outPtr + 0x50#64) .full (leBytes128 o5) ∗
        ptsTo (outPtr + 0x60#64) .full (leBytes128 o6) ∗ ptsToU64 (outPtr + 0x70#64) .full o7 ∗
        ptsToU64 (outPtr + 0x78#64) .full o8 := by
  let o0 := word128OfBytesLE bs 0
  let o1 := word128OfBytesLE bs 16
  let o2 := word128OfBytesLE bs 32
  let o3 := word128OfBytesLE bs 48
  let o4 := word128OfBytesLE bs 64
  let o5 := word128OfBytesLE bs 80
  let o6 := word128OfBytesLE bs 96
  let o7 := word64OfBytesLE bs 112
  let o8 := word64OfBytesLE bs 120
  refine Entails.trans ?_ (sepExists_intro _ o0)
  refine Entails.trans ?_ (sepExists_intro _ o1)
  refine Entails.trans ?_ (sepExists_intro _ o2)
  refine Entails.trans ?_ (sepExists_intro _ o3)
  refine Entails.trans ?_ (sepExists_intro _ o4)
  refine Entails.trans ?_ (sepExists_intro _ o5)
  refine Entails.trans ?_ (sepExists_intro _ o6)
  refine Entails.trans ?_ (sepExists_intro _ o7)
  refine Entails.trans ?_ (sepExists_intro _ o8)
  have h16 (k : Nat) (hk : k + 16 ≤ 128) :
      bs.drop k = leBytes128 (word128OfBytesLE bs k) ++ bs.drop (k + 16) := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]
    conv_lhs => rw [← List.take_append_drop 16 (bs.drop k)]
    rw [List.drop_drop, Nat.add_comm]
  have h8a : bs.drop 112 = leBytes64 o7 ++ bs.drop 120 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]
    conv_lhs => rw [← List.take_append_drop 8 (bs.drop 112)]
    rw [List.drop_drop]
  have h8b : bs.drop 120 = leBytes64 o8 := by
    have := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 120) (by omega)
    rw [List.take_of_length_le (by simp [hbs])] at this; exact this.symm
  have hsplit : bs = leBytes128 o0 ++ (leBytes128 o1 ++ (leBytes128 o2 ++ (leBytes128 o3 ++
      (leBytes128 o4 ++ (leBytes128 o5 ++ (leBytes128 o6 ++ (leBytes64 o7 ++ leBytes64 o8))))))) := by
    have h0 : bs = bs.drop 0 := rfl
    rw [h0, h16 0 (by decide), h16 16 (by decide), h16 32 (by decide), h16 48 (by decide),
        h16 64 (by decide), h16 80 (by decide), h16 96 (by decide), h8a, h8b]
  conv_lhs => rw [hsplit]
  rw [ptsTo_append (by simp), AtomSep.length_leBytes128,
      ptsTo_append (by simp), AtomSep.length_leBytes128,
      show (outPtr + 0x10#64) + 16#64 = outPtr + 0x20#64 by rw [BitVec.add_assoc]; rfl,
      ptsTo_append (by simp), AtomSep.length_leBytes128,
      show (outPtr + 0x20#64) + 16#64 = outPtr + 0x30#64 by rw [BitVec.add_assoc]; rfl,
      ptsTo_append (by simp), AtomSep.length_leBytes128,
      show (outPtr + 0x30#64) + 16#64 = outPtr + 0x40#64 by rw [BitVec.add_assoc]; rfl,
      ptsTo_append (by simp), AtomSep.length_leBytes128,
      show (outPtr + 0x40#64) + 16#64 = outPtr + 0x50#64 by rw [BitVec.add_assoc]; rfl,
      ptsTo_append (by simp), AtomSep.length_leBytes128,
      show (outPtr + 0x50#64) + 16#64 = outPtr + 0x60#64 by rw [BitVec.add_assoc]; rfl,
      ptsTo_append (by simp), AtomSep.length_leBytes128,
      show (outPtr + 0x60#64) + 16#64 = outPtr + 0x70#64 by rw [BitVec.add_assoc]; rfl,
      ptsTo_append (by simp), leBytes64_length,
      show (outPtr + 0x70#64) + 8#64 = outPtr + 0x78#64 by rw [BitVec.add_assoc]; rfl]
  dsimp only [ptsToU64]
  exact Entails.rfl

private theorem prepare_auth_half_split {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (a : ProtoAuthenticator)
    (capRk : Nat) (bufRk : BitVec 64) (capMk : Nat) (bufMk : BitVec 64)
    (ha48 : ptr.toNat + 0x30 ≤ 2 ^ 64) (hr24 : ptr.toNat + 24 ≤ 2 ^ 64)
    (hr_le : a.rootKey.length ≤ capRk) (hr63 : capRk < 2 ^ 63) (hr_ne : bufRk ≠ 0#64)
    (hr_bnd : bufRk.toNat + capRk ≤ 2 ^ 64)
    (hm24 : (ptr + 24#64).toNat + 24 ≤ 2 ^ 64)
    (hm_le : a.macKey.length ≤ capMk) (hm63 : capMk < 2 ^ 63) (hm_ne : bufMk ≠ 0#64)
    (hm_bnd : bufMk.toNat + capMk ≤ 2 ^ 64) :
    (ptsToU64 ptr .full (BitVec.ofNat 64 capRk) ∗ ptsToU64 (ptr + 8#64) .full bufRk ∗
      ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
      (if capRk = 0 then emp else ptsTo bufRk .full a.rootKey ∗
        ptsToUninit (bufRk + BitVec.ofNat 64 a.rootKey.length) (capRk - a.rootKey.length) ∗ m.Block bufRk capRk) ∗
      ptsToU64 (ptr + 24#64) .full (BitVec.ofNat 64 capMk) ∗ ptsToU64 ((ptr + 24#64) + 8#64) .full bufMk ∗
      ptsToU64 ((ptr + 24#64) + 16#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
      (if capMk = 0 then emp else ptsTo bufMk .full a.macKey ∗
        ptsToUninit (bufMk + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗ m.Block bufMk capMk)) ⊢
      (ProtoAuthenticatorOwn m.Block ptr dqHalf a ∗
        BorrowedVecHalf m ptr a.rootKey capRk bufRk ∗
        BorrowedVecHalf m (ptr + 24#64) a.macKey capMk bufMk) := by
  have hr := split_byteVec_half m ptr a.rootKey capRk bufRk hr24 hr_le hr63 hr_ne hr_bnd
  have hm := split_byteVec_half m (ptr + 24#64) a.macKey capMk bufMk hm24 hm_le hm63 hm_ne hm_bnd
  dsimp only [ProtoAuthenticatorOwn]
  refine Entails.trans (show _ ⊢
    (ptsToU64 ptr .full (BitVec.ofNat 64 capRk) ∗ ptsToU64 (ptr + 8#64) .full bufRk ∗
      ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
      (if capRk = 0 then emp else ptsTo bufRk .full a.rootKey ∗
        ptsToUninit (bufRk + BitVec.ofNat 64 a.rootKey.length) (capRk - a.rootKey.length) ∗ m.Block bufRk capRk)) ∗
    (ptsToU64 (ptr + 24#64) .full (BitVec.ofNat 64 capMk) ∗ ptsToU64 ((ptr + 24#64) + 8#64) .full bufMk ∗
      ptsToU64 ((ptr + 24#64) + 16#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
      (if capMk = 0 then emp else ptsTo bufMk .full a.macKey ∗
        ptsToUninit (bufMk + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗ m.Block bufMk capMk)) by sep_perm) ?_
  refine Entails.trans (sepConj_mono hr hm) ?_
  refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ha48 Entails.rfl))
  sep_perm

private theorem rejoin_auth_half_reclaim {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (a : ProtoAuthenticator)
    (capRk : Nat) (bufRk : BitVec 64) (capMk : Nat) (bufMk : BitVec 64)
    (hr_le : a.rootKey.length ≤ capRk) (hr63 : capRk < 2 ^ 63) (hr_bnd : bufRk.toNat + capRk ≤ 2 ^ 64)
    (hm_le : a.macKey.length ≤ capMk) (hm63 : capMk < 2 ^ 63) (hm_bnd : bufMk.toNat + capMk ≤ 2 ^ 64) :
    (ProtoAuthenticatorOwn m.Block ptr dqHalf a ∗
      BorrowedVecHalf m ptr a.rootKey capRk bufRk ∗
      BorrowedVecHalf m (ptr + 24#64) a.macKey capMk bufMk) ⊢
      |==> (ptsToU64 ptr .full (BitVec.ofNat 64 capRk) ∗ ptsToU64 (ptr + 8#64) .full bufRk ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
        (if capRk = 0 then emp else ptsToUninit bufRk capRk ∗ m.Block bufRk capRk) ∗
        ptsToU64 (ptr + 24#64) .full (BitVec.ofNat 64 capMk) ∗ ptsToU64 ((ptr + 24#64) + 8#64) .full bufMk ∗
        ptsToU64 ((ptr + 24#64) + 16#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
        (if capMk = 0 then emp else ptsToUninit bufMk capMk ∗ m.Block bufMk capMk)) := by
  dsimp only [ProtoAuthenticatorOwn]
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
  have hr := rejoin_byteVec_half_reclaim m ptr a.rootKey capRk bufRk hr_le hr63 hr_bnd
  have hm := rejoin_byteVec_half_reclaim m (ptr + 24#64) a.macKey capMk bufMk hm_le hm63 hm_bnd
  refine Entails.trans (show _ ⊢
    (SpqrByteVecOwn m.Block ptr dqHalf a.rootKey ∗ BorrowedVecHalf m ptr a.rootKey capRk bufRk) ∗
    (SpqrByteVecOwn m.Block (ptr + 24#64) dqHalf a.macKey ∗ BorrowedVecHalf m (ptr + 24#64) a.macKey capMk bufMk) by sep_perm) ?_
  exact Entails.trans (AtomSep.bupd_sep_pair hr hm) (bupd_mono (by sep_perm))

private theorem pack_auth_hdrs {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (outPtr : BitVec 64) (auth : Authenticator)
    (capOrk : Nat) (bufOrk : BitVec 64) (capOmk : Nat) (bufOmk : BitVec 64)
    (ho48 : outPtr.toNat + 48 ≤ 2 ^ 64)
    (hork_le : auth.rootKey.length ≤ capOrk) (hork63 : capOrk < 2 ^ 63)
    (hork_ne : bufOrk ≠ 0#64) (hork_bnd : bufOrk.toNat + capOrk ≤ 2 ^ 64)
    (homk_le : auth.macKey.length ≤ capOmk) (homk63 : capOmk < 2 ^ 63)
    (homk_ne : bufOmk ≠ 0#64) (homk_bnd : bufOmk.toNat + capOmk ≤ 2 ^ 64) :
    (ptsToU64 outPtr .full (BitVec.ofNat 64 capOrk) ∗ ptsToU64 (outPtr + 8#64) .full bufOrk ∗
      ptsToU64 (outPtr + 0x10#64) .full (BitVec.ofNat 64 auth.rootKey.length) ∗
      (if capOrk = 0 then emp else ptsTo bufOrk .full auth.rootKey ∗
        ptsToUninit (bufOrk + BitVec.ofNat 64 auth.rootKey.length) (capOrk - auth.rootKey.length) ∗ m.Block bufOrk capOrk) ∗
      ptsToU64 (outPtr + 0x18#64) .full (BitVec.ofNat 64 capOmk) ∗
      ptsToU64 (outPtr + 0x20#64) .full bufOmk ∗
      ptsToU64 (outPtr + 0x28#64) .full (BitVec.ofNat 64 auth.macKey.length) ∗
      (if capOmk = 0 then emp else ptsTo bufOmk .full auth.macKey ∗
        ptsToUninit (bufOmk + BitVec.ofNat 64 auth.macKey.length) (capOmk - auth.macKey.length) ∗ m.Block bufOmk capOmk)) ⊢
      AuthenticatorOwn m.Block outPtr .full auth := by
  have hrk := pack_byteVec_hdr m outPtr auth.rootKey capOrk bufOrk (by omega) hork_le hork63 hork_ne hork_bnd
  have hmk := pack_byteVec_hdr m (outPtr + 24#64) auth.macKey capOmk bufOmk
    (add_ofNat_bound ho48 (by decide)) homk_le homk63 homk_ne homk_bnd
  rw [show (outPtr + 24#64) + 8#64 = outPtr + 0x20#64 by rw [BitVec.add_assoc]; rfl,
      show (outPtr + 24#64) + 16#64 = outPtr + 0x28#64 by rw [BitVec.add_assoc]; rfl] at hmk
  dsimp only [AuthenticatorOwn]
  refine pure_sepConj_intro_left ho48 ?_
  sep_rw [hrk, hmk]; sep_perm

private theorem finish_budget_post {P : SepProp} {pa sa paLo saLo : Nat} {Q : Nat → Nat → SepProp}
    (hpa : paLo ≤ pa) (hsa : saLo ≤ sa) (hPQ : P ⊢ Q pa sa) :
    P ⊢ ∃ₛ physAfter slotsAfter : Nat, ⌜paLo ≤ physAfter ∧ saLo ≤ slotsAfter⌝ ∗ Q physAfter slotsAfter := by
  refine Entails.trans ?_ (sepExists_intro (fun pa' => ∃ₛ sa' : Nat, ⌜paLo ≤ pa' ∧ saLo ≤ sa'⌝ ∗ Q pa' sa') pa)
  refine Entails.trans ?_ (sepExists_intro (fun sa' => ⌜paLo ≤ pa ∧ saLo ≤ sa'⌝ ∗ Q pa sa') sa)
  exact pure_sepConj_intro_left ⟨hpa, hsa⟩ hPQ

private theorem errnoOwn_dup_tpidr :
    VerifiedLibraries.MuslRust.ErrnoOwn ⊢
      ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ VerifiedLibraries.MuslRust.ErrnoOwn := by
  dsimp only [VerifiedLibraries.MuslRust.ErrnoOwn]
  refine sepExists_elim fun tp => sepExists_elim fun err => ?_
  refine Entails.trans ?_ (sepExists_intro _ tp)
  refine Entails.trans (show _ ⊢ tpidrOwn .discarded tp ∗ (tpidrOwn .discarded tp ∗ AtomSep.ptsToU32 (tp - 164#64) .full err) by
    conv_lhs => rw [AtomSep.pers_dup (tpidrOwn .discarded tp)]
    sep_perm) ?_
  refine sepConj_mono_right _ ?_
  refine Entails.trans ?_ (sepExists_intro _ tp)
  exact sepExists_intro (fun errnoVal => tpidrOwn .discarded tp ∗ AtomSep.ptsToU32 (tp - 164#64) .full errnoVal) err

private theorem heap_dup_tpidr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pa sa : Nat) :
    m.Heap pa sa ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ m.Heap pa sa := by
  rw [m.heap_eq_errno_sep pa sa]
  refine Entails.trans (sepConj_mono_left _ errnoOwn_dup_tpidr) ?_
  rw [AtomSep.sepExists_sepConj_left]
  exact AtomSep.sepExists_mono fun tp => by sep_perm

/-! ## 3. Split-Tail-Dealloc V4/L2 Function & Callee Specs -/

private def ct1Callee0 : Arm64AtomCalleeDesc :=
  { sym := 0
    target := .atom authFromPbAtom.id 0
    addend := 0
    ccId := 1
    stackNeed := 0
    flavor := .sysv
    preserveDRegs := [] }

private def ct1Callee1 : Arm64AtomCalleeDesc :=
  { sym := 1
    target := .sym rustDeallocSym false
    addend := 0
    ccId := 2
    stackNeed := 0
    flavor := .sysv
    preserveDRegs := [] }

private def ct1Callee2 : Arm64AtomCalleeDesc :=
  { sym := 2
    target := .atom dropGluePbCt1SentEkRecvAtom.id 0
    addend := 0
    ccId := 3
    stackNeed := 0
    flavor := .sysv
    preserveDRegs := [] }

private def ct1DeallocTailCallee : Arm64AtomCalleeDesc :=
  { sym := 3
    target := .sym rustDeallocSym false
    addend := 0
    ccId := 2
    stackNeed := 0
    flavor := .sysv
    preserveDRegs := [] }

private def ct1Hints : Arm64AtomHints :=
  { spqrStatesFromPbG2_hints with
    callees := [ct1Callee0, ct1Callee1]
    tailAllocCallees := [ct1Callee2, ct1DeallocTailCallee] }

private theorem ct1Hints_empty :
    ct1Hints.indCalleesExt = [] ∧ ct1Hints.tailAllocIndCallees = [] ∧
    ct1Hints.dataRefs = [] ∧ ct1Hints.jumpTablesExt = [] ∧ ct1Hints.syms = [] ∧
    ct1Hints.indCalls = [] ∧ ct1Hints.gotRefs = [] ∧ ct1Hints.indCallees = [] ∧
    ct1Hints.gotPairs = [] ∧ ct1Hints.tlsDescRefs = [] ∧
    ct1Hints.tailAllocCallees.isEmpty = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def splitTailDeallocBlk (b : V4Block) : V4Block :=
  match b.term with
  | .tailCall 1 2 args => { b with term := .tailCall 3 2 args }
  | _ => b

private def ct1Fn1 : V4Fn :=
  { spqrStatesFromPbG2_l1 with blocks := spqrStatesFromPbG2_l1.blocks.map splitTailDeallocBlk }

private def ct1Fn2 : V4Fn :=
  ProofLib.V4.L2.raiseFn .erased ct1Fn1 {}

private theorem ct1_atom_ok :
    checkArm64Atom ct1SentFromPbAtom spqrStatesFromPbG2_ccTable ct1Hints ct1Fn1 = true := by
  decide +kernel

private theorem ct1Fn2_entry : ct1Fn2.entry = 0 := by
  rw [show ct1Fn2.entry = ct1Fn1.entry from (ProofLib.V4.L2.raiseFn_meta .erased ct1Fn1 {}).2.1]
  rfl

private theorem ct1_allocaRes_eq (ab : AllocaId → BitVec 64) :
    allocaRes ct1Fn2.allocas ab = (⌜(ab 0).toNat + 128 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 128) := by
  rw [show ct1Fn2.allocas = ct1Fn1.allocas from (ProofLib.V4.L2.raiseFn_meta .erased ct1Fn1 {}).2.2]
  change (⌜(ab 0).toNat + 128 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 128 ∗ emp) = _
  rw [sepConj_emp]

private theorem ct1_allocaRes_of_uninit (ab : AllocaId → BitVec 64)
    (hab128 : (ab 0).toNat + 128 ≤ 2 ^ 64) :
    ptsToUninit (ab 0) 128 ⊢ allocaRes ct1Fn2.allocas ab := by
  rw [ct1_allocaRes_eq]
  exact pure_sepConj_intro_left hab128 Entails.rfl

private def deallocV4Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (req pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 2 3 0
    (fun xs =>
      match xs with
      | [p, _, _] => ⌜p = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa sa
      | _ => ⌜False⌝)
    (fun _ _ => m.Heap pa sa)

private def authV4Spec {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (outPtr pbPtr : BitVec 64) (a : ProtoAuthenticator) (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 1 2 1
    (fun xs =>
      match xs with
      | [o, p] =>
          ⌜o = outPtr ∧ p = pbPtr ∧ outPtr.toNat + 0x30 ≤ 2 ^ 64 ∧ pbPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
            deps.authPhysNeed a ≤ pa ∧ deps.authSlotsNeed a ≤ sa⌝ ∗
          ptsToUninit outPtr 0x30 ∗ ProtoAuthenticatorOwn m.Block pbPtr dqHalf a ∗ m.Heap pa sa
      | _ => ⌜False⌝)
    (fun _ _ =>
      ∃ₛ pa' sa' : Nat,
        ⌜pa - deps.authPhysNeed a ≤ pa' ∧ sa - deps.authSlotsNeed a ≤ sa'⌝ ∗
        AuthenticatorOwn m.Block outPtr .full (Authenticator.fromPb a) ∗
        ProtoAuthenticatorOwn m.Block pbPtr dqHalf a ∗ m.Heap pa' sa')

private def dropPbV4Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (u : V1State.Unchunked.Ct1SentEkReceived) (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 3 1 0
    (fun xs =>
      match xs with
      | [p] =>
          ⌜p = ptr ∧ ptr.toNat + 0x80 ≤ 2 ^ 64⌝ ∗
          UnchunkedCt1SentEkReceivedPBOwn m.Block ptr .full u ∗ m.Heap pa sa
      | _ => ⌜False⌝)
    (fun _ _ =>
      ∃ₛ pa' : Nat, ⌜pa ≤ pa'⌝ ∗ ptsToUninit ptr 0x80 ∗ m.Heap pa' sa)

/-! ## 4. Core V5 Block Proofs (Abstract `ext`) -/

private theorem step_call_dealloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {argVars : List ProofLib.V4.VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {ptr w1 w2 : BitVec 64} {req pa sa : Nat}
    {P F : SepProp}
    (hCall : ext.calls 1 2 (deallocV4Spec m ptr req pa sa))
    (hArgs : envGetList env argVars = [.int .w64 ptr, .int .w64 w1, .int .w64 w2])
    (hne : ptr ≠ 0#64)
    (hPre : P ⊢ (ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa sa) ∗ F)
    (hCont : (m.Heap pa sa ∗ F) ⊢ wpOps arm64V4Arch .erased ext cfg ab (fun o _ => onExit o) rest env k) :
    P ⊢ wpOps arm64V4Arch .erased ext cfg ab (fun o _ => onExit o) (.call 1 2 argVars :: rest) env k :=
  wpOps_call_mkV4GprSpec_void_erased (argBvs := [ptr, w1, w2]) hCall hArgs rfl
    (Entails.trans hPre (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hne⟩ Entails.rfl))) hCont

private theorem step_tailCall_dealloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {bid : BlockId} {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {argVars : List ProofLib.V4.VarId} {env : List Val} {ptr w1 w2 : BitVec 64} {req pa sa : Nat}
    {P F : SepProp}
    (hab128 : (ab 0).toNat + 128 ≤ 2 ^ 64)
    (hCall : ext.calls 3 2 (ProofLib.Arm64.V4.V4CallSpec.withTailAlloca ct1Fn2.allocas ab (deallocV4Spec m ptr req pa sa)))
    (hArgs : envGetList env argVars = [.int .w64 ptr, .int .w64 w1, .int .w64 w2])
    (hne : ptr ≠ 0#64)
    (hPre : P ⊢ (ptsToUninit (ab 0) 128 ∗ ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa sa) ∗ F)
    (hCont : (m.Heap pa sa ∗ F) ⊢ |==> tailPost []) :
    P ⊢ wpTerm arm64V4Arch .erased ext bid jump post (fun rets => |==> tailPost rets) (.tailCall 3 2 argVars) env := by
  refine wpTerm_tailCall_erased (A := arm64V4Arch) (envCtx := ext) (hCall := hCall) (F := F) ?_ fun rets => ?_
  · change P ⊢ (ProofLib.Arm64.V4.V4CallSpec.withTailAlloca ct1Fn2.allocas ab (deallocV4Spec m ptr req pa sa)).pre
      (envGetList env argVars) ∗ F
    rw [hArgs]
    dsimp only [ProofLib.Arm64.V4.V4CallSpec.withTailAlloca, deallocV4Spec, mkV4GprSpec,
      ProofLib.Arm64.V4.Bridges.matchGprList]
    refine Entails.trans hPre (sepConj_mono_left _ ?_)
    exact sepConj_mono (Entails.trans (ct1_allocaRes_of_uninit ab hab128) (bupd_intro _))
      (pure_sepConj_intro_left ⟨rfl, hne⟩ Entails.rfl)
  · change (ProofLib.Arm64.V4.V4CallSpec.withTailAlloca ct1Fn2.allocas ab (deallocV4Spec m ptr req pa sa)).post
      (envGetList env argVars) rets ∗ F ⊢ |==> tailPost rets
    rw [hArgs]
    cases rets with
    | nil =>
      dsimp only [ProofLib.Arm64.V4.V4CallSpec.withTailAlloca, deallocV4Spec, mkV4GprSpec,
        ProofLib.Arm64.V4.Bridges.matchGprList]
      exact hCont
    | cons _ _ =>
      dsimp only [ProofLib.Arm64.V4.V4CallSpec.withTailAlloca, deallocV4Spec, mkV4GprSpec,
        ProofLib.Arm64.V4.Bridges.matchGprList]
      exact pure_sepConj_elim_left False.elim

private theorem step_call_auth {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} {deps : SpqrStatesFromPbDeps F onExit pl ctx m}
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {argVars : List ProofLib.V4.VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {outPtr pbPtr : BitVec 64} {a : ProtoAuthenticator} {pa sa : Nat} {P Fr : SepProp}
    (hCall : ext.calls 0 1 (authV4Spec deps outPtr pbPtr a pa sa))
    (hArgs : envGetList env argVars = [.int .w64 outPtr, .int .w64 pbPtr])
    (ho48 : outPtr.toNat + 0x30 ≤ 2 ^ 64) (hp48 : pbPtr.toNat + 0x30 ≤ 2 ^ 64)
    (hpa : deps.authPhysNeed a ≤ pa) (hsa : deps.authSlotsNeed a ≤ sa)
    (hPre : P ⊢ (ptsToUninit outPtr 0x30 ∗ ProtoAuthenticatorOwn m.Block pbPtr dqHalf a ∗ m.Heap pa sa) ∗ Fr)
    (hCont : ∀ (r0 : BitVec 64) (pa' sa' : Nat),
      pa - deps.authPhysNeed a ≤ pa' → sa - deps.authSlotsNeed a ≤ sa' →
      ((AuthenticatorOwn m.Block outPtr .full (Authenticator.fromPb a) ∗
        ProtoAuthenticatorOwn m.Block pbPtr dqHalf a ∗ m.Heap pa' sa') ∗ Fr) ⊢
      wpOps arm64V4Arch .erased ext cfg ab (fun o _ => onExit o) rest (.int .w64 r0 :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased ext cfg ab (fun o _ => onExit o) (.call 0 1 argVars :: rest) env k := by
  refine wpOps_call_mkV4GprSpec_ret64_erased (argBvs := [outPtr, pbPtr]) hCall hArgs rfl
    (Entails.trans hPre (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, ho48, hp48, hpa, hsa⟩ Entails.rfl)))
    fun r0 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hp', hs'⟩ => ?_
  exact hCont r0 pa' sa' hp' hs'

private theorem step_tailCall_dropPb {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {bid : BlockId} {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {argVars : List ProofLib.V4.VarId} {env : List Val} {ptr : BitVec 64}
    {u : V1State.Unchunked.Ct1SentEkReceived} {pa sa : Nat} {P Fr : SepProp}
    (hab128 : (ab 0).toNat + 128 ≤ 2 ^ 64)
    (hCall : ext.calls 2 3 (ProofLib.Arm64.V4.V4CallSpec.withTailAlloca ct1Fn2.allocas ab (dropPbV4Spec m ptr u pa sa)))
    (hArgs : envGetList env argVars = [.int .w64 ptr])
    (hp80 : ptr.toNat + 0x80 ≤ 2 ^ 64)
    (hPre : P ⊢ (ptsToUninit (ab 0) 128 ∗ UnchunkedCt1SentEkReceivedPBOwn m.Block ptr .full u ∗ m.Heap pa sa) ∗ Fr)
    (hCont : ∀ pa' : Nat, pa ≤ pa' → ((ptsToUninit ptr 0x80 ∗ m.Heap pa' sa) ∗ Fr) ⊢ |==> tailPost []) :
    P ⊢ wpTerm arm64V4Arch .erased ext bid jump post (fun rets => |==> tailPost rets) (.tailCall 2 3 argVars) env := by
  refine wpTerm_tailCall_erased (A := arm64V4Arch) (envCtx := ext) (hCall := hCall) (F := Fr) ?_ fun rets => ?_
  · change P ⊢ (ProofLib.Arm64.V4.V4CallSpec.withTailAlloca ct1Fn2.allocas ab (dropPbV4Spec m ptr u pa sa)).pre
      (envGetList env argVars) ∗ Fr
    rw [hArgs]
    dsimp only [ProofLib.Arm64.V4.V4CallSpec.withTailAlloca, dropPbV4Spec, mkV4GprSpec,
      ProofLib.Arm64.V4.Bridges.matchGprList]
    refine Entails.trans hPre (sepConj_mono_left _ ?_)
    exact sepConj_mono (Entails.trans (ct1_allocaRes_of_uninit ab hab128) (bupd_intro _))
      (pure_sepConj_intro_left ⟨rfl, hp80⟩ Entails.rfl)
  · change (ProofLib.Arm64.V4.V4CallSpec.withTailAlloca ct1Fn2.allocas ab (dropPbV4Spec m ptr u pa sa)).post
      (envGetList env argVars) rets ∗ Fr ⊢ |==> tailPost rets
    rw [hArgs]
    cases rets with
    | nil =>
      dsimp only [ProofLib.Arm64.V4.V4CallSpec.withTailAlloca, dropPbV4Spec, mkV4GprSpec,
        ProofLib.Arm64.V4.Bridges.matchGprList]
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hpa' => ?_
      exact hCont pa' hpa'
    | cons _ _ =>
      dsimp only [ProofLib.Arm64.V4.V4CallSpec.withTailAlloca, dropPbV4Spec, mkV4GprSpec,
        ProofLib.Arm64.V4.Bridges.matchGprList]
      exact pure_sepConj_elim_left False.elim

private theorem wp_err_tail_13 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (pbPtr : BitVec 64) (pa sa : Nat)
    (capH capE capC : Nat) (bufH bufE bufC lenH lenE lenC : BitVec 64)
    (Fpost : SepProp) (post tailPost : List Val → SepProp)
    (hab128 : (ab 0).toNat + 128 ≤ 2 ^ 64)
    (hh24 : pbPtr.toNat + 24 ≤ 2 ^ 64) (hh63 : capH < 2 ^ 63) (hhne : bufH ≠ 0#64)
    (he24 : (pbPtr + 0x18#64).toNat + 24 ≤ 2 ^ 64) (he63 : capE < 2 ^ 63) (hene : bufE ≠ 0#64)
    (hc24 : (pbPtr + 0x30#64).toNat + 24 ≤ 2 ^ 64) (hc63 : capC < 2 ^ 63) (hcne : bufC ≠ 0#64)
    (hDealloc : ∀ ptr req, ext.calls 1 2 (deallocV4Spec m ptr req pa sa))
    (hDeallocTail : ∀ ptr req,
      ext.calls 3 2 (ProofLib.Arm64.V4.V4CallSpec.withTailAlloca ct1Fn2.allocas ab (deallocV4Spec m ptr req pa sa)))
    (hPost : (ptsToUninit (ab 0) 128 ∗ Fpost ∗ ptsToUninit pbPtr 0x80 ∗ m.Heap pa sa) ⊢
      |==> (allocaRes ct1Fn2.allocas ab ∗ post []))
    (hTail : (Fpost ∗ ptsToUninit pbPtr 0x80 ∗ m.Heap pa sa) ⊢ |==> tailPost []) :
    (|==> (Fpost ∗ ptsToUninit (ab 0) 128 ∗
      ptsToU64 pbPtr .full (BitVec.ofNat 64 capH) ∗ ptsToU64 (pbPtr + 8#64) .full bufH ∗
      ptsToU64 (pbPtr + 16#64) .full lenH ∗
      (if capH = 0 then emp else ptsToUninit bufH capH ∗ m.Block bufH capH) ∗
      ptsToU64 (pbPtr + 0x18#64) .full (BitVec.ofNat 64 capE) ∗ ptsToU64 (pbPtr + 0x20#64) .full bufE ∗
      ptsToU64 (pbPtr + 0x28#64) .full lenE ∗
      (if capE = 0 then emp else ptsToUninit bufE capE ∗ m.Block bufE capE) ∗
      ptsToU64 (pbPtr + 0x30#64) .full (BitVec.ofNat 64 capC) ∗ ptsToU64 (pbPtr + 0x38#64) .full bufC ∗
      ptsToU64 (pbPtr + 0x40#64) .full lenC ∗
      (if capC = 0 then emp else ptsToUninit bufC capC ∗ m.Block bufC capC) ∗
      ptsToUninit (pbPtr + 0x48#64) 0x38 ∗ m.Heap pa sa)) ⊢
      wpBlockTerm arm64V4Arch .erased ext cfg ct1Fn2 ab
        (fun rets => |==> (allocaRes ct1Fn2.allocas ab ∗ post rets))
        (fun rets => |==> tailPost rets) (fun o _ => onExit o) 13 [.int .w64 pbPtr] := by
  have h80 : (ptsToUninit pbPtr 0x48 ∗ ptsToUninit (pbPtr + 0x48#64) 0x38) ⊢ ptsToUninit pbPtr 0x80 := by
    rw [← ptsToUninit_add (addr := pbPtr) (m := 0x48) (n := 0x38) (by decide)]; exact Entails.rfl
  have h17 :
      (|==> (Fpost ∗ ptsToUninit (ab 0) 128 ∗ ptsToUninit pbPtr 0x30 ∗
        ptsToU64 (pbPtr + 0x30#64) .full (BitVec.ofNat 64 capC) ∗ ptsToU64 (pbPtr + 0x38#64) .full bufC ∗
        ptsToU64 (pbPtr + 0x40#64) .full lenC ∗
        (if capC = 0 then emp else ptsToUninit bufC capC ∗ m.Block bufC capC) ∗
        ptsToUninit (pbPtr + 0x48#64) 0x38 ∗ m.Heap pa sa)) ⊢
        wpBlockTerm arm64V4Arch .erased ext cfg ct1Fn2 ab
          (fun rets => |==> (allocaRes ct1Fn2.allocas ab ∗ post rets))
          (fun rets => |==> tailPost rets) (fun o _ => onExit o) 17 [.int .w64 pbPtr] := by
    prog_enter; refine wp_bupd_enter Entails.rfl ?_; prog_steps_block
    by_cases hc0 : capC = 0
    · subst hc0; simp only [↓reduceIte, emp_sepConj]
      prog_branch_true; prog_enter; prog_steps_block
      refine bupd_in (merge_uninit_hdr24 pbPtr 0x30 0#64 bufC lenC (by decide) hc24) (by sep_frame; exact Entails.rfl) ?_
      sep_rw [h80]; exact Entails.trans (by sep_perm) hPost
    · simp only [hc0, ↓reduceIte]
      have hne0 : (BitVec.ofNat 64 capC == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; exact fun h => hc0 ((ofNat64_eq_zero_iff_of_lt hc63).mp h)
      prog_branch_false; prog_enter; prog_steps_block
      refine step_tailCall_dealloc hab128 (hDeallocTail bufC capC) rfl hcne (F := _) (by sep_perm) ?_
      refine bupd_in (merge_uninit_hdr24 pbPtr 0x30 (BitVec.ofNat 64 capC) bufC lenC (by decide) hc24) (by sep_frame; exact Entails.rfl) ?_
      sep_rw [h80]; exact Entails.trans (by sep_perm) hTail
  have h15 :
      (|==> (Fpost ∗ ptsToUninit (ab 0) 128 ∗ ptsToUninit pbPtr 0x18 ∗
        ptsToU64 (pbPtr + 0x18#64) .full (BitVec.ofNat 64 capE) ∗ ptsToU64 (pbPtr + 0x20#64) .full bufE ∗
        ptsToU64 (pbPtr + 0x28#64) .full lenE ∗
        (if capE = 0 then emp else ptsToUninit bufE capE ∗ m.Block bufE capE) ∗
        ptsToU64 (pbPtr + 0x30#64) .full (BitVec.ofNat 64 capC) ∗ ptsToU64 (pbPtr + 0x38#64) .full bufC ∗
        ptsToU64 (pbPtr + 0x40#64) .full lenC ∗
        (if capC = 0 then emp else ptsToUninit bufC capC ∗ m.Block bufC capC) ∗
        ptsToUninit (pbPtr + 0x48#64) 0x38 ∗ m.Heap pa sa)) ⊢
        wpBlockTerm arm64V4Arch .erased ext cfg ct1Fn2 ab
          (fun rets => |==> (allocaRes ct1Fn2.allocas ab ∗ post rets))
          (fun rets => |==> tailPost rets) (fun o _ => onExit o) 15 [.int .w64 pbPtr] := by
    prog_enter; refine wp_bupd_enter Entails.rfl ?_; prog_steps_block
    by_cases he0 : capE = 0
    · subst he0; simp only [↓reduceIte, emp_sepConj]
      prog_branch_true; refine Entails.trans ?_ h17
      refine bupd_in (merge_uninit_hdr24 pbPtr 0x18 0#64 bufE lenE (by decide) he24) (by sep_frame; exact Entails.rfl) ?_
      exact Entails.trans (by sep_perm) (bupd_intro _)
    · simp only [he0, ↓reduceIte]
      have hne0 : (BitVec.ofNat 64 capE == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; exact fun h => he0 ((ofNat64_eq_zero_iff_of_lt he63).mp h)
      prog_branch_false; prog_enter; prog_steps_block
      refine step_call_dealloc (hDealloc bufE capE) rfl hene (F := _) (by sep_perm) ?_
      prog_steps 1; refine Entails.trans ?_ h17
      refine bupd_in (merge_uninit_hdr24 pbPtr 0x18 (BitVec.ofNat 64 capE) bufE lenE (by decide) he24) (by sep_frame; exact Entails.rfl) ?_
      exact Entails.trans (by sep_perm) (bupd_intro _)
  prog_enter; refine wp_bupd_enter Entails.rfl ?_; prog_steps_block
  by_cases hh0 : capH = 0
  · subst hh0; simp only [↓reduceIte, emp_sepConj]
    prog_branch_true; refine Entails.trans ?_ h15
    refine bupd_in (forget_vec_hdr24 pbPtr 0#64 bufH lenH hh24) (by sep_frame; exact Entails.rfl) ?_
    exact Entails.trans (by sep_perm) (bupd_intro _)
  · simp only [hh0, ↓reduceIte]
    have hne0 : (BitVec.ofNat 64 capH == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; exact fun h => hh0 ((ofNat64_eq_zero_iff_of_lt hh63).mp h)
    prog_branch_false; prog_enter; prog_steps_block
    refine step_call_dealloc (hDealloc bufH capH) rfl hhne (F := _) (by sep_perm) ?_
    prog_steps 1; refine Entails.trans ?_ h15
    refine bupd_in (forget_vec_hdr24 pbPtr (BitVec.ofNat 64 capH) bufH lenH hh24) (by sep_frame; exact Entails.rfl) ?_
    exact Entails.trans (by sep_perm) (bupd_intro _)

private theorem wp_err_8 {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (outPtr pbPtr : BitVec 64)
    (pb : V1State.Unchunked.Ct1Sent) (pa sa : Nat)
    (capH capE capC : Nat) (bufH bufE bufC : BitVec 64)
    (u0 : BitVec 64) (b8 : BitVec 8) (bs23 tail96 : List (BitVec 8))
    (post tailPost : List Val → SepProp)
    (hab128 : (ab 0).toNat + 128 ≤ 2 ^ 64)
    (hout_bnd : outPtr.toNat + 0x80 ≤ 2 ^ 64) (hbs23 : bs23.length = 23) (htail96 : tail96.length = 96)
    (hh24 : pbPtr.toNat + 24 ≤ 2 ^ 64) (hh_le : pb.hdr.length ≤ capH) (hh63 : capH < 2 ^ 63) (hhne : bufH ≠ 0#64)
    (he24 : (pbPtr + 0x18#64).toNat + 24 ≤ 2 ^ 64) (he_le : pb.es.length ≤ capE) (he63 : capE < 2 ^ 63) (hene : bufE ≠ 0#64)
    (hc24 : (pbPtr + 0x30#64).toNat + 24 ≤ 2 ^ 64) (hc_le : pb.ct1.length ≤ capC) (hc63 : capC < 2 ^ 63) (hcne : bufC ≠ 0#64)
    (hDealloc : ∀ ptr req, ext.calls 1 2 (deallocV4Spec m ptr req pa sa))
    (hDeallocTail : ∀ ptr req,
      ext.calls 3 2 (ProofLib.Arm64.V4.V4CallSpec.withTailAlloca ct1Fn2.allocas ab (deallocV4Spec m ptr req pa sa)))
    (hPost : (ptsToUninit (ab 0) 128 ∗
      Ct1SentResultOwn (F := F) m.Block outPtr .full (.error (.err .stateDecode)) ∗
      ptsToUninit pbPtr 0x80 ∗ m.Heap pa sa) ⊢ |==> (allocaRes ct1Fn2.allocas ab ∗ post []))
    (hTail : (Ct1SentResultOwn (F := F) m.Block outPtr .full (.error (.err .stateDecode)) ∗
      ptsToUninit pbPtr 0x80 ∗ m.Heap pa sa) ⊢ |==> tailPost []) :
    (ptsToUninit (ab 0) 128 ∗ ptsToU64 outPtr .full u0 ∗ ptsToU8 (outPtr + 8#64) .full b8 ∗
      ptsTo (outPtr + 9#64) .full bs23 ∗ ptsTo (outPtr + 0x20#64) .full tail96 ∗
      ptsToU64 pbPtr .full (BitVec.ofNat 64 capH) ∗ ptsToU64 (pbPtr + 8#64) .full bufH ∗
      ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.hdr.length) ∗
      (if capH = 0 then emp else ptsTo bufH .full pb.hdr ∗
        ptsToUninit (bufH + BitVec.ofNat 64 pb.hdr.length) (capH - pb.hdr.length) ∗ m.Block bufH capH) ∗
      ptsToU64 (pbPtr + 0x18#64) .full (BitVec.ofNat 64 capE) ∗ ptsToU64 (pbPtr + 0x20#64) .full bufE ∗
      ptsToU64 (pbPtr + 0x28#64) .full (BitVec.ofNat 64 pb.es.length) ∗
      (if capE = 0 then emp else ptsTo bufE .full pb.es ∗
        ptsToUninit (bufE + BitVec.ofNat 64 pb.es.length) (capE - pb.es.length) ∗ m.Block bufE capE) ∗
      ptsToU64 (pbPtr + 0x30#64) .full (BitVec.ofNat 64 capC) ∗ ptsToU64 (pbPtr + 0x38#64) .full bufC ∗
      ptsToU64 (pbPtr + 0x40#64) .full (BitVec.ofNat 64 pb.ct1.length) ∗
      (if capC = 0 then emp else ptsTo bufC .full pb.ct1 ∗
        ptsToUninit (bufC + BitVec.ofNat 64 pb.ct1.length) (capC - pb.ct1.length) ∗ m.Block bufC capC) ∗
      OptProtoAuthenticatorOwn m.Block (pbPtr + 0x48#64) .full pb.auth ∗
      ptsToU64 (pbPtr + 0x78#64) .full pb.epoch ∗ m.Heap pa sa) ⊢
      wpBlockTerm arm64V4Arch .erased ext cfg ct1Fn2 ab
        (fun rets => |==> (allocaRes ct1Fn2.allocas ab ∗ post rets))
        (fun rets => |==> tailPost rets) (fun o _ => onExit o) 8 [.int .w64 outPtr, .int .w64 pbPtr] := by
  have hwH := weaken_ite_buf m bufH pb.hdr capH hh_le (by omega)
  have hwE := weaken_ite_buf m bufE pb.es capE he_le (by omega)
  have hwC := weaken_ite_buf m bufC pb.ct1 capC hc_le (by omega)
  have hwEp := forget_u64 (pbPtr + 0x78#64) pb.epoch
  have h38 : (ptsToUninit (pbPtr + 0x48#64) 0x30 ∗ ptsToUninit (pbPtr + 0x78#64) 8) ⊢
      ptsToUninit (pbPtr + 0x48#64) 0x38 := by
    rw [show pbPtr + 0x78#64 = (pbPtr + 0x48#64) + 0x30#64 by rw [BitVec.add_assoc]; rfl,
        ← ptsToUninit_add (addr := pbPtr + 0x48#64) (m := 0x30) (n := 8) (by decide)]
    exact Entails.rfl
  have hpack := pack_ct1Sent_err (F := F) m.Block outPtr bs23 tail96 hout_bnd hbs23 htail96
  have h13 := wp_err_tail_13 m ext cfg ab pbPtr pa sa capH capE capC bufH bufE bufC
    (BitVec.ofNat 64 pb.hdr.length) (BitVec.ofNat 64 pb.es.length) (BitVec.ofNat 64 pb.ct1.length)
    (Ct1SentResultOwn (F := F) m.Block outPtr .full (.error (.err .stateDecode))) post tailPost
    hab128 hh24 hh63 hhne he24 he63 hene hc24 hc63 hcne hDealloc hDeallocTail hPost hTail
  cases hauth : pb.auth with
  | none =>
    dsimp only [OptProtoAuthenticatorOwn]
    refine Entails.trans (show _ ⊢ (∃ₛ authTail : List (BitVec 8),
      ⌜(pbPtr + 0x48#64).toNat + 0x30 ≤ 2 ^ 64 ∧ authTail.length = 40⌝ ∗
      ptsToU64 (pbPtr + 0x48#64) .full vecNoneNicheWord ∗
      ptsTo ((pbPtr + 0x48#64) + 8#64) .full authTail) ∗ _ by sep_perm) ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun authTail => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hatail⟩ => ?_
    prog_enter; prog_steps_block; prog_branch_true
    refine Entails.trans ?_ h13
    sep_rw [hpack]
    refine bupd_in hwH (by sep_frame; exact Entails.rfl) ?_
    refine bupd_in hwE (by sep_frame; exact Entails.rfl) ?_
    refine bupd_in hwC (by sep_frame; exact Entails.rfl) ?_
    refine bupd_in hwEp (by sep_frame; exact Entails.rfl) ?_
    refine bupd_in (forget_optProtoAuth_none (pbPtr + 0x48#64) authTail hatail) (by sep_frame; exact Entails.rfl) ?_
    sep_rw [h38]; exact Entails.trans (by sep_perm) (bupd_intro _)
  | some a =>
    dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn]
    refine Entails.trans (show _ ⊢ (⌜(pbPtr + 0x48#64).toNat + 0x30 ≤ 2 ^ 64⌝ ∗
      SpqrByteVecOwn m.Block (pbPtr + 0x48#64) .full a.rootKey ∗
      SpqrByteVecOwn m.Block ((pbPtr + 0x48#64) + 24#64) .full a.macKey) ∗ _ by sep_perm) ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
    refine unpack_vec_wp m (pbPtr + 0x48#64) a.rootKey (by sep_frame; exact Entails.rfl)
      fun capRk bufRk hr24 hr_le hr63 hrne _ => ?_
    refine unpack_vec_wp m ((pbPtr + 0x48#64) + 24#64) a.macKey (by sep_frame; exact Entails.rfl)
      fun capMk bufMk hm24 hm_le hm63 hmne _ => ?_
    have hwR := weaken_ite_buf m bufRk a.rootKey capRk hr_le (by omega)
    have hwM := weaken_ite_buf m bufMk a.macKey capMk hm_le (by omega)
    rw [show ((pbPtr + 0x48#64) + 24#64) + 8#64 = pbPtr + 0x68#64 by simp only [BitVec.add_assoc]; rfl,
        show ((pbPtr + 0x48#64) + 24#64) + 16#64 = pbPtr + 0x70#64 by simp only [BitVec.add_assoc]; rfl,
        show (pbPtr + 0x48#64) + 8#64 = pbPtr + 0x50#64 by rw [BitVec.add_assoc]; rfl,
        show (pbPtr + 0x48#64) + 16#64 = pbPtr + 0x58#64 by rw [BitVec.add_assoc]; rfl,
        show (pbPtr + 0x48#64) + 24#64 = pbPtr + 0x60#64 by rw [BitVec.add_assoc]; rfl]
    prog_enter
    refine elim_bupd_in hwH (by sep_frame; exact Entails.rfl) ?_
    refine elim_bupd_in hwE (by sep_frame; exact Entails.rfl) ?_
    refine elim_bupd_in hwC (by sep_frame; exact Entails.rfl) ?_
    refine elim_bupd_in hwR (by sep_frame; exact Entails.rfl) ?_
    refine elim_bupd_in hwM (by sep_frame; exact Entails.rfl) ?_
    refine elim_bupd_in hwEp (by sep_frame; exact Entails.rfl) ?_
    prog_steps_block
    have hnotNiche : (BitVec.ofNat 64 capRk + 1#64 == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      have h1 := congrArg BitVec.toNat heq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
    prog_branch_false; sep_rw [hpack]
    have h11 :
        (|==> (Ct1SentResultOwn (F := F) m.Block outPtr .full (.error (.err .stateDecode)) ∗
          ptsToUninit (ab 0) 128 ∗ ptsToUninit (pbPtr + 0x48#64) 0x18 ∗
          ptsToU64 (pbPtr + 0x60#64) .full (BitVec.ofNat 64 capMk) ∗ ptsToU64 (pbPtr + 0x68#64) .full bufMk ∗
          ptsToU64 (pbPtr + 0x70#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
          (if capMk = 0 then emp else ptsToUninit bufMk capMk ∗ m.Block bufMk capMk) ∗
          ptsToUninit (pbPtr + 0x78#64) 8 ∗
          ptsToU64 pbPtr .full (BitVec.ofNat 64 capH) ∗ ptsToU64 (pbPtr + 8#64) .full bufH ∗
          ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.hdr.length) ∗
          (if capH = 0 then emp else ptsToUninit bufH capH ∗ m.Block bufH capH) ∗
          ptsToU64 (pbPtr + 0x18#64) .full (BitVec.ofNat 64 capE) ∗ ptsToU64 (pbPtr + 0x20#64) .full bufE ∗
          ptsToU64 (pbPtr + 0x28#64) .full (BitVec.ofNat 64 pb.es.length) ∗
          (if capE = 0 then emp else ptsToUninit bufE capE ∗ m.Block bufE capE) ∗
          ptsToU64 (pbPtr + 0x30#64) .full (BitVec.ofNat 64 capC) ∗ ptsToU64 (pbPtr + 0x38#64) .full bufC ∗
          ptsToU64 (pbPtr + 0x40#64) .full (BitVec.ofNat 64 pb.ct1.length) ∗
          (if capC = 0 then emp else ptsToUninit bufC capC ∗ m.Block bufC capC) ∗ m.Heap pa sa)) ⊢
          wpBlockTerm arm64V4Arch .erased ext cfg ct1Fn2 ab
            (fun rets => |==> (allocaRes ct1Fn2.allocas ab ∗ post rets))
            (fun rets => |==> tailPost rets) (fun o _ => onExit o) 11 [.int .w64 pbPtr] := by
      have mergeMk (wM : BitVec 64) : (ptsToUninit (pbPtr + 0x48#64) 0x18 ∗
          ptsToU64 (pbPtr + 0x60#64) .full wM ∗ ptsToU64 (pbPtr + 0x68#64) .full bufMk ∗
          ptsToU64 (pbPtr + 0x70#64) .full (BitVec.ofNat 64 a.macKey.length)) ⊢
          |==> ptsToUninit (pbPtr + 0x48#64) 0x30 := by
        have hm := merge_uninit_hdr24 (pbPtr + 0x48#64) 24 wM bufMk (BitVec.ofNat 64 a.macKey.length) (by decide) hm24
        rw [show (pbPtr + 0x48#64) + 24#64 = pbPtr + 0x60#64 by rw [BitVec.add_assoc]; rfl,
            show (pbPtr + 0x48#64) + 32#64 = pbPtr + 0x68#64 by rw [BitVec.add_assoc]; rfl,
            show (pbPtr + 0x48#64) + 40#64 = pbPtr + 0x70#64 by rw [BitVec.add_assoc]; rfl] at hm
        exact hm
      prog_enter; refine wp_bupd_enter Entails.rfl ?_; prog_steps_block
      by_cases hm0 : capMk = 0
      · subst hm0; simp only [↓reduceIte, emp_sepConj]
        prog_branch_true; refine Entails.trans ?_ h13
        refine bupd_in (mergeMk 0#64) (by sep_frame; exact Entails.rfl) ?_
        sep_rw [h38]; exact Entails.trans (by sep_perm) (bupd_intro _)
      · simp only [hm0, ↓reduceIte]
        have hne0 : (BitVec.ofNat 64 capMk == 0#64) = false := by
          rw [beq_eq_false_iff_ne]; exact fun h => hm0 ((ofNat64_eq_zero_iff_of_lt hm63).mp h)
        prog_branch_false; prog_enter; prog_steps_block
        refine step_call_dealloc (hDealloc bufMk capMk) rfl hmne (F := _) (by sep_perm) ?_
        prog_steps 1; refine Entails.trans ?_ h13
        refine bupd_in (mergeMk (BitVec.ofNat 64 capMk)) (by sep_frame; exact Entails.rfl) ?_
        sep_rw [h38]; exact Entails.trans (by sep_perm) (bupd_intro _)
    have forgetRk (wR : BitVec 64) : (ptsToU64 (pbPtr + 0x48#64) .full wR ∗
        ptsToU64 (pbPtr + 0x50#64) .full bufRk ∗
        ptsToU64 (pbPtr + 0x58#64) .full (BitVec.ofNat 64 a.rootKey.length)) ⊢
        |==> ptsToUninit (pbPtr + 0x48#64) 0x18 := by
      have hf := forget_vec_hdr24 (pbPtr + 0x48#64) wR bufRk (BitVec.ofNat 64 a.rootKey.length) hr24
      rw [show (pbPtr + 0x48#64) + 8#64 = pbPtr + 0x50#64 by rw [BitVec.add_assoc]; rfl,
          show (pbPtr + 0x48#64) + 16#64 = pbPtr + 0x58#64 by rw [BitVec.add_assoc]; rfl] at hf
      exact hf
    prog_enter; prog_steps_block
    by_cases hr0 : capRk = 0
    · subst hr0; simp only [↓reduceIte, emp_sepConj]
      prog_branch_true; refine Entails.trans ?_ h11
      refine bupd_in (forgetRk 0#64) (by sep_frame; exact Entails.rfl) ?_
      exact Entails.trans (by sep_perm) (bupd_intro _)
    · simp only [hr0, ↓reduceIte]
      have hne0 : (BitVec.ofNat 64 capRk == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; exact fun h => hr0 ((ofNat64_eq_zero_iff_of_lt hr63).mp h)
      prog_branch_false; prog_enter; prog_steps_block
      refine step_call_dealloc (hDealloc bufRk capRk) rfl hrne (F := _) (by sep_perm) ?_
      prog_steps 1; refine Entails.trans ?_ h11
      refine bupd_in (forgetRk (BitVec.ofNat 64 capRk)) (by sep_frame; exact Entails.rfl) ?_
      exact Entails.trans (by sep_perm) (bupd_intro _)

private theorem pack_ct1Sent_ok {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (outPtr : BitVec 64) (pb : V1State.Unchunked.Ct1Sent)
    (a : ProtoAuthenticator)
    (capOrk capOmk capH capE capC : Nat) (bufOrk bufOmk bufH bufE bufC : BitVec 64)
    (hout_bnd : outPtr.toNat + 0x80 ≤ 2 ^ 64)
    (hh_len : pb.hdr.length = HEADER_SIZE) (he_len : pb.es.length = ENCAPSULATION_STATE_SIZE)
    (hc_len : pb.ct1.length = CIPHERTEXT1_SIZE) (hauth : pb.auth = some a)
    (hork_le : (Authenticator.fromPb a).rootKey.length ≤ capOrk) (hork63 : capOrk < 2 ^ 63)
    (hork_ne : bufOrk ≠ 0#64) (hork_bnd : bufOrk.toNat + capOrk ≤ 2 ^ 64)
    (homk_le : (Authenticator.fromPb a).macKey.length ≤ capOmk) (homk63 : capOmk < 2 ^ 63)
    (homk_ne : bufOmk ≠ 0#64) (homk_bnd : bufOmk.toNat + capOmk ≤ 2 ^ 64)
    (hh_le : pb.hdr.length ≤ capH) (hh63 : capH < 2 ^ 63) (hh_ne : bufH ≠ 0#64) (hh_bnd : bufH.toNat + capH ≤ 2 ^ 64)
    (he_le : pb.es.length ≤ capE) (he63 : capE < 2 ^ 63) (he_ne : bufE ≠ 0#64) (he_bnd : bufE.toNat + capE ≤ 2 ^ 64)
    (hc_le : pb.ct1.length ≤ capC) (hc63 : capC < 2 ^ 63) (hc_ne : bufC ≠ 0#64) (hc_bnd : bufC.toNat + capC ≤ 2 ^ 64) :
    (ptsToU64 outPtr .full (BitVec.ofNat 64 capOrk) ∗ ptsToU64 (outPtr + 8#64) .full bufOrk ∗
      ptsToU64 (outPtr + 0x10#64) .full (BitVec.ofNat 64 (Authenticator.fromPb a).rootKey.length) ∗
      (if capOrk = 0 then emp else ptsTo bufOrk .full (Authenticator.fromPb a).rootKey ∗
        ptsToUninit (bufOrk + BitVec.ofNat 64 (Authenticator.fromPb a).rootKey.length)
          (capOrk - (Authenticator.fromPb a).rootKey.length) ∗ m.Block bufOrk capOrk) ∗
      ptsToU64 (outPtr + 0x18#64) .full (BitVec.ofNat 64 capOmk) ∗ ptsToU64 (outPtr + 0x20#64) .full bufOmk ∗
      ptsToU64 (outPtr + 0x28#64) .full (BitVec.ofNat 64 (Authenticator.fromPb a).macKey.length) ∗
      (if capOmk = 0 then emp else ptsTo bufOmk .full (Authenticator.fromPb a).macKey ∗
        ptsToUninit (bufOmk + BitVec.ofNat 64 (Authenticator.fromPb a).macKey.length)
          (capOmk - (Authenticator.fromPb a).macKey.length) ∗ m.Block bufOmk capOmk) ∗
      ptsToU64 (outPtr + 0x30#64) .full (BitVec.ofNat 64 capH) ∗ ptsToU64 (outPtr + 0x38#64) .full bufH ∗
      ptsToU64 (outPtr + 0x40#64) .full (BitVec.ofNat 64 pb.hdr.length) ∗
      (if capH = 0 then emp else ptsTo bufH .full pb.hdr ∗
        ptsToUninit (bufH + BitVec.ofNat 64 pb.hdr.length) (capH - pb.hdr.length) ∗ m.Block bufH capH) ∗
      ptsToU64 (outPtr + 0x48#64) .full (BitVec.ofNat 64 capE) ∗ ptsToU64 (outPtr + 0x50#64) .full bufE ∗
      ptsToU64 (outPtr + 0x58#64) .full (BitVec.ofNat 64 pb.es.length) ∗
      (if capE = 0 then emp else ptsTo bufE .full pb.es ∗
        ptsToUninit (bufE + BitVec.ofNat 64 pb.es.length) (capE - pb.es.length) ∗ m.Block bufE capE) ∗
      ptsToU64 (outPtr + 0x60#64) .full (BitVec.ofNat 64 capC) ∗ ptsToU64 (outPtr + 0x68#64) .full bufC ∗
      ptsToU64 (outPtr + 0x70#64) .full (BitVec.ofNat 64 pb.ct1.length) ∗
      (if capC = 0 then emp else ptsTo bufC .full pb.ct1 ∗
        ptsToUninit (bufC + BitVec.ofNat 64 pb.ct1.length) (capC - pb.ct1.length) ∗ m.Block bufC capC) ∗
      ptsToU64 (outPtr + 0x78#64) .full pb.epoch) ⊢
      Ct1SentResultOwn (F := F) m.Block outPtr .full (Ct1Sent.from_pb (spqrAuthApi F) pb) := by
  have hres : Ct1Sent.from_pb (spqrAuthApi F) pb = .ok
      { auth := Authenticator.fromPb a, hdr := pb.hdr, es := pb.es, ct1 := pb.ct1, epoch := pb.epoch } := by
    simp [Ct1Sent.from_pb, hh_len, he_len, hc_len, hauth, spqrAuthApi]
  rw [hres]
  have ha := pack_auth_hdrs m outPtr (Authenticator.fromPb a) capOrk bufOrk capOmk bufOmk
    (by omega) hork_le hork63 hork_ne hork_bnd homk_le homk63 homk_ne homk_bnd
  have hh := pack_byteVec_hdr m (outPtr + 0x30#64) pb.hdr capH bufH
    (add_ofNat_bound hout_bnd (by decide)) hh_le hh63 hh_ne hh_bnd
  rw [show (outPtr + 0x30#64) + 8#64 = outPtr + 0x38#64 by rw [BitVec.add_assoc]; rfl,
      show (outPtr + 0x30#64) + 16#64 = outPtr + 0x40#64 by rw [BitVec.add_assoc]; rfl] at hh
  have he := pack_byteVec_hdr m (outPtr + 0x48#64) pb.es capE bufE
    (add_ofNat_bound hout_bnd (by decide)) he_le he63 he_ne he_bnd
  rw [show (outPtr + 0x48#64) + 8#64 = outPtr + 0x50#64 by rw [BitVec.add_assoc]; rfl,
      show (outPtr + 0x48#64) + 16#64 = outPtr + 0x58#64 by rw [BitVec.add_assoc]; rfl] at he
  have hc := pack_byteVec_hdr m (outPtr + 0x60#64) pb.ct1 capC bufC
    (add_ofNat_bound hout_bnd (by decide)) hc_le hc63 hc_ne hc_bnd
  rw [show (outPtr + 0x60#64) + 8#64 = outPtr + 0x68#64 by rw [BitVec.add_assoc]; rfl,
      show (outPtr + 0x60#64) + 16#64 = outPtr + 0x70#64 by rw [BitVec.add_assoc]; rfl] at hc
  dsimp only [Ct1SentResultOwn, UnchunkedCt1SentOwn]
  refine pure_sepConj_intro_left hout_bnd ?_
  sep_rw [ha, hh, he, hc]; sep_perm

private theorem reclaim_ab0_128 (base : BitVec 64)
    (v1 v2 v3 v4 v5 v6 v7 : BitVec 128) (w8 : BitVec 64) :
    (ptsToUninit base 8 ∗
      ptsTo (base + 8#64) .full (leBytes128 v1) ∗
      ptsTo (base + 24#64) .full (leBytes128 v2) ∗
      ptsTo (base + 40#64) .full (leBytes128 v3) ∗
      ptsTo (base + 56#64) .full (leBytes128 v4) ∗
      ptsTo (base + 72#64) .full (leBytes128 v5) ∗
      ptsTo (base + 88#64) .full (leBytes128 v6) ∗
      ptsTo (base + 104#64) .full (leBytes128 v7) ∗
      ptsToU64 (base + 120#64) .full w8) ⊢ |==> ptsToUninit base 128 := by
  refine Entails.trans (AtomSep.bupd_sep_pair (bupd_intro _)
    (AtomSep.bupd_sep_pair (forget_u128 _ v1)
    (AtomSep.bupd_sep_pair (forget_u128 _ v2)
    (AtomSep.bupd_sep_pair (forget_u128 _ v3)
    (AtomSep.bupd_sep_pair (forget_u128 _ v4)
    (AtomSep.bupd_sep_pair (forget_u128 _ v5)
    (AtomSep.bupd_sep_pair (forget_u128 _ v6)
    (AtomSep.bupd_sep_pair (forget_u128 _ v7) (forget_u64 _ w8))))))))) (bupd_mono ?_)
  rw [ptsToUninit_add (addr := base) (m := 8) (n := 120) (by decide),
      ptsToUninit_add (addr := base + 8#64) (m := 16) (n := 104) (by decide),
      show (base + 8#64) + 16#64 = base + 24#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := base + 24#64) (m := 16) (n := 88) (by decide),
      show (base + 24#64) + 16#64 = base + 40#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := base + 40#64) (m := 16) (n := 72) (by decide),
      show (base + 40#64) + 16#64 = base + 56#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := base + 56#64) (m := 16) (n := 56) (by decide),
      show (base + 56#64) + 16#64 = base + 72#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := base + 72#64) (m := 16) (n := 40) (by decide),
      show (base + 72#64) + 16#64 = base + 88#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := base + 88#64) (m := 16) (n := 24) (by decide),
      show (base + 88#64) + 16#64 = base + 104#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := base + 104#64) (m := 16) (n := 8) (by decide),
      show (base + 104#64) + 16#64 = base + 120#64 by rw [BitVec.add_assoc]; rfl]
  exact Entails.rfl

private theorem reclaim_pb_72 (pbPtr : BitVec 64)
    (v1 v2 v3 : BitVec 128) (w1 w2 w3 : BitVec 64) :
    (ptsTo pbPtr .full (leBytes128 v1) ∗ ptsToU64 (pbPtr + 16#64) .full w1 ∗
      ptsTo (pbPtr + 0x18#64) .full (leBytes128 v2) ∗ ptsToU64 (pbPtr + 0x28#64) .full w2 ∗
      ptsTo (pbPtr + 0x30#64) .full (leBytes128 v3) ∗ ptsToU64 (pbPtr + 0x40#64) .full w3) ⊢
      |==> ptsToUninit pbPtr 0x48 := by
  refine Entails.trans (AtomSep.bupd_sep_pair (forget_u128 _ v1)
    (AtomSep.bupd_sep_pair (forget_u64 _ w1)
    (AtomSep.bupd_sep_pair (forget_u128 _ v2)
    (AtomSep.bupd_sep_pair (forget_u64 _ w2)
    (AtomSep.bupd_sep_pair (forget_u128 _ v3) (forget_u64 _ w3)))))) (bupd_mono ?_)
  rw [ptsToUninit_add (addr := pbPtr) (m := 16) (n := 56) (by decide),
      ptsToUninit_add (addr := pbPtr + 16#64) (m := 8) (n := 48) (by decide),
      show (pbPtr + 16#64) + 8#64 = pbPtr + 0x18#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := pbPtr + 0x18#64) (m := 16) (n := 32) (by decide),
      show (pbPtr + 0x18#64) + 16#64 = pbPtr + 0x28#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := pbPtr + 0x28#64) (m := 8) (n := 24) (by decide),
      show (pbPtr + 0x28#64) + 8#64 = pbPtr + 0x30#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := pbPtr + 0x30#64) (m := 16) (n := 8) (by decide),
      show (pbPtr + 0x30#64) + 16#64 = pbPtr + 0x40#64 by rw [BitVec.add_assoc]; rfl]
  exact Entails.rfl

private theorem wp_ok_6 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (pbPtr : BitVec 64) (pa' sa' capMk : Nat)
    (bufMk lenMk : BitVec 64) (resOwn : SepProp) (post tailPost : List Val → SepProp)
    (hab128 : (ab 0).toNat + 128 ≤ 2 ^ 64)
    (hm24 : ((pbPtr + 0x48#64) + 24#64).toNat + 24 ≤ 2 ^ 64) (hm63 : capMk < 2 ^ 63) (hmne : bufMk ≠ 0#64)
    (hDeallocTail : ∀ ptr req,
      ext.calls 3 2 (ProofLib.Arm64.V4.V4CallSpec.withTailAlloca ct1Fn2.allocas ab (deallocV4Spec m ptr req pa' sa')))
    (hPost : (ptsToUninit (ab 0) 128 ∗ resOwn ∗ ptsToUninit pbPtr 0x80 ∗ m.Heap pa' sa') ⊢
      |==> (allocaRes ct1Fn2.allocas ab ∗ post []))
    (hTail : (resOwn ∗ ptsToUninit pbPtr 0x80 ∗ m.Heap pa' sa') ⊢ |==> tailPost []) :
    (|==> (ptsToUninit (ab 0) 128 ∗ resOwn ∗ ptsToUninit pbPtr 0x60 ∗
      ptsToU64 (pbPtr + 0x60#64) .full (BitVec.ofNat 64 capMk) ∗
      ptsToU64 (pbPtr + 0x68#64) .full bufMk ∗
      ptsToU64 (pbPtr + 0x70#64) .full lenMk ∗
      (if capMk = 0 then emp else ptsToUninit bufMk capMk ∗ m.Block bufMk capMk) ∗
      ptsToUninit (pbPtr + 0x78#64) 8 ∗ m.Heap pa' sa')) ⊢
      wpBlockTerm arm64V4Arch .erased ext cfg ct1Fn2 ab
        (fun rets => |==> (allocaRes ct1Fn2.allocas ab ∗ post rets))
        (fun rets => |==> tailPost rets) (fun o _ => onExit o) 6 [.int .w64 pbPtr] := by
  have hm24' : (pbPtr + 0x60#64).toNat + 24 ≤ 2 ^ 64 := by
    rwa [show (pbPtr + 0x48#64) + 24#64 = pbPtr + 0x60#64 by rw [BitVec.add_assoc]; rfl] at hm24
  have h80 : (ptsToUninit pbPtr 0x78 ∗ ptsToUninit (pbPtr + 0x78#64) 8) ⊢ ptsToUninit pbPtr 0x80 := by
    rw [← ptsToUninit_add (addr := pbPtr) (m := 0x78) (n := 8) (by decide)]; exact Entails.rfl
  prog_enter; refine wp_bupd_enter Entails.rfl ?_; prog_steps_block
  by_cases hm0 : capMk = 0
  · subst hm0; simp only [↓reduceIte, emp_sepConj]
    prog_branch_true; prog_enter; prog_steps_block
    refine bupd_in (merge_uninit_hdr24 pbPtr 0x60 0#64 bufMk lenMk (by decide) hm24') (by sep_frame; exact Entails.rfl) ?_
    sep_rw [h80]; exact Entails.trans (by sep_perm) hPost
  · simp only [hm0, ↓reduceIte]
    have hne0 : (BitVec.ofNat 64 capMk == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; exact fun h => hm0 ((ofNat64_eq_zero_iff_of_lt hm63).mp h)
    prog_branch_false; prog_enter; prog_steps_block
    refine step_tailCall_dealloc hab128 (hDeallocTail bufMk capMk) rfl hmne (F := _) (by sep_perm) ?_
    refine bupd_in (merge_uninit_hdr24 pbPtr 0x60 (BitVec.ofNat 64 capMk) bufMk lenMk (by decide) hm24') (by sep_frame; exact Entails.rfl) ?_
    sep_rw [h80]; exact Entails.trans (by sep_perm) hTail

private structure Hide (P : Prop) : Prop where
  val : P

private theorem wp_ok_4 {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (m : MallocngIface onExit pl) (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (outPtr pbPtr : BitVec 64)
    (pb : V1State.Unchunked.Ct1Sent) (a : ProtoAuthenticator) (pa sa : Nat)
    (capH capE capC capRk capMk : Nat) (bufH bufE bufC bufRk bufMk : BitVec 64)
    (bs128 : List (BitVec 8))
    (post tailPost : List Val → SepProp)
    (hab128 : (ab 0).toNat + 128 ≤ 2 ^ 64)
    (hout_bnd : outPtr.toNat + 0x80 ≤ 2 ^ 64) (hbs128 : bs128.length = 0x80)
    (hh_len : pb.hdr.length = HEADER_SIZE) (he_len : pb.es.length = ENCAPSULATION_STATE_SIZE)
    (hc_len : pb.ct1.length = CIPHERTEXT1_SIZE) (hauth : pb.auth = some a)
    (hh_le : pb.hdr.length ≤ capH) (hh63 : capH < 2 ^ 63) (hhne : bufH ≠ 0#64) (hhbnd : bufH.toNat + capH ≤ 2 ^ 64)
    (he_le : pb.es.length ≤ capE) (he63 : capE < 2 ^ 63) (hene : bufE ≠ 0#64) (hebnd : bufE.toNat + capE ≤ 2 ^ 64)
    (hc_le : pb.ct1.length ≤ capC) (hc63 : capC < 2 ^ 63) (hcne : bufC ≠ 0#64) (hcbnd : bufC.toNat + capC ≤ 2 ^ 64)
    (ha48 : (pbPtr + 0x48#64).toNat + 0x30 ≤ 2 ^ 64)
    (hr24 : (pbPtr + 0x48#64).toNat + 24 ≤ 2 ^ 64) (hr_le : a.rootKey.length ≤ capRk) (hr63 : capRk < 2 ^ 63)
    (hrne : bufRk ≠ 0#64) (hrbnd : bufRk.toNat + capRk ≤ 2 ^ 64)
    (hm24 : ((pbPtr + 0x48#64) + 24#64).toNat + 24 ≤ 2 ^ 64) (hm_le : a.macKey.length ≤ capMk) (hm63 : capMk < 2 ^ 63)
    (hmne : bufMk ≠ 0#64) (hmbnd : bufMk.toNat + capMk ≤ 2 ^ 64)
    (hpa : deps.authPhysNeed a ≤ pa) (hsa : deps.authSlotsNeed a ≤ sa)
    (hAuth : ext.calls 0 1 (authV4Spec deps (ab 0 + 8#64) (pbPtr + 0x48#64) a pa sa))
    (hDealloc : ∀ ptr req pa' sa', ext.calls 1 2 (deallocV4Spec m ptr req pa' sa'))
    (hDeallocTail : ∀ ptr req pa' sa',
      ext.calls 3 2 (ProofLib.Arm64.V4.V4CallSpec.withTailAlloca ct1Fn2.allocas ab (deallocV4Spec m ptr req pa' sa')))
    (hPost : ∀ pa' sa', pa - deps.authPhysNeed a ≤ pa' → sa - deps.authSlotsNeed a ≤ sa' →
      (ptsToUninit (ab 0) 128 ∗
        Ct1SentResultOwn (F := F) m.Block outPtr .full (Ct1Sent.from_pb (spqrAuthApi F) pb) ∗
        ptsToUninit pbPtr 0x80 ∗ m.Heap pa' sa') ⊢ |==> (allocaRes ct1Fn2.allocas ab ∗ post []))
    (hTail : ∀ pa' sa', pa - deps.authPhysNeed a ≤ pa' → sa - deps.authSlotsNeed a ≤ sa' →
      (Ct1SentResultOwn (F := F) m.Block outPtr .full (Ct1Sent.from_pb (spqrAuthApi F) pb) ∗
        ptsToUninit pbPtr 0x80 ∗ m.Heap pa' sa') ⊢ |==> tailPost []) :
    (ptsToUninit (ab 0) 128 ∗ ptsTo outPtr .full bs128 ∗
      ptsToU64 pbPtr .full (BitVec.ofNat 64 capH) ∗ ptsToU64 (pbPtr + 8#64) .full bufH ∗
      ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.hdr.length) ∗
      (if capH = 0 then emp else ptsTo bufH .full pb.hdr ∗
        ptsToUninit (bufH + BitVec.ofNat 64 pb.hdr.length) (capH - pb.hdr.length) ∗ m.Block bufH capH) ∗
      ptsToU64 (pbPtr + 0x18#64) .full (BitVec.ofNat 64 capE) ∗ ptsToU64 (pbPtr + 0x20#64) .full bufE ∗
      ptsToU64 (pbPtr + 0x28#64) .full (BitVec.ofNat 64 pb.es.length) ∗
      (if capE = 0 then emp else ptsTo bufE .full pb.es ∗
        ptsToUninit (bufE + BitVec.ofNat 64 pb.es.length) (capE - pb.es.length) ∗ m.Block bufE capE) ∗
      ptsToU64 (pbPtr + 0x30#64) .full (BitVec.ofNat 64 capC) ∗ ptsToU64 (pbPtr + 0x38#64) .full bufC ∗
      ptsToU64 (pbPtr + 0x40#64) .full (BitVec.ofNat 64 pb.ct1.length) ∗
      (if capC = 0 then emp else ptsTo bufC .full pb.ct1 ∗
        ptsToUninit (bufC + BitVec.ofNat 64 pb.ct1.length) (capC - pb.ct1.length) ∗ m.Block bufC capC) ∗
      ptsToU64 (pbPtr + 0x48#64) .full (BitVec.ofNat 64 capRk) ∗
      ptsToU64 ((pbPtr + 0x48#64) + 8#64) .full bufRk ∗
      ptsToU64 ((pbPtr + 0x48#64) + 16#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
      (if capRk = 0 then emp else ptsTo bufRk .full a.rootKey ∗
        ptsToUninit (bufRk + BitVec.ofNat 64 a.rootKey.length) (capRk - a.rootKey.length) ∗ m.Block bufRk capRk) ∗
      ptsToU64 ((pbPtr + 0x48#64) + 24#64) .full (BitVec.ofNat 64 capMk) ∗
      ptsToU64 (((pbPtr + 0x48#64) + 24#64) + 8#64) .full bufMk ∗
      ptsToU64 (((pbPtr + 0x48#64) + 24#64) + 16#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
      (if capMk = 0 then emp else ptsTo bufMk .full a.macKey ∗
        ptsToUninit (bufMk + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗ m.Block bufMk capMk) ∗
      ptsToU64 (pbPtr + 0x78#64) .full pb.epoch ∗ m.Heap pa sa) ⊢
      wpBlockTerm arm64V4Arch .erased ext cfg ct1Fn2 ab
        (fun rets => |==> (allocaRes ct1Fn2.allocas ab ∗ post rets))
        (fun rets => |==> tailPost rets) (fun o _ => onExit o) 4
        [.int .w64 outPtr, .int .w64 (pbPtr + 0x48#64), .int .w64 pbPtr, .int .w64 (BitVec.ofNat 64 capRk)] := by
  have hab8 : (ab 0 + 8#64).toNat + 0x30 ≤ 2 ^ 64 := add_ofNat_bound hab128 (by decide)
  -- Pre-split outPtr, ab 0, and pair pbPtr 128-bit slots BEFORE prog_enter (keeps rw off 56-op wpOps!)
  refine Entails.trans (show _ ⊢ ptsTo outPtr .full bs128 ∗ _ by sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _ (split_out128_for_ok outPtr bs128 hbs128)) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun o0 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun o1 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun o2 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun o3 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun o4 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun o5 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun o6 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun o7 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun o8 => ?_
  clear hbs128
  rw [ptsToUninit_add (addr := ab 0) (m := 8) (n := 120) (by decide),
      ptsToUninit_add (addr := ab 0 + 8#64) (m := 0x30) (n := 72) (by decide),
      show (ab 0 + 8#64) + 0x30#64 = ab 0 + 56#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := ab 0 + 56#64) (m := 16) (n := 56) (by decide),
      show (ab 0 + 56#64) + 16#64 = ab 0 + 72#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := ab 0 + 72#64) (m := 8) (n := 48) (by decide),
      show (ab 0 + 72#64) + 8#64 = ab 0 + 80#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := ab 0 + 80#64) (m := 16) (n := 32) (by decide),
      show (ab 0 + 80#64) + 16#64 = ab 0 + 96#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := ab 0 + 96#64) (m := 8) (n := 24) (by decide),
      show (ab 0 + 96#64) + 8#64 = ab 0 + 104#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := ab 0 + 104#64) (m := 16) (n := 8) (by decide),
      show (ab 0 + 104#64) + 16#64 = ab 0 + 120#64 by rw [BitVec.add_assoc]; rfl]
  have hp0 : (ptsToU64 pbPtr .full (BitVec.ofNat 64 capH) ∗ ptsToU64 (pbPtr + 8#64) .full bufH) =
      ptsTo pbPtr .full (leBytes128 (bufH ++ BitVec.ofNat 64 capH)) := (split_ptsTo128 pbPtr bufH _).symm
  have hp18 : (ptsToU64 (pbPtr + 0x18#64) .full (BitVec.ofNat 64 capE) ∗ ptsToU64 (pbPtr + 0x20#64) .full bufE) =
      ptsTo (pbPtr + 0x18#64) .full (leBytes128 (bufE ++ BitVec.ofNat 64 capE)) := by
    rw [show pbPtr + 0x20#64 = (pbPtr + 0x18#64) + 8#64 by rw [BitVec.add_assoc]; rfl]
    exact (split_ptsTo128 (pbPtr + 0x18#64) bufE _).symm
  have hp30 : (ptsToU64 (pbPtr + 0x30#64) .full (BitVec.ofNat 64 capC) ∗ ptsToU64 (pbPtr + 0x38#64) .full bufC) =
      ptsTo (pbPtr + 0x30#64) .full (leBytes128 (bufC ++ BitVec.ofNat 64 capC)) := by
    rw [show pbPtr + 0x38#64 = (pbPtr + 0x30#64) + 8#64 by rw [BitVec.add_assoc]; rfl]
    exact (split_ptsTo128 (pbPtr + 0x30#64) bufC _).symm
  have hprep := prepare_auth_half_split m (pbPtr + 0x48#64) a capRk bufRk capMk bufMk
    ha48 hr24 hr_le hr63 hrne hrbnd hm24 hm_le hm63 hmne hmbnd
  refine Entails.trans (show _ ⊢
    ((ptsToU64 pbPtr .full (BitVec.ofNat 64 capH) ∗ ptsToU64 (pbPtr + 8#64) .full bufH) ∗
     (ptsToU64 (pbPtr + 0x18#64) .full (BitVec.ofNat 64 capE) ∗ ptsToU64 (pbPtr + 0x20#64) .full bufE) ∗
     (ptsToU64 (pbPtr + 0x30#64) .full (BitVec.ofNat 64 capC) ∗ ptsToU64 (pbPtr + 0x38#64) .full bufC)) ∗ _ by sep_perm) ?_
  rw [hp0, hp18, hp30]; clear hp0 hp18 hp30
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hprep) ?_)
  clear hprep
  set_option maxRecDepth 2048 in prog_enter
  prog_steps_block
  refine step_call_auth hAuth rfl hab8 ha48 hpa hsa (Fr := _) (by sep_perm) fun _ pa' sa' hpa' hsa' => ?_
  dsimp only [AuthenticatorOwn]
  refine Entails.trans (show _ ⊢ (⌜(ab 0 + 8#64).toNat + 48 ≤ 2 ^ 64⌝ ∗
    SpqrByteVecOwn m.Block (ab 0 + 8#64) .full (Authenticator.fromPb a).rootKey ∗
    SpqrByteVecOwn m.Block ((ab 0 + 8#64) + 24#64) .full (Authenticator.fromPb a).macKey) ∗ _ by sep_perm) ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
  refine unpack_vec_wp m (ab 0 + 8#64) (Authenticator.fromPb a).rootKey (by sep_frame; exact Entails.rfl)
    fun capOrk bufOrk _ hork_le hork63 hork_ne hork_bnd => ?_
  refine unpack_vec_wp m ((ab 0 + 8#64) + 24#64) (Authenticator.fromPb a).macKey (by sep_frame; exact Entails.rfl)
    fun capOmk bufOmk _ homk_le homk63 homk_ne homk_bnd => ?_
  have ha8 : (ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 capOrk) ∗ ptsToU64 ((ab 0 + 8#64) + 8#64) .full bufOrk) =
      ptsTo (ab 0 + 8#64) .full (leBytes128 (bufOrk ++ BitVec.ofNat 64 capOrk)) := (split_ptsTo128 (ab 0 + 8#64) bufOrk _).symm
  have ha24 : (ptsToU64 ((ab 0 + 8#64) + 16#64) .full (BitVec.ofNat 64 (Authenticator.fromPb a).rootKey.length) ∗
      ptsToU64 ((ab 0 + 8#64) + 24#64) .full (BitVec.ofNat 64 capOmk)) =
      ptsTo (ab 0 + 24#64) .full (leBytes128 (BitVec.ofNat 64 capOmk ++ BitVec.ofNat 64 (Authenticator.fromPb a).rootKey.length)) := by
    rw [show (ab 0 + 8#64) + 16#64 = ab 0 + 24#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 8#64) + 24#64 = (ab 0 + 24#64) + 8#64 by simp only [BitVec.add_assoc]; rfl]
    exact (split_ptsTo128 (ab 0 + 24#64) _ _).symm
  have ha40 : (ptsToU64 (((ab 0 + 8#64) + 24#64) + 8#64) .full bufOmk ∗
      ptsToU64 (((ab 0 + 8#64) + 24#64) + 16#64) .full (BitVec.ofNat 64 (Authenticator.fromPb a).macKey.length)) =
      ptsTo (ab 0 + 40#64) .full (leBytes128 (BitVec.ofNat 64 (Authenticator.fromPb a).macKey.length ++ bufOmk)) := by
    rw [show ((ab 0 + 8#64) + 24#64) + 8#64 = ab 0 + 40#64 by simp only [BitVec.add_assoc]; rfl,
        show ((ab 0 + 8#64) + 24#64) + 16#64 = (ab 0 + 40#64) + 8#64 by simp only [BitVec.add_assoc]; rfl]
    exact (split_ptsTo128 (ab 0 + 40#64) _ bufOmk).symm
  refine Entails.trans (show _ ⊢
    ((ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 capOrk) ∗ ptsToU64 ((ab 0 + 8#64) + 8#64) .full bufOrk) ∗
     (ptsToU64 ((ab 0 + 8#64) + 16#64) .full (BitVec.ofNat 64 (Authenticator.fromPb a).rootKey.length) ∗
      ptsToU64 ((ab 0 + 8#64) + 24#64) .full (BitVec.ofNat 64 capOmk)) ∗
     (ptsToU64 (((ab 0 + 8#64) + 24#64) + 8#64) .full bufOmk ∗
      ptsToU64 (((ab 0 + 8#64) + 24#64) + 16#64) .full (BitVec.ofNat 64 (Authenticator.fromPb a).macKey.length))) ∗ _ by sep_perm) ?_
  refine Entails.trans (by rw [ha8, ha24, ha40]; exact Entails.rfl) ?_
  clear ha8 ha24 ha40
  -- Hide all Nat bounds so internal `omega` calls inside `prog_steps` see zero Nat context!
  have hHide : Hide (
      (ab 0).toNat + 128 ≤ 2 ^ 64 ∧ outPtr.toNat + 0x80 ≤ 2 ^ 64 ∧
      pb.hdr.length = HEADER_SIZE ∧ pb.es.length = ENCAPSULATION_STATE_SIZE ∧
      pb.ct1.length = CIPHERTEXT1_SIZE ∧ pb.auth = some a ∧
      pb.hdr.length ≤ capH ∧ capH < 2 ^ 63 ∧ bufH ≠ 0#64 ∧ bufH.toNat + capH ≤ 2 ^ 64 ∧
      pb.es.length ≤ capE ∧ capE < 2 ^ 63 ∧ bufE ≠ 0#64 ∧ bufE.toNat + capE ≤ 2 ^ 64 ∧
      pb.ct1.length ≤ capC ∧ capC < 2 ^ 63 ∧ bufC ≠ 0#64 ∧ bufC.toNat + capC ≤ 2 ^ 64 ∧
      (pbPtr + 0x48#64).toNat + 24 ≤ 2 ^ 64 ∧ a.rootKey.length ≤ capRk ∧ capRk < 2 ^ 63 ∧ bufRk ≠ 0#64 ∧ bufRk.toNat + capRk ≤ 2 ^ 64 ∧
      ((pbPtr + 0x48#64) + 24#64).toNat + 24 ≤ 2 ^ 64 ∧ a.macKey.length ≤ capMk ∧ capMk < 2 ^ 63 ∧ bufMk ≠ 0#64 ∧ bufMk.toNat + capMk ≤ 2 ^ 64 ∧
      (Authenticator.fromPb a).rootKey.length ≤ capOrk ∧ capOrk < 2 ^ 63 ∧ bufOrk ≠ 0#64 ∧ bufOrk.toNat + capOrk ≤ 2 ^ 64 ∧
      (Authenticator.fromPb a).macKey.length ≤ capOmk ∧ capOmk < 2 ^ 63 ∧ bufOmk ≠ 0#64 ∧ bufOmk.toNat + capOmk ≤ 2 ^ 64 ∧
      pa - deps.authPhysNeed a ≤ pa' ∧ sa - deps.authSlotsNeed a ≤ sa') :=
    ⟨⟨hab128, hout_bnd, hh_len, he_len, hc_len, hauth, hh_le, hh63, hhne, hhbnd, he_le, he63, hene, hebnd,
      hc_le, hc63, hcne, hcbnd, hr24, hr_le, hr63, hrne, hrbnd, hm24, hm_le, hm63, hmne, hmbnd,
      hork_le, hork63, hork_ne, hork_bnd, homk_le, homk63, homk_ne, homk_bnd, hpa', hsa'⟩⟩
  clear hab128 hab8 ha48 hpa hsa hAuth hout_bnd hh_len he_len hc_len hauth hh_le hh63 hhne hhbnd
    he_le he63 hene hebnd hc_le hc63 hcne hcbnd hr24 hr_le hr63 hrne hrbnd
    hm24 hm_le hm63 hmne hmbnd hork_le hork63 hork_ne hork_bnd homk_le homk63 homk_ne homk_bnd hpa' hsa'
  generalize hvH : (bufH ++ BitVec.ofNat 64 capH) = vH
  generalize hvE : (bufE ++ BitVec.ofNat 64 capE) = vE
  generalize hvC : (bufC ++ BitVec.ofNat 64 capC) = vC
  generalize hvOrk : (bufOrk ++ BitVec.ofNat 64 capOrk) = vOrk
  generalize hvOmk1 : (BitVec.ofNat 64 capOmk ++ BitVec.ofNat 64 (Authenticator.fromPb a).rootKey.length) = vOmk1
  generalize hvOmk2 : (BitVec.ofNat 64 (Authenticator.fromPb a).macKey.length ++ bufOmk) = vOmk2
  -- Collapse untouched frame into a single opaque SepProp atom during 50-op stepping!
  let FrAtom : SepProp :=
    ptsToUninit (ab 0) 8 ∗
    ProtoAuthenticatorOwn m.Block (pbPtr + 0x48#64) dqHalf a ∗
    BorrowedVecHalf m (pbPtr + 0x48#64) a.rootKey capRk bufRk ∗
    BorrowedVecHalf m ((pbPtr + 0x48#64) + 24#64) a.macKey capMk bufMk ∗
    (if capOrk = 0 then emp else ptsTo bufOrk .full (Authenticator.fromPb a).rootKey ∗
      ptsToUninit (bufOrk + BitVec.ofNat 64 (Authenticator.fromPb a).rootKey.length)
        (capOrk - (Authenticator.fromPb a).rootKey.length) ∗ m.Block bufOrk capOrk) ∗
    (if capOmk = 0 then emp else ptsTo bufOmk .full (Authenticator.fromPb a).macKey ∗
      ptsToUninit (bufOmk + BitVec.ofNat 64 (Authenticator.fromPb a).macKey.length)
        (capOmk - (Authenticator.fromPb a).macKey.length) ∗ m.Block bufOmk capOmk) ∗
    (if capH = 0 then emp else ptsTo bufH .full pb.hdr ∗
      ptsToUninit (bufH + BitVec.ofNat 64 pb.hdr.length) (capH - pb.hdr.length) ∗ m.Block bufH capH) ∗
    (if capE = 0 then emp else ptsTo bufE .full pb.es ∗
      ptsToUninit (bufE + BitVec.ofNat 64 pb.es.length) (capE - pb.es.length) ∗ m.Block bufE capE) ∗
    (if capC = 0 then emp else ptsTo bufC .full pb.ct1 ∗
      ptsToUninit (bufC + BitVec.ofNat 64 pb.ct1.length) (capC - pb.ct1.length) ∗ m.Block bufC capC) ∗
    ptsToU64 (pbPtr + 0x78#64) .full pb.epoch ∗ m.Heap pa' sa'
  refine Entails.trans (show _ ⊢ (ptsTo pbPtr .full (leBytes128 vH) ∗
    ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.hdr.length) ∗
    ptsTo (pbPtr + 0x18#64) .full (leBytes128 vE) ∗
    ptsToU64 (pbPtr + 0x28#64) .full (BitVec.ofNat 64 pb.es.length) ∗
    ptsTo (pbPtr + 0x30#64) .full (leBytes128 vC) ∗
    ptsToU64 (pbPtr + 0x40#64) .full (BitVec.ofNat 64 pb.ct1.length) ∗
    ptsTo (ab 0 + 8#64) .full (leBytes128 vOrk) ∗
    ptsTo (ab 0 + 24#64) .full (leBytes128 vOmk1) ∗
    ptsTo (ab 0 + 40#64) .full (leBytes128 vOmk2) ∗
    ptsToUninit (ab 0 + 56#64) 16 ∗ ptsToUninit (ab 0 + 72#64) 8 ∗
    ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 8 ∗
    ptsToUninit (ab 0 + 104#64) 16 ∗ ptsToUninit (ab 0 + 120#64) 8 ∗
    ptsTo outPtr .full (leBytes128 o0) ∗ ptsTo (outPtr + 0x10#64) .full (leBytes128 o1) ∗
    ptsTo (outPtr + 0x20#64) .full (leBytes128 o2) ∗ ptsTo (outPtr + 0x30#64) .full (leBytes128 o3) ∗
    ptsTo (outPtr + 0x40#64) .full (leBytes128 o4) ∗ ptsTo (outPtr + 0x50#64) .full (leBytes128 o5) ∗
    ptsTo (outPtr + 0x60#64) .full (leBytes128 o6) ∗ ptsToU64 (outPtr + 0x70#64) .full o7 ∗
    ptsToU64 (outPtr + 0x78#64) .full o8 ∗ FrAtom) by dsimp only [FrAtom]; sep_perm) ?_
  prog_steps 36
  -- Re-pair ab 0 + 72 (8B lenH), ab 0 + 80 (16B vE), ab 0 + 96 (8B lenE)
  have hrepair : (ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 pb.hdr.length) ∗
      ptsTo (ab 0 + 80#64) .full (leBytes128 vE) ∗
      ptsToU64 (ab 0 + 96#64) .full (BitVec.ofNat 64 pb.es.length)) =
      (ptsTo (ab 0 + 72#64) .full (leBytes128 (BitVec.ofNat 64 capE ++ BitVec.ofNat 64 pb.hdr.length)) ∗
       ptsTo (ab 0 + 88#64) .full (leBytes128 (BitVec.ofNat 64 pb.es.length ++ bufE))) := by
    rw [← hvE, split_ptsTo128 (ab 0 + 80#64) bufE (BitVec.ofNat 64 capE),
        show (ab 0 + 80#64) + 8#64 = ab 0 + 88#64 by rw [BitVec.add_assoc]; rfl,
        split_ptsTo128 (ab 0 + 72#64) _ _, split_ptsTo128 (ab 0 + 88#64) _ bufE,
        show (ab 0 + 72#64) + 8#64 = ab 0 + 80#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 88#64) + 8#64 = ab 0 + 96#64 by rw [BitVec.add_assoc]; rfl]
    simp only [sepConj_assoc]
  refine Entails.trans (show _ ⊢ ((ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 pb.hdr.length) ∗
      ptsTo (ab 0 + 80#64) .full (leBytes128 vE) ∗
      ptsToU64 (ab 0 + 96#64) .full (BitVec.ofNat 64 pb.es.length)) ∗ _) by sep_perm) ?_
  refine Entails.trans (by rw [hrepair]; exact Entails.rfl) ?_
  clear hrepair
  generalize hvHE : (BitVec.ofNat 64 capE ++ BitVec.ofNat 64 pb.hdr.length) = vHE
  generalize hvEE : (BitVec.ofNat 64 pb.es.length ++ bufE) = vEE
  prog_steps_block
  dsimp only [FrAtom]
  rcases hHide.val with ⟨hab128, hout_bnd, hh_len, he_len, hc_len, hauth, hh_le, hh63, hhne, hhbnd,
    he_le, he63, hene, hebnd, hc_le, hc63, hcne, hcbnd, hr24, hr_le, hr63, hrne, hrbnd,
    hm24, hm_le, hm63, hmne, hmbnd, hork_le, hork63, hork_ne, hork_bnd,
    homk_le, homk63, homk_ne, homk_bnd, hpa', hsa'⟩
  have hreclaimAb := reclaim_ab0_128 (ab 0) vOrk vOmk1 vOmk2 vH vHE vEE vC (BitVec.ofNat 64 pb.ct1.length)
  have hreclaimPb := reclaim_pb_72 pbPtr vH vE vC (BitVec.ofNat 64 pb.hdr.length) (BitVec.ofNat 64 pb.es.length) (BitVec.ofNat 64 pb.ct1.length)
  have hrejoin := rejoin_auth_half_reclaim m (pbPtr + 0x48#64) a capRk bufRk capMk bufMk
    hr_le hr63 hrbnd hm_le hm63 hmbnd
  rw [show ((pbPtr + 0x48#64) + 24#64) + 16#64 = pbPtr + 0x70#64 by simp only [BitVec.add_assoc]; rfl,
      show ((pbPtr + 0x48#64) + 24#64) + 8#64 = pbPtr + 0x68#64 by simp only [BitVec.add_assoc]; rfl,
      show (pbPtr + 0x48#64) + 24#64 = pbPtr + 0x60#64 by rw [BitVec.add_assoc]; rfl,
      show (pbPtr + 0x48#64) + 16#64 = pbPtr + 0x58#64 by rw [BitVec.add_assoc]; rfl,
      show (pbPtr + 0x48#64) + 8#64 = pbPtr + 0x50#64 by rw [BitVec.add_assoc]; rfl] at hrejoin
  have hpackOut :
      (ptsTo outPtr .full (leBytes128 vOrk) ∗ ptsTo (outPtr + 0x10#64) .full (leBytes128 vOmk1) ∗
        ptsTo (outPtr + 0x20#64) .full (leBytes128 vOmk2) ∗ ptsTo (outPtr + 0x30#64) .full (leBytes128 vH) ∗
        ptsTo (outPtr + 0x40#64) .full (leBytes128 vHE) ∗ ptsTo (outPtr + 0x50#64) .full (leBytes128 vEE) ∗
        ptsTo (outPtr + 0x60#64) .full (leBytes128 vC) ∗
        ptsToU64 (outPtr + 0x70#64) .full (BitVec.ofNat 64 pb.ct1.length) ∗
        ptsToU64 (outPtr + 0x78#64) .full pb.epoch ∗
        (if capOrk = 0 then emp else ptsTo bufOrk .full (Authenticator.fromPb a).rootKey ∗
          ptsToUninit (bufOrk + BitVec.ofNat 64 (Authenticator.fromPb a).rootKey.length)
            (capOrk - (Authenticator.fromPb a).rootKey.length) ∗ m.Block bufOrk capOrk) ∗
        (if capOmk = 0 then emp else ptsTo bufOmk .full (Authenticator.fromPb a).macKey ∗
          ptsToUninit (bufOmk + BitVec.ofNat 64 (Authenticator.fromPb a).macKey.length)
            (capOmk - (Authenticator.fromPb a).macKey.length) ∗ m.Block bufOmk capOmk) ∗
        (if capH = 0 then emp else ptsTo bufH .full pb.hdr ∗
          ptsToUninit (bufH + BitVec.ofNat 64 pb.hdr.length) (capH - pb.hdr.length) ∗ m.Block bufH capH) ∗
        (if capE = 0 then emp else ptsTo bufE .full pb.es ∗
          ptsToUninit (bufE + BitVec.ofNat 64 pb.es.length) (capE - pb.es.length) ∗ m.Block bufE capE) ∗
        (if capC = 0 then emp else ptsTo bufC .full pb.ct1 ∗
          ptsToUninit (bufC + BitVec.ofNat 64 pb.ct1.length) (capC - pb.ct1.length) ∗ m.Block bufC capC)) ⊢
        Ct1SentResultOwn (F := F) m.Block outPtr .full (Ct1Sent.from_pb (spqrAuthApi F) pb) := by
    rw [← hvOrk, ← hvOmk1, ← hvOmk2, ← hvH, ← hvHE, ← hvEE, ← hvC,
        split_ptsTo128 outPtr bufOrk _, split_ptsTo128 (outPtr + 0x10#64) _ _,
        split_ptsTo128 (outPtr + 0x20#64) _ bufOmk, split_ptsTo128 (outPtr + 0x30#64) bufH _,
        split_ptsTo128 (outPtr + 0x40#64) _ _, split_ptsTo128 (outPtr + 0x50#64) _ bufE,
        split_ptsTo128 (outPtr + 0x60#64) bufC _,
        show (outPtr + 0x10#64) + 8#64 = outPtr + 0x18#64 by rw [BitVec.add_assoc]; rfl,
        show (outPtr + 0x20#64) + 8#64 = outPtr + 0x28#64 by rw [BitVec.add_assoc]; rfl,
        show (outPtr + 0x30#64) + 8#64 = outPtr + 0x38#64 by rw [BitVec.add_assoc]; rfl,
        show (outPtr + 0x40#64) + 8#64 = outPtr + 0x48#64 by rw [BitVec.add_assoc]; rfl,
        show (outPtr + 0x50#64) + 8#64 = outPtr + 0x58#64 by rw [BitVec.add_assoc]; rfl,
        show (outPtr + 0x60#64) + 8#64 = outPtr + 0x68#64 by rw [BitVec.add_assoc]; rfl]
    refine Entails.trans (by sep_perm) (pack_ct1Sent_ok (F := F) m outPtr pb a capOrk capOmk capH capE capC
      bufOrk bufOmk bufH bufE bufC hout_bnd hh_len he_len hc_len hauth
      hork_le hork63 hork_ne hork_bnd homk_le homk63 homk_ne homk_bnd
      hh_le hh63 hhne hhbnd he_le he63 hene hebnd hc_le hc63 hcne hcbnd)
  have h6 := wp_ok_6 m ext cfg ab pbPtr pa' sa' capMk bufMk (BitVec.ofNat 64 a.macKey.length)
    (Ct1SentResultOwn (F := F) m.Block outPtr .full (Ct1Sent.from_pb (spqrAuthApi F) pb)) post tailPost
    hab128 hm24 hm63 hmne (fun ptr req => hDeallocTail ptr req pa' sa') (hPost pa' sa' hpa' hsa') (hTail pa' sa' hpa' hsa')
  have hforEp := forget_u64 (pbPtr + 0x78#64) pb.epoch
  rw [show (pbPtr + 0x48#64) + 24#64 = pbPtr + 0x60#64 by rw [BitVec.add_assoc]; rfl]
  dsimp only [ProofLib.V4.Val.encodeLE]
  sep_rw [hpackOut]
  by_cases hr0 : capRk = 0
  · subst hr0; prog_branch_true; refine Entails.trans ?_ h6
    refine bupd_in hreclaimAb (by sep_frame; exact Entails.rfl) ?_
    refine bupd_in hreclaimPb (by sep_frame; exact Entails.rfl) ?_
    refine bupd_in hforEp (by sep_frame; exact Entails.rfl) ?_
    refine bupd_in hrejoin (by sep_frame; exact Entails.rfl) ?_
    simp only [↓reduceIte, emp_sepConj]
    refine bupd_in (merge_uninit_hdr24 pbPtr 0x48 0#64 bufRk (BitVec.ofNat 64 a.rootKey.length) (by decide) hr24)
      (by sep_frame; exact Entails.rfl) ?_
    exact Entails.trans (by sep_perm) (bupd_intro _)
  · have hne0 : (BitVec.ofNat 64 capRk == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; exact fun h => hr0 ((ofNat64_eq_zero_iff_of_lt hr63).mp h)
    prog_branch_false; prog_enter
    refine elim_bupd_in hreclaimAb (by sep_frame; exact Entails.rfl) ?_
    refine elim_bupd_in hreclaimPb (by sep_frame; exact Entails.rfl) ?_
    refine elim_bupd_in hforEp (by sep_frame; exact Entails.rfl) ?_
    refine elim_bupd_in hrejoin (by sep_frame; exact Entails.rfl) ?_
    simp only [hr0, ↓reduceIte]
    prog_steps_block
    refine step_call_dealloc (hDealloc bufRk capRk pa' sa') rfl hrne (F := _) (by sep_perm) ?_
    prog_steps 1; refine Entails.trans ?_ h6
    refine bupd_in (merge_uninit_hdr24 pbPtr 0x48 (BitVec.ofNat 64 capRk) bufRk (BitVec.ofNat 64 a.rootKey.length) (by decide) hr24)
      (by sep_frame; exact Entails.rfl) ?_
    exact Entails.trans (by sep_perm) (bupd_intro _)

private theorem wp_entry_0 {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (m : MallocngIface onExit pl) (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (outPtr pbPtr : BitVec 64)
    (pb : V1State.Unchunked.Ct1Sent) (pa sa : Nat)
    (bs128 : List (BitVec 8))
    (post tailPost : List Val → SepProp)
    (hab128 : (ab 0).toNat + 128 ≤ 2 ^ 64)
    (hout_bnd : outPtr.toNat + 0x80 ≤ 2 ^ 64) (hpb_bnd : pbPtr.toNat + 0x80 ≤ 2 ^ 64)
    (hbs128 : bs128.length = 0x80)
    (hpa : ct1SentFromPbPhysNeed deps pb ≤ pa) (hsa : ct1SentFromPbSlotsNeed deps pb ≤ sa)
    (hAuth : ∀ a, pb.auth = some a → ext.calls 0 1 (authV4Spec deps (ab 0 + 8#64) (pbPtr + 0x48#64) a pa sa))
    (hDealloc : ∀ ptr req pa' sa', ext.calls 1 2 (deallocV4Spec m ptr req pa' sa'))
    (hDeallocTail : ∀ ptr req pa' sa',
      ext.calls 3 2 (ProofLib.Arm64.V4.V4CallSpec.withTailAlloca ct1Fn2.allocas ab (deallocV4Spec m ptr req pa' sa')))
    (hDropPb : ∀ u,
      ext.calls 2 3 (ProofLib.Arm64.V4.V4CallSpec.withTailAlloca ct1Fn2.allocas ab (dropPbV4Spec m pbPtr u pa sa)))
    (hPost : ∀ pa' sa', pa - ct1SentFromPbPhysNeed deps pb ≤ pa' → sa - ct1SentFromPbSlotsNeed deps pb ≤ sa' →
      (ptsToUninit (ab 0) 128 ∗
        Ct1SentResultOwn (F := F) m.Block outPtr .full (Ct1Sent.from_pb (spqrAuthApi F) pb) ∗
        ptsToUninit pbPtr 0x80 ∗ m.Heap pa' sa') ⊢ |==> (allocaRes ct1Fn2.allocas ab ∗ post []))
    (hTail : ∀ pa' sa', pa - ct1SentFromPbPhysNeed deps pb ≤ pa' → sa - ct1SentFromPbSlotsNeed deps pb ≤ sa' →
      (Ct1SentResultOwn (F := F) m.Block outPtr .full (Ct1Sent.from_pb (spqrAuthApi F) pb) ∗
        ptsToUninit pbPtr 0x80 ∗ m.Heap pa' sa') ⊢ |==> tailPost []) :
    (ptsToUninit (ab 0) 128 ∗ ptsTo outPtr .full bs128 ∗
      UnchunkedCt1SentPBOwn m.Block pbPtr .full pb ∗ m.Heap pa sa) ⊢
      wpBlockTerm arm64V4Arch .erased ext cfg ct1Fn2 ab
        (fun rets => |==> (allocaRes ct1Fn2.allocas ab ∗ post rets))
        (fun rets => |==> tailPost rets) (fun o _ => onExit o) 0
        [.int .w64 outPtr, .int .w64 pbPtr] := by
  dsimp only [UnchunkedCt1SentPBOwn]
  refine Entails.trans (show _ ⊢ (⌜pbPtr.toNat + 0x80 ≤ 2 ^ 64⌝ ∗
    SpqrByteVecOwn m.Block pbPtr .full pb.hdr ∗
    SpqrByteVecOwn m.Block (pbPtr + 0x18#64) .full pb.es ∗
    SpqrByteVecOwn m.Block (pbPtr + 0x30#64) .full pb.ct1 ∗
    OptProtoAuthenticatorOwn m.Block (pbPtr + 0x48#64) .full pb.auth ∗
    ptsToU64 (pbPtr + 0x78#64) .full pb.epoch) ∗ _ by sep_perm) ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
  refine unpack_vec_wp m pbPtr pb.hdr (by sep_frame; exact Entails.rfl)
    fun capH bufH hh24 hh_le hh63 hhne hhbnd => ?_
  refine unpack_vec_wp m (pbPtr + 0x18#64) pb.es (by sep_frame; exact Entails.rfl)
    fun capE bufE he24 he_le he63 hene hebnd => ?_
  refine unpack_vec_wp m (pbPtr + 0x30#64) pb.ct1 (by sep_frame; exact Entails.rfl)
    fun capC bufC hc24 hc_le hc63 hcne hcbnd => ?_
  rw [show (pbPtr + 0x18#64) + 8#64 = pbPtr + 0x20#64 by rw [BitVec.add_assoc]; rfl,
      show (pbPtr + 0x18#64) + 16#64 = pbPtr + 0x28#64 by rw [BitVec.add_assoc]; rfl,
      show (pbPtr + 0x30#64) + 8#64 = pbPtr + 0x38#64 by rw [BitVec.add_assoc]; rfl,
      show (pbPtr + 0x30#64) + 16#64 = pbPtr + 0x40#64 by rw [BitVec.add_assoc]; rfl]
  have goErr (herr : Ct1Sent.from_pb (spqrAuthApi F) pb = .error (.err .stateDecode)) :
      (ptsToUninit (ab 0) 128 ∗ ptsTo outPtr .full bs128 ∗
        ptsToU64 pbPtr .full (BitVec.ofNat 64 capH) ∗ ptsToU64 (pbPtr + 8#64) .full bufH ∗
        ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.hdr.length) ∗
        (if capH = 0 then emp else ptsTo bufH .full pb.hdr ∗
          ptsToUninit (bufH + BitVec.ofNat 64 pb.hdr.length) (capH - pb.hdr.length) ∗ m.Block bufH capH) ∗
        ptsToU64 (pbPtr + 0x18#64) .full (BitVec.ofNat 64 capE) ∗ ptsToU64 (pbPtr + 0x20#64) .full bufE ∗
        ptsToU64 (pbPtr + 0x28#64) .full (BitVec.ofNat 64 pb.es.length) ∗
        (if capE = 0 then emp else ptsTo bufE .full pb.es ∗
          ptsToUninit (bufE + BitVec.ofNat 64 pb.es.length) (capE - pb.es.length) ∗ m.Block bufE capE) ∗
        ptsToU64 (pbPtr + 0x30#64) .full (BitVec.ofNat 64 capC) ∗ ptsToU64 (pbPtr + 0x38#64) .full bufC ∗
        ptsToU64 (pbPtr + 0x40#64) .full (BitVec.ofNat 64 pb.ct1.length) ∗
        (if capC = 0 then emp else ptsTo bufC .full pb.ct1 ∗
          ptsToUninit (bufC + BitVec.ofNat 64 pb.ct1.length) (capC - pb.ct1.length) ∗ m.Block bufC capC) ∗
        OptProtoAuthenticatorOwn m.Block (pbPtr + 0x48#64) .full pb.auth ∗
        ptsToU64 (pbPtr + 0x78#64) .full pb.epoch ∗ m.Heap pa sa) ⊢
        wpBlockTerm arm64V4Arch .erased ext cfg ct1Fn2 ab
          (fun rets => |==> (allocaRes ct1Fn2.allocas ab ∗ post rets))
          (fun rets => |==> tailPost rets) (fun o _ => onExit o) 8 [.int .w64 outPtr, .int .w64 pbPtr] := by
    refine Entails.trans (show _ ⊢ ptsTo outPtr .full bs128 ∗ _ by sep_perm) ?_
    refine Entails.trans (sepConj_mono_left _ (split_out128_for_err outPtr bs128 hbs128)) ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun u0 => ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun b8 => ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs23 => ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun tail96 => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbs23, htail96⟩ => ?_
    exact Entails.trans (by sep_perm)
      (wp_err_8 m ext cfg ab outPtr pbPtr pb pa sa capH capE capC bufH bufE bufC u0 b8 bs23 tail96 post tailPost
        hab128 hout_bnd hbs23 htail96 hh24 hh_le hh63 hhne he24 he_le he63 hene hc24 hc_le hc63 hcne
        (fun ptr req => hDealloc ptr req pa sa) (fun ptr req => hDeallocTail ptr req pa sa)
        (by rw [← herr]; exact hPost pa sa (Nat.sub_le _ _) (Nat.sub_le _ _))
        (by rw [← herr]; exact hTail pa sa (Nat.sub_le _ _) (Nat.sub_le _ _)))
  have evalNe_false (n m : Nat) (h : n = m) :
      (BitVec.ofNat 64 n != BitVec.ofNat 64 m) = false := by subst h; simp
  have evalNe_true (n m : Nat) (hn : n < 2 ^ 63) (hm : m < 2 ^ 63) (h : n ≠ m) :
      (BitVec.ofNat 64 n != BitVec.ofNat 64 m) = true := by
    simp only [bne_iff_ne]; intro heq
    have h1 := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at h1; exact h (by omega)
  -- Block 0: check pb.hdr.length == HEADER_SIZE (0x40)
  prog_enter; prog_steps_block
  by_cases hH : pb.hdr.length = HEADER_SIZE
  · rw [evalNe_false _ 64 hH]; simp only [Bool.false_eq_true, ↓reduceIte]
    -- Block 1: check pb.es.length == ENCAPSULATION_STATE_SIZE (0x820)
    prog_enter; prog_steps_block
    by_cases hE : pb.es.length = ENCAPSULATION_STATE_SIZE
    · rw [evalNe_false _ 2080 hE]; simp only [Bool.false_eq_true, ↓reduceIte]
      -- Block 2: check pb.ct1.length == CIPHERTEXT1_SIZE (0x3c0)
      prog_enter; prog_steps_block
      by_cases hC : pb.ct1.length = CIPHERTEXT1_SIZE
      · rw [evalNe_false _ 960 hC]; simp only [Bool.false_eq_true, ↓reduceIte]
        -- Block 3: dispatch on pb.auth
        cases hauth : pb.auth with
        | none =>
          have herr : Ct1Sent.from_pb (spqrAuthApi F) pb = .error (.err .stateDecode) := by
            simp [Ct1Sent.from_pb, hH, hE, hC, hauth]
          dsimp only [OptProtoAuthenticatorOwn]
          refine Entails.trans (show _ ⊢ (∃ₛ authTail : List (BitVec 8),
            ⌜(pbPtr + 0x48#64).toNat + 0x30 ≤ 2 ^ 64 ∧ authTail.length = 40⌝ ∗
            ptsToU64 (pbPtr + 0x48#64) .full vecNoneNicheWord ∗
            ptsTo ((pbPtr + 0x48#64) + 8#64) .full authTail) ∗ _ by sep_perm) ?_
          rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun authTail => ?_
          rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨ha48, hatail⟩ => ?_
          prog_enter; prog_steps_block; prog_branch_true
          -- Block 20: split outPtr for error, store error & tailCall drop_in_place(pbPtr)
          refine Entails.trans (show _ ⊢ ptsTo outPtr .full bs128 ∗ _ by sep_perm) ?_
          refine Entails.trans (sepConj_mono_left _ (split_out128_for_err outPtr bs128 hbs128)) ?_
          rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun u0 => ?_
          rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun b8 => ?_
          rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs23 => ?_
          rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun tail96 => ?_
          rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbs23, htail96⟩ => ?_
          prog_enter; prog_steps_block
          have hpackErr := pack_ct1Sent_err (F := F) m.Block outPtr bs23 tail96 hout_bnd hbs23 htail96
          rw [← herr] at hpackErr
          let uDrop : V1State.Unchunked.Ct1SentEkReceived :=
            { epoch := pb.epoch, auth := pb.auth, es := pb.hdr, ek := pb.es, ct1 := pb.ct1 }
          have hrepackPb :
              (ptsToU64 pbPtr .full (BitVec.ofNat 64 capH) ∗ ptsToU64 (pbPtr + 8#64) .full bufH ∗
                ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.hdr.length) ∗
                (if capH = 0 then emp else ptsTo bufH .full pb.hdr ∗
                  ptsToUninit (bufH + BitVec.ofNat 64 pb.hdr.length) (capH - pb.hdr.length) ∗ m.Block bufH capH) ∗
                ptsToU64 (pbPtr + 0x18#64) .full (BitVec.ofNat 64 capE) ∗ ptsToU64 (pbPtr + 0x20#64) .full bufE ∗
                ptsToU64 (pbPtr + 0x28#64) .full (BitVec.ofNat 64 pb.es.length) ∗
                (if capE = 0 then emp else ptsTo bufE .full pb.es ∗
                  ptsToUninit (bufE + BitVec.ofNat 64 pb.es.length) (capE - pb.es.length) ∗ m.Block bufE capE) ∗
                ptsToU64 (pbPtr + 0x30#64) .full (BitVec.ofNat 64 capC) ∗ ptsToU64 (pbPtr + 0x38#64) .full bufC ∗
                ptsToU64 (pbPtr + 0x40#64) .full (BitVec.ofNat 64 pb.ct1.length) ∗
                (if capC = 0 then emp else ptsTo bufC .full pb.ct1 ∗
                  ptsToUninit (bufC + BitVec.ofNat 64 pb.ct1.length) (capC - pb.ct1.length) ∗ m.Block bufC capC) ∗
                ptsToU64 (pbPtr + 0x48#64) .full vecNoneNicheWord ∗
                ptsTo ((pbPtr + 0x48#64) + 8#64) .full authTail ∗
                ptsToU64 (pbPtr + 0x78#64) .full pb.epoch) ⊢
                UnchunkedCt1SentEkReceivedPBOwn m.Block pbPtr .full uDrop := by
            have hh := pack_byteVec_hdr m pbPtr pb.hdr capH bufH hh24 hh_le hh63 hhne hhbnd
            have he := pack_byteVec_hdr m (pbPtr + 0x18#64) pb.es capE bufE he24 he_le he63 hene hebnd
            rw [show (pbPtr + 0x18#64) + 8#64 = pbPtr + 0x20#64 by rw [BitVec.add_assoc]; rfl,
                show (pbPtr + 0x18#64) + 16#64 = pbPtr + 0x28#64 by rw [BitVec.add_assoc]; rfl] at he
            have hc := pack_byteVec_hdr m (pbPtr + 0x30#64) pb.ct1 capC bufC hc24 hc_le hc63 hcne hcbnd
            rw [show (pbPtr + 0x30#64) + 8#64 = pbPtr + 0x38#64 by rw [BitVec.add_assoc]; rfl,
                show (pbPtr + 0x30#64) + 16#64 = pbPtr + 0x40#64 by rw [BitVec.add_assoc]; rfl] at hc
            have ha : (ptsToU64 (pbPtr + 0x48#64) .full vecNoneNicheWord ∗
                ptsTo ((pbPtr + 0x48#64) + 8#64) .full authTail) ⊢
                OptProtoAuthenticatorOwn m.Block (pbPtr + 0x48#64) .full none := by
              dsimp only [OptProtoAuthenticatorOwn]
              refine Entails.trans ?_ (sepExists_intro _ authTail)
              exact pure_sepConj_intro_left ⟨ha48, hatail⟩ Entails.rfl
            have heq := unchunkedCt1SentPB_eq_ct1SentEkRecvPB m.Block pbPtr .full pb
            dsimp only [uDrop]; rw [← heq]; dsimp only [UnchunkedCt1SentPBOwn]; rw [hauth]
            refine pure_sepConj_intro_left hpb_bnd ?_; sep_rw [hh, he, hc, ha]; sep_perm
          refine step_tailCall_dropPb hab128 (hDropPb uDrop)
            rfl hpb_bnd (Fr := Ct1SentResultOwn (F := F) m.Block outPtr .full (Ct1Sent.from_pb (spqrAuthApi F) pb)) ?_ ?_
          · sep_rw [hpackErr, hrepackPb]; sep_perm
          · intro pa' hpa'
            have hpn : ct1SentFromPbPhysNeed deps pb = 0 := by simp [ct1SentFromPbPhysNeed, hauth]
            have hsn : ct1SentFromPbSlotsNeed deps pb = 0 := by simp [ct1SentFromPbSlotsNeed, hauth]
            exact Entails.trans (by sep_perm) (hTail pa' sa (by omega) (by omega))
        | some a =>
          dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn]
          refine Entails.trans (show _ ⊢ (⌜(pbPtr + 0x48#64).toNat + 0x30 ≤ 2 ^ 64⌝ ∗
            SpqrByteVecOwn m.Block (pbPtr + 0x48#64) .full a.rootKey ∗
            SpqrByteVecOwn m.Block ((pbPtr + 0x48#64) + 24#64) .full a.macKey) ∗ _ by sep_perm) ?_
          rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ha48 => ?_
          refine unpack_vec_wp m (pbPtr + 0x48#64) a.rootKey (by sep_frame; exact Entails.rfl)
            fun capRk bufRk hr24 hr_le hr63 hrne hrbnd => ?_
          refine unpack_vec_wp m ((pbPtr + 0x48#64) + 24#64) a.macKey (by sep_frame; exact Entails.rfl)
            fun capMk bufMk hm24 hm_le hm63 hmne hmbnd => ?_
          prog_enter; prog_steps_block
          have hnotNiche : (BitVec.ofNat 64 capRk + 1#64 == 0#64) = false := by
            rw [beq_eq_false_iff_ne]; intro heq
            have h1 := congrArg BitVec.toNat heq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
          prog_branch_false
          have hpn : ct1SentFromPbPhysNeed deps pb = deps.authPhysNeed a := by simp [ct1SentFromPbPhysNeed, hauth]
          have hsn : ct1SentFromPbSlotsNeed deps pb = deps.authSlotsNeed a := by simp [ct1SentFromPbSlotsNeed, hauth]
          exact Entails.trans (by sep_perm)
            (wp_ok_4 m deps ext cfg ab outPtr pbPtr pb a pa sa capH capE capC capRk capMk
              bufH bufE bufC bufRk bufMk bs128 post tailPost hab128 hout_bnd hbs128 hH hE hC hauth
              hh_le hh63 hhne hhbnd he_le he63 hene hebnd hc_le hc63 hcne hcbnd
              ha48 hr24 hr_le hr63 hrne hrbnd hm24 hm_le hm63 hmne hmbnd
              (by omega) (by omega) (hAuth a hauth) hDealloc hDeallocTail
              (fun pa' sa' hp' hs' => hPost pa' sa' (by omega) (by omega))
              (fun pa' sa' hp' hs' => hTail pa' sa' (by omega) (by omega)))
      · rw [evalNe_true _ 960 (by omega) (by decide) hC]; simp only [↓reduceIte]
        exact Entails.trans (by sep_perm) (goErr (by simp [Ct1Sent.from_pb, hC]))
    · rw [evalNe_true _ 2080 (by omega) (by decide) hE]; simp only [↓reduceIte]
      exact Entails.trans (by sep_perm) (goErr (by simp [Ct1Sent.from_pb, hE]))
  · rw [evalNe_true _ 64 (by omega) (by decide) hH]; simp only [↓reduceIte]
    exact Entails.trans (by sep_perm) (goErr (by simp [Ct1Sent.from_pb, hH]))

private def ct1EnvCtx {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (m : MallocngIface onExit pl) (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (pbPtr : BitVec 64) (pb : V1State.Unchunked.Ct1Sent) (pa sa : Nat)
    (ab : AllocaId → BitVec 64) : Arm64EnvCtx where
  symAddr := fun _ => 0#64
  calls := fun sym cc spec =>
    (sym = 0 ∧ cc = 1 ∧ ∃ a, pb.auth = some a ∧ spec = authV4Spec deps (ab 0 + 8#64) (pbPtr + 0x48#64) a pa sa) ∨
    (sym = 1 ∧ cc = 2 ∧ ∃ ptr req pa' sa', spec = deallocV4Spec m ptr req pa' sa') ∨
    (sym = 2 ∧ cc = 3 ∧ ∃ u,
      spec = ProofLib.Arm64.V4.V4CallSpec.withTailAlloca ct1Fn2.allocas ab (dropPbV4Spec m pbPtr u pa sa)) ∨
    (sym = 3 ∧ cc = 2 ∧ ∃ ptr req pa' sa',
      spec = ProofLib.Arm64.V4.V4CallSpec.withTailAlloca ct1Fn2.allocas ab (deallocV4Spec m ptr req pa' sa'))
  callsInd := fun _ _ _ => False

private theorem ct1_dealloc_fnSpecAt {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (ptr : BitVec 64) (req pa' sa' : Nat) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr rustDeallocSym)
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (CallSig.c 3 0 deps.deallocSN .sysv)
        (deallocV4Spec m ptr req pa' sa')) := by
  refine fnSpecAt_of_abiCallOk_gpr (ccId := 2) (nArgs := 3) (nRets := 0)
    (stackNeed := deps.deallocSN) (hStack := Nat.le_refl _) ?_ ?_ (dealloc_no_refund_ok deps ptr req pa' sa')
  · intro rb; dsimp only [aapcs64GprVals, freeBlockNoRefundSpec]; exact Entails.rfl
  · intro _ _; dsimp only [aapcs64GprVals, freeBlockNoRefundSpec]; exact Entails.rfl

private theorem ct1_cc_lookup {ccId : Nat} (nArgs nRets : Nat) (calleeCc : CallConv Arm64Loc)
    (sig : CallSig) (sn : Nat)
    (hbind : (spqrStatesFromPbG2_ccTable.lookup ccId).bind (fun c => callConvToCallSig? c sn .sysv) =
      some (CallSig.c nArgs nRets sn .sysv))
    (hcc : spqrStatesFromPbG2_ccTable.lookup ccId = some calleeCc)
    (hsig : callConvToCallSig? calleeCc sn .sysv = some sig) :
    sig = CallSig.c nArgs nRets sn .sysv := by
  rw [hcc] at hbind; simp only [Option.bind_some] at hbind; rw [hsig] at hbind; exact Option.some.inj hbind

private theorem ct1_lower_sound {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx ctx' : SepProp} [SepPersistent ctx] [SepPersistent ctx']
    (m : MallocngIface onExit pl) (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (pbPtr : BitVec 64) (pb : V1State.Unchunked.Ct1Sent) (pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hctx : ctx' ⊢ ctx)
    (hcode : ctx' ⊢ CodeAtomLoaded ct1SentFromPbAtom pl)
    (hauthMax : ∀ a, pb.auth = some a → a.rootKey.length ≤ MAX_MALLOC_REQ ∧ a.macKey.length ≤ MAX_MALLOC_REQ) :
    Arm64AbiLowerSoundTermTpidrWithEnv onExit (pl.atomAddr ct1SentFromPbAtom.id) ctx'
      (ct1EnvCtx m deps pbPtr pb pa sa) spqrStatesFromPbG2_cc (ct1SentFromPbStackNeed deps)
      .sysv (FrameChunksAbLayout ct1Hints.frameSize ct1Hints.chunks) ct1Fn2 := by
  have hVen : ctx' ⊢ AtomSep.ABI.V2.AtomVeneersLoaded ct1SentFromPbAtom pl := by
    refine Entails.trans (show ctx' ⊢ emp by sep_cancel) (atomVeneersLoaded_of_relocs fun r hr _ => ?_)
    have hall : ct1SentFromPbAtom.relocs.all
        (fun r => r.offset ∈ [88, 196, 232, 272, 292, 312, 332, 368, 428]) = true := by decide +kernel
    exact hpl.ven_ct1_sent r.offset (decide_eq_true_eq.mp (List.all_eq_true.mp hall r hr))
  have hAlloc : ct1Fn2.allocas = ct1Fn1.allocas := (ProofLib.V4.L2.raiseFn_meta .erased ct1Fn1 {}).2.2
  have hfn1 : Arm64AbiLowerSoundTermTpidrWithEnv onExit (pl.atomAddr ct1SentFromPbAtom.id) ctx'
      (ct1EnvCtx m deps pbPtr pb pa sa) spqrStatesFromPbG2_cc
      (ct1Hints.frameSize + ct1SubSN deps) .sysv
      (FrameChunksAbLayout ct1Hints.frameSize ct1Hints.chunks) ct1Fn1 := by
    refine arm64AtomBridge_abiLowerSoundTermTpidrWith_tailAlloc onExit ct1SentFromPbAtom pl ctx'
      spqrStatesFromPbG2_ccTable spqrStatesFromPbG2_cc ct1Hints ct1Fn1
      (ct1EnvCtx m deps pbPtr pb pa sa) (ct1SubSN deps)
      (fun d => if d.sym == 0 then deps.authStackNeed else deps.deallocSN)
      (fun d => if d.sym == 2 then deps.dropPbCt1EkSN else deps.deallocSN)
      (fun _ => 0) (fun _ => 0)
      (by decide +kernel) (fun _ hl => hl) hcode hVen ct1_atom_ok
      ?_ ?_ (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _) ?_ ?_
      (fun _ _ _ _ _ _ _ h => by rw [ct1Hints_empty.1] at h; cases h)
      (fun _ _ _ _ _ _ _ h => by rw [ct1Hints_empty.2.1] at h; cases h)
      (fun _ _ _ h => by rw [ct1Hints_empty.2.2.1] at h; cases h)
      (fun _ _ _ h => by rw [ct1Hints_empty.2.2.2.1] at h; cases h)
      (fun _ _ _ h => by rw [ct1Hints_empty.2.2.2.2.1] at h; cases h)
      (fun _ _ _ _ _ _ h => by rw [ct1Hints_empty.2.2.2.2.2.1] at h; cases h)
      (fun _ _ _ h => by rw [ct1Hints_empty.2.2.2.2.2.2.1] at h; cases h)
      (Or.inr (Or.inl ct1Hints_empty.2.2.2.2.2.2.2.2.2.2))
      (fun _ h => by rw [ct1Hints_empty.2.2.2.2.2.2.2.1] at h; cases h)
      (fun _ _ _ h => by rw [ct1Hints_empty.2.2.2.2.2.2.2.2.1] at h; cases h)
      (fun _ _ _ h => by rw [ct1Hints_empty.2.2.2.2.2.2.2.2.2.1] at h; cases h)
    · intro d hd
      rcases List.mem_cons.mp (hd : d ∈ [ct1Callee0, ct1Callee1]) with rfl | hd
      · dsimp only [ct1Callee0, ct1SubSN]; simp only [beq_self_eq_true, ↓reduceIte]; omega
      · rcases List.mem_cons.mp hd with rfl | hd
        · dsimp only [ct1Callee1, ct1SubSN]; simp only [show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]; omega
        · cases hd
    · intro d hd
      rcases List.mem_cons.mp (hd : d ∈ [ct1Callee2, ct1DeallocTailCallee]) with rfl | hd
      · dsimp only [ct1Callee2, ct1SubSN]; simp only [beq_self_eq_true, ↓reduceIte]; omega
      · rcases List.mem_cons.mp hd with rfl | hd
        · dsimp only [ct1DeallocTailCallee, ct1SubSN]; simp only [show (3 == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte]; omega
        · cases hd
    · intro ab desc calleeCc sig spec _ hmem hcc hsig hcall
      rcases List.mem_cons.mp (hmem : desc ∈ [ct1Callee0, ct1Callee1]) with rfl | hmem
      · rcases hcall with ⟨_, _, a, hauth, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
        · rw [ct1_cc_lookup 2 1 calleeCc sig deps.authStackNeed rfl hcc hsig]
          obtain ⟨hrk, hmk⟩ := hauthMax a hauth
          refine ⟨rfl, ?_⟩
          rw [show pl.resolveTarget ct1Callee0.target ct1Callee0.addend = pl.atomAddr authFromPbAtom.id by
            dsimp only [ct1Callee0, LinkPlacement.resolveTarget]; simp]
          refine Entails.trans hctx (fnSpecAt_of_abiCallOk_gpr (ccId := 1) (nArgs := 2) (nRets := 1)
            (stackNeed := deps.authStackNeed) (hStack := Nat.le_refl _) ?_ (fun _ _ => Entails.rfl)
            (deps.auth_from_pb_ok (ab 0 + 8#64) (pbPtr + 0x48#64) dqHalf a pa sa hrk hmk))
          intro rb; dsimp only [aapcs64GprVals, authFromPbCallSpec]; exact Entails.rfl
        · exact absurd h0 (by decide)
        · exact absurd h0 (by decide)
        · exact absurd h0 (by decide)
      · rcases List.mem_cons.mp hmem with rfl | hmem
        · rcases hcall with ⟨h0, _⟩ | ⟨_, _, ptr, req, pa', sa', rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
          · exact absurd h0 (by decide)
          · rw [ct1_cc_lookup 3 0 calleeCc sig deps.deallocSN rfl hcc hsig]
            refine ⟨rfl, ?_⟩
            rw [show pl.resolveTarget ct1Callee1.target ct1Callee1.addend = pl.symAddr rustDeallocSym by
              dsimp only [ct1Callee1, LinkPlacement.resolveTarget]; simp]
            exact Entails.trans hctx (ct1_dealloc_fnSpecAt deps ptr req pa' sa')
          · exact absurd h0 (by decide)
          · exact absurd h0 (by decide)
        · cases hmem
    · intro ab desc calleeCc sig spec _ hmem hcc hsig hcall
      rcases List.mem_cons.mp (hmem : desc ∈ [ct1Callee2, ct1DeallocTailCallee]) with rfl | hmem
      · rcases hcall with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, u, rfl⟩ | ⟨h0, _⟩
        · exact absurd h0 (by decide)
        · exact absurd h0 (by decide)
        · rw [ct1_cc_lookup 1 0 calleeCc sig deps.dropPbCt1EkSN rfl hcc hsig]
          refine ⟨rfl, dropPbV4Spec m pbPtr u pa sa, fun _ => by rw [hAlloc]; exact bupd_frame_r _ _,
            fun _ _ => Entails.rfl, ?_⟩
          rw [show pl.resolveTarget ct1Callee2.target ct1Callee2.addend = pl.atomAddr dropGluePbCt1SentEkRecvAtom.id by
            dsimp only [ct1Callee2, LinkPlacement.resolveTarget]; simp]
          refine Entails.trans hctx (fnSpecAt_of_abiCallOk_gpr (ccId := 3) (nArgs := 1) (nRets := 0)
            (stackNeed := deps.dropPbCt1EkSN) (hStack := Nat.le_refl _) ?_ (fun _ _ => Entails.rfl)
            (deps.drop_pb_ct1_ek_ok pbPtr u pa sa))
          intro rb; dsimp only [aapcs64GprVals, dropGlueSpec]; exact Entails.rfl
        · exact absurd h0 (by decide)
      · rcases List.mem_cons.mp hmem with rfl | hmem
        · rcases hcall with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, ptr, req, pa', sa', rfl⟩
          · exact absurd h0 (by decide)
          · exact absurd h0 (by decide)
          · exact absurd h0 (by decide)
          · rw [ct1_cc_lookup 3 0 calleeCc sig deps.deallocSN rfl hcc hsig]
            refine ⟨rfl, deallocV4Spec m ptr req pa' sa', fun _ => by rw [hAlloc]; exact bupd_frame_r _ _,
              fun _ _ => Entails.rfl, ?_⟩
            rw [show pl.resolveTarget ct1DeallocTailCallee.target ct1DeallocTailCallee.addend = pl.symAddr rustDeallocSym by
              dsimp only [ct1DeallocTailCallee, LinkPlacement.resolveTarget]; simp]
            exact Entails.trans hctx (ct1_dealloc_fnSpecAt deps ptr req pa' sa')
        · cases hmem
  have hfs : ct1Hints.frameSize + ct1SubSN deps = ct1SentFromPbStackNeed deps := by
    have : ct1Hints.frameSize = 0xb0 := rfl
    dsimp only [ct1SentFromPbStackNeed, ct1SubSN]; omega
  rw [hfs] at hfn1
  exact Arm64AbiLowerSoundTermTpidrWithEnv.of_refines hAlloc (show ctx' ⊢ emp by sep_cancel)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased emp
      (ProofLib.V4.pers_emp_persistent arm64V4Arch.logic) ct1Fn1 {}
      (fun _ _ h => by cases h) (fun _ _ h => by cases h)) hfn1

theorem ct1_sent_from_pb_atom_ok {F : ShaCompress}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (outPtr pbPtr : BitVec 64) (pb : V1State.Unchunked.Ct1Sent)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded ct1SentFromPbAtom pl)
    (hmax : OptAuthMaxOk pb.auth ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hphys_ge : ct1SentFromPbPhysNeed deps pb ≤ physNeed := by omega)
    (hslots_ge : ct1SentFromPbSlotsNeed deps pb ≤ slotsNeed := by omega)
    (hstack_ge : ct1SentFromPbStackNeed deps ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.atomAddr ct1SentFromPbAtom.id) ctx
      (ct1SentFromPbSpec F m.Heap m.Block outPtr pbPtr pb
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  refine AbiCallOk.conseq
    (spec := ct1SentFromPbSpec F m.Heap m.Block outPtr pbPtr pb
      physAvail slotsAvail (ct1SentFromPbPhysNeed deps pb)
      (ct1SentFromPbSlotsNeed deps pb) (ct1SentFromPbStackNeed deps))
    hstack_ge
    (fun _ => by
      dsimp only [ct1SentFromPbSpec]
      refine pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, hp, hs⟩ => ?_
      exact pure_sepConj_intro_left ⟨h0, h1, h2, h3, by omega, by omega⟩ Entails.rfl)
    (fun _ _ => by
      dsimp only [ct1SentFromPbSpec]
      refine sepExists_elim fun pa => sepExists_elim fun sa => pure_sepConj_elim_left fun ⟨hp, hs⟩ => ?_
      exact finish_budget_post (by omega) (by omega) Entails.rfl)
    ?_
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [ct1SentFromPbSpec]
  refine Reaches.conseq (P' := ⌜rb.x0 = outPtr ∧ rb.x1 = pbPtr ∧
      outPtr.toNat + 0x80 ≤ 2 ^ 64 ∧ pbPtr.toNat + 0x80 ≤ 2 ^ 64 ∧
      ct1SentFromPbPhysNeed deps pb ≤ physAvail ∧ ct1SentFromPbSlotsNeed deps pb ≤ slotsAvail⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (ct1SentFromPbStackNeed deps) ∗
        ptsToUninit outPtr 0x80 ∗ UnchunkedCt1SentPBOwn m.Block pbPtr .full pb ∗
        m.Heap physAvail slotsAvail)) (by sep_perm) (fun _ => Entails.rfl) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, hout_bnd, hpb_bnd, hpa, hsa⟩ => ?_
  have hauthMax : ∀ a, pb.auth = some a → a.rootKey.length ≤ MAX_MALLOC_REQ ∧ a.macKey.length ≤ MAX_MALLOC_REQ := by
    intro a hauth
    have hpa' : deps.authPhysNeed a ≤ physAvail := by simp only [ct1SentFromPbPhysNeed, hauth] at hpa; exact hpa
    exact auth_keys_le_max_of_phys (Nat.le_trans (deps.auth_phys_ge a) hpa') (by rwa [← hauth])
  -- Duplicate tpidrOwn .discarded tp from m.Heap and materialize outPtr 0x80 bytes
  refine Reaches.conseq (P' := (∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ m.Heap physAvail slotsAvail) ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (ct1SentFromPbStackNeed deps) ∗
        ptsToUninit outPtr 0x80 ∗ UnchunkedCt1SentPBOwn m.Block pbPtr .full pb))
    (Entails.trans (by sep_perm) (sepConj_mono_left _ (heap_dup_tpidr m physAvail slotsAvail)))
    (fun _ => Entails.rfl) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine Reaches.exists_left fun tp => ?_
  refine Reaches.conseq (P' := ptsToUninit outPtr 0x80 ∗
      (tpidrOwn .discarded tp ∗ m.Heap physAvail slotsAvail ∗
        ctx ∗ regsOwn rb ∗ StackBelow rb.sp (ct1SentFromPbStackNeed deps) ∗
        UnchunkedCt1SentPBOwn m.Block pbPtr .full pb))
    (by sep_perm) (fun _ => Entails.rfl) ?_
  refine Reaches.materialize_uninit outPtr 0x80 fun bs128 hbs128 => ?_
  let ctx' : SepProp := ctx ∗ tpidrOwn .discarded tp
  have hctx' : ctx' ⊢ ctx := by dsimp only [ctx']; sep_cancel
  have hLower := ct1_lower_sound m deps pbPtr pb physAvail slotsAvail hpl hctx' (Entails.trans hctx' hcode) hauthMax
  let v4Spec : V4CallSpec SepProp :=
    mkV4GprSpec 0 2 0
      (fun xs =>
        match xs with
        | [o, p] =>
            ⌜o = outPtr ∧ p = pbPtr⌝ ∗ ptsTo outPtr .full bs128 ∗
            UnchunkedCt1SentPBOwn m.Block pbPtr .full pb ∗ m.Heap physAvail slotsAvail
        | _ => ⌜False⌝)
      (fun _ _ =>
        ∃ₛ pa' sa' : Nat,
          ⌜physAvail - ct1SentFromPbPhysNeed deps pb ≤ pa' ∧ slotsAvail - ct1SentFromPbSlotsNeed deps pb ≤ sa'⌝ ∗
          Ct1SentResultOwn (F := F) m.Block outPtr .full (Ct1Sent.from_pb (spqrAuthApi F) pb) ∗
          ptsToUninit pbPtr 0x80 ∗ m.Heap pa' sa')
  have hCallOk : AbiCallOk onExit (pl.atomAddr ct1SentFromPbAtom.id) ctx'
      (ProofLib.Arm64.V4.V4CallSpec.toAbiSpec spqrStatesFromPbG2_cc (ct1SentFromPbStackNeed deps) v4Spec) .sysv := by
    refine abiCallOk_of_abiLowerSoundTermTpidrWithEnv_ctx (show ctx' ⊢ tpidrOwn .discarded tp by dsimp only [ctx']; sep_cancel) hLower ?_
    intro args ab _
    conv_lhs => dsimp only [v4Spec, mkV4GprSpec]; rw [ct1_allocaRes_eq]
    refine matchGprList_sep_elim2 (Q := fun vs => wpFnTerm arm64V4Arch .erased
      (ct1EnvCtx m deps pbPtr pb physAvail slotsAvail ab) { tlsBase := tp } ct1Fn2 ab
      (fun rets => |==> (allocaRes ct1Fn2.allocas ab ∗ (v4Spec.post vs rets)))
      (fun rets => |==> v4Spec.post vs rets) (fun out _ => onExit out) vs) fun o p => ?_
    dsimp only []
    refine Entails.trans (show _ ⊢ ⌜o = outPtr ∧ p = pbPtr⌝ ∗ ⌜(ab 0).toNat + 128 ≤ 2 ^ 64⌝ ∗
      (ptsToUninit (ab 0) 128 ∗ ptsTo outPtr .full bs128 ∗
        UnchunkedCt1SentPBOwn m.Block pbPtr .full pb ∗ m.Heap physAvail slotsAvail) by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨ho, hp⟩ => pure_sepConj_elim_left fun hab128 => ?_
    subst o p; dsimp only [wpFnTerm]; rw [ct1Fn2_entry]
    exact wp_entry_0 m deps (ct1EnvCtx m deps pbPtr pb physAvail slotsAvail ab)
      { tlsBase := tp } ab outPtr pbPtr pb physAvail slotsAvail bs128
      (v4Spec.post [.int .w64 outPtr, .int .w64 pbPtr])
      (v4Spec.post [.int .w64 outPtr, .int .w64 pbPtr])
      hab128 hout_bnd hpb_bnd hbs128 hpa hsa
      (fun a hauth => Or.inl ⟨rfl, rfl, a, hauth, rfl⟩)
      (fun ptr req pa' sa' => Or.inr (Or.inl ⟨rfl, rfl, ptr, req, pa', sa', rfl⟩))
      (fun ptr req pa' sa' => Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ptr, req, pa', sa', rfl⟩)))
      (fun u => Or.inr (Or.inr (Or.inl ⟨rfl, rfl, u, rfl⟩)))
      (fun pa' sa' hpa' hsa' => by
        dsimp only [v4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
        exact Entails.trans (sepConj_mono (ct1_allocaRes_of_uninit ab hab128) (finish_budget_post hpa' hsa' Entails.rfl)) (bupd_intro _))
      (fun pa' sa' hpa' hsa' => by
        dsimp only [v4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
        exact Entails.trans (finish_budget_post hpa' hsa' Entails.rfl) (bupd_intro _))
  refine Reaches.conseq ?_ ?_ ((AbiCallOk.def_iff.mp hCallOk) rb (ct1SentFromPbStackNeed deps) hsp (Nat.le_refl _))
  · have hArgsEq : ProofLib.Arm64.V4.readCallConvArgs spqrStatesFromPbG2_cc rb = [.int .w64 rb.x0, .int .w64 rb.x1] := rfl
    dsimp only [ctx', ProofLib.Arm64.V4.V4CallSpec.toAbiSpec]; rw [hArgsEq]
    dsimp only [v4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
    refine Entails.trans (show _ ⊢ (ctx ∗ tpidrOwn .discarded tp) ∗ regsOwn rb ∗
      StackBelow rb.sp (ct1SentFromPbStackNeed deps) ∗
      (ptsTo outPtr .full bs128 ∗ UnchunkedCt1SentPBOwn m.Block pbPtr .full pb ∗ m.Heap physAvail slotsAvail) by sep_perm) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hx0, hx1⟩ Entails.rfl)))
  · intro pc
    refine sepConj_mono_right _ (AtomSep.sepExists_mono fun rb' => ?_)
    have hArgsEq : ProofLib.Arm64.V4.readCallConvArgs spqrStatesFromPbG2_cc rb = [.int .w64 rb.x0, .int .w64 rb.x1] := rfl
    have hRetsEq : ProofLib.Arm64.V4.readCallConvRets spqrStatesFromPbG2_cc rb' = [] := rfl
    dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec]; rw [hArgsEq, hRetsEq]
    dsimp only [v4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]; exact Entails.rfl

end LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunkedCt
