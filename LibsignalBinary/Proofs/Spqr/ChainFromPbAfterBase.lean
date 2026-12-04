/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.ChainDefs
public import LibsignalBinary.Proofs.Spqr.KeyHistoryDrop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KeyHistoryGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainFromPbPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainFromPbExitsBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.CarbonHoareBase

/-!
# SPQR v1.6.0 `Chain::from_pb` Post-Loop Helpers (`LibsignalBinary.Proofs.Spqr.ChainFromPbAfterBase`)

Defines `chainFromPbSpec` and proves shared stack-cleanup and `0x3e4` / `0x470` error-tail lemmas
for `Chain::from_pb` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChainFromPbAfterBase

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Entails Reaches
  emp ptsTo ptsToU64 ptsToUninit regsOwn sepConj_mono_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoVerification.LibsignalSpqrV1 (ChainPB Chain)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord ChainPBOwn ChainResultOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (
  chainFromPbAtom SpqrChainPlacement addr_add_nat_add
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (
  dealloc_no_refund_ok reaches_forget_ptsTo reaches_merge_uninit ofNat64_eq_zero_iff
  decide_ofNat64_lt_iff
)
open LibsignalBinary.Proofs.Common.CarbonHoareBase (
  UninitSegments listNatSum ptsToUninit_eq_segments
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryGrow (
  reaches_materialize_uninit reaches_split_uninit reaches_join_ptsTo
)
open LibsignalBinary.Proofs.Spqr.ChainFromPbPure (
  chainPBHdr80 chainResultOwn_err_stateDecode_of_parts
)
open LibsignalBinary.Proofs.Spqr.ChainFromPbExitsBase (
  SimdPreserved reaches_prep_vec_dealloc
)

/-! ## 1. `chainFromPbSpec` & Stack / Envelope Helpers -/

/-- Exact postcondition predicate matching `AbiCallOk.of_exact_stack`. -/
abbrev exactAbiPost (rb : Carbon.MachineRegs) (spec : AbiSpec) (pc' : BitVec 64) :
    SepProp :=
  ⌜pc' = rb.x30⌝ ∗
    ∃ₛ rb', ⌜Carbon.CalleeSavedPreserved rb rb'⌝ ∗
      Carbon.regsOwn rb' ∗ Carbon.StackBelow rb.sp spec.stackNeed ∗ spec.post rb rb'

/-- AAPCS64 contract for `spqrChainFromPbSym` (`Chain::from_pb(pb @ x0, sret @ x8)`). -/
@[expose] def chainFromPbSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (pbPtr sretPtr : BitVec 64) (pb : ChainPB)
    (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 256 + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = pbPtr ∧ rb.x8 = sretPtr ∧ sretPtr.toNat + 0x58 ≤ 2 ^ 64⌝ ∗
    ChainPBOwn block pbPtr .full pb ∗
    ptsToUninit sretPtr 88 ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ptsToUninit pbPtr 80 ∗
    ChainResultOwn block sretPtr .full (Chain.fromPb pb) ∗
    heap physAvail slotsAvail

theorem chainFromPbSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (pbPtr sretPtr : BitVec 64) (pb : ChainPB)
    (physAvail slotsAvail freeStackNeed : Nat) :
    (chainFromPbSpec heap block pbPtr sretPtr pb physAvail slotsAvail freeStackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem chainFromPbSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (pbPtr sretPtr : BitVec 64) (pb : ChainPB)
    (physAvail slotsAvail freeStackNeed : Nat) :
    (chainFromPbSpec heap block pbPtr sretPtr pb physAvail slotsAvail freeStackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Saved callee-saved GPR pairs `[spF + 0x60 .. spF + 0xc0)` of `Chain::from_pb`'s `192`-byte frame. -/
@[expose] def CalleeSavedSlots192 (rb0 : Carbon.MachineRegs) : SepProp :=
  let spF := rb0.sp - 192#64
  ptsTo (spF + 0x60#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (spF + 0x70#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
  ptsTo (spF + 0x80#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
  ptsTo (spF + 0x90#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
  ptsTo (spF + 0xa0#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (spF + 0xb0#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

private theorem reaches_pack_err_sret_gen {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (pb : ChainPB) (bs : List (BitVec 8)) (k : Nat)
    {post : BitVec 64 → SepProp}
    (hsret : sretPtr.toNat + 0x58 ≤ 2 ^ 64)
    (herr : Chain.fromPb pb = .error .stateDecode)
    (hbs_len : bs.length = k) (hk_le : k ≤ 24) (hb0 : bs[0]? = some 0#8)
    (hperm : P ⊢
      (ptsToU64 sretPtr .full vecNoneNicheWord ∗
        ptsTo (sretPtr + 8#64) .full bs ∗
        ptsToUninit (sretPtr + BitVec.ofNat 64 (8 + k)) (80 - k)) ∗ R)
    (hk : Reaches onExit pc
      (ChainResultOwn block sretPtr .full (Chain.fromPb pb) ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  have hsp := ptsToUninit_eq_segments [24 - k, 56] (sretPtr + BitVec.ofNat 64 (8 + k))
    (by dsimp only [listNatSum]; omega)
  dsimp only [listNatSum, UninitSegments] at hsp
  rw [show 24 - k + (56 + 0) = 80 - k by omega, addr_add_nat_add,
    show 8 + k + (24 - k) = 32 by omega] at hsp
  sep_rw [Entails.of_eq hsp]
  refine reaches_materialize_uninit (sretPtr + BitVec.ofNat 64 (8 + k)) (24 - k)
    (by sep_frame; exact Entails.rfl) fun rest hrest => ?_
  refine reaches_materialize_uninit (sretPtr + 0x20#64) 56
    (by sep_frame; exact Entails.rfl) fun tail56 h56 => ?_
  refine reaches_join_ptsTo (sretPtr + 8#64) bs rest (by simp [hbs_len, hrest]; omega)
    (by rw [hbs_len, addr_add_nat_add]; sep_frame; exact Entails.rfl) ?_
  have hb0' : (bs ++ rest)[0]? = some 0#8 := by
    cases bs with | nil => simp at hb0 | cons x xs => simpa using hb0
  have hpack := chainResultOwn_err_stateDecode_of_parts block sretPtr
    (bs ++ rest) tail56 hsret (by simp [hbs_len, hrest]; omega) hb0' h56
  rw [← herr] at hpack
  exact Reaches.mono_pre (Entails.trans (by sep_perm) (sepConj_mono_left _ hpack)) hk

theorem reaches_pack_err_sret1 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (pb : ChainPB) {post : BitVec 64 → SepProp}
    (hsret : sretPtr.toNat + 0x58 ≤ 2 ^ 64)
    (herr : Chain.fromPb pb = .error .stateDecode)
    (hperm : P ⊢
      (ptsToU64 sretPtr .full vecNoneNicheWord ∗
        ptsTo (sretPtr + 8#64) .full [0#8] ∗
        ptsToUninit (sretPtr + 9#64) 79) ∗ R)
    (hk : Reaches onExit pc
      (ChainResultOwn block sretPtr .full (Chain.fromPb pb) ∗ R) post) :
    Reaches onExit pc P post :=
  reaches_pack_err_sret_gen block sretPtr pb [0#8] 1 hsret herr rfl (by decide) rfl hperm hk

theorem reaches_pack_err_sret16 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (block : BitVec 64 → Nat → SepProp)
    (sretPtr w8 : BitVec 64) (pb : ChainPB) {post : BitVec 64 → SepProp}
    (hsret : sretPtr.toNat + 0x58 ≤ 2 ^ 64)
    (herr : Chain.fromPb pb = .error .stateDecode)
    (hperm : P ⊢
      (ptsToU64 sretPtr .full vecNoneNicheWord ∗
        ptsTo (sretPtr + 8#64) .full (leBytes64 0#64 ++ leBytes64 w8) ∗
        ptsToUninit (sretPtr + 0x18#64) 64) ∗ R)
    (hk : Reaches onExit pc
      (ChainResultOwn block sretPtr .full (Chain.fromPb pb) ∗ R) post) :
    Reaches onExit pc P post :=
  reaches_pack_err_sret_gen block sretPtr pb (leBytes64 0#64 ++ leBytes64 w8) 16 hsret herr
    (by simp) (by decide)
    (by rw [show leBytes64 0#64 = [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] by decide]; rfl)
    hperm hk

theorem reaches_forget_fromPb_stack96 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (spF : BitVec 64)
    {b0 b8 b16 b32 b44 b48 b56 b80 : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hb0 : b0.length = 8) (hb8 : b8.length = 8) (hb16 : b16.length = 16)
    (hb32 : b32.length = 8) (hb44 : b44.length = 4) (hb48 : b48.length = 8)
    (hb56 : b56.length = 24) (hb80 : b80.length = 16)
    (hperm : P ⊢
      (ptsTo spF .full b0 ∗
        ptsTo (spF + 8#64) .full b8 ∗
        ptsTo (spF + 0x10#64) .full b16 ∗
        ptsTo (spF + 0x20#64) .full b32 ∗
        ptsToUninit (spF + 0x28#64) 4 ∗
        ptsTo (spF + 0x2c#64) .full b44 ∗
        ptsTo (spF + 0x30#64) .full b48 ∗
        ptsTo (spF + 0x38#64) .full b56 ∗
        ptsTo (spF + 0x50#64) .full b80) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit spF 96 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  refine reaches_forget_ptsTo spF 8 (by sep_frame; exact Entails.rfl) hb0 ?_
  refine reaches_forget_ptsTo (spF + 8#64) 8 (by sep_frame; exact Entails.rfl) hb8 ?_
  refine reaches_forget_ptsTo (spF + 0x10#64) 16 (by sep_frame; exact Entails.rfl) hb16 ?_
  refine reaches_forget_ptsTo (spF + 0x20#64) 8 (by sep_frame; exact Entails.rfl) hb32 ?_
  refine reaches_forget_ptsTo (spF + 0x2c#64) 4 (by sep_frame; exact Entails.rfl) hb44 ?_
  refine reaches_forget_ptsTo (spF + 0x30#64) 8 (by sep_frame; exact Entails.rfl) hb48 ?_
  refine reaches_forget_ptsTo (spF + 0x38#64) 24 (by sep_frame; exact Entails.rfl) hb56 ?_
  refine reaches_forget_ptsTo (spF + 0x50#64) 16 (by sep_frame; exact Entails.rfl) hb80 ?_
  have hm := ptsToUninit_eq_segments [8, 8, 16, 8, 4, 4, 8, 24, 16] spF (by decide)
  dsimp only [listNatSum, UninitSegments] at hm; simp only [BitVec.add_assoc] at hm
  exact Reaches.mono_pre (by rw [hm]; sep_perm) hk

/-! ## 2. Prefix-Drop `csel` Simplification & Shared `0x3e4` / `0x470` Error Tails -/

theorem csel_sub_lo_zero {k cap : Nat} (hle : k ≤ cap) (hcap : cap < 2 ^ 64) :
    (if decide (BitVec.ofNat 64 k < BitVec.ofNat 64 cap) then 0#64
     else BitVec.ofNat 64 k - BitVec.ofNat 64 cap) = 0#64 := by
  rw [decide_ofNat64_lt_iff (by omega) hcap]
  by_cases hlt : k < cap
  · simp [hlt]
  · simp [show k = cap by omega]

theorem csel_min_lo_eq {k cap : Nat} (hle : k ≤ cap) (hcap : cap < 2 ^ 64) :
    (if decide (BitVec.ofNat 64 cap < BitVec.ofNat 64 k) then BitVec.ofNat 64 cap
     else BitVec.ofNat 64 k) = BitVec.ofNat 64 k := by
  rw [decide_ofNat64_lt_iff hcap (by omega), decide_eq_false (by omega)]; rfl

theorem csel_eq_buf_count (bufPtr : BitVec 64) {k : Nat} (hk : k * 112 < 2 ^ 64) :
    (if (bufPtr + BitVec.ofNat 64 (k * 112) == bufPtr) = true then 0#64
     else BitVec.ofNat 64 k) = BitVec.ofNat 64 k := by
  by_cases heq : (bufPtr + BitVec.ofNat 64 (k * 112) == bufPtr) = true
  · simp only [heq, ite_true]
    have hoff0 : BitVec.ofNat 64 (k * 112) = 0#64 := by
      have := beq_iff_eq.mp heq; generalize BitVec.ofNat 64 (k * 112) = off at this ⊢; bv_omega
    have ht := congrArg BitVec.toNat hoff0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk] at ht
    change k * 112 = 0 at ht
    rw [show k = 0 by omega]
  · simp [heq]

theorem linksFromPb_err_eq_stateDecode {links : List CryptoVerification.LibsignalSpqrV1.ChainEpochPB}
    {errL : CryptoVerification.LibsignalSpqrV1.Error}
    (hlinks : Chain.linksFromPb links = .error errL) :
    errL = .stateDecode := by
  have hced : ∀ {d e}, CryptoVerification.LibsignalSpqrV1.ChainEpochDirection.fromPb d = .error e →
      e = .stateDecode := fun h => by
    unfold CryptoVerification.LibsignalSpqrV1.ChainEpochDirection.fromPb at h
    split at h <;> cases h; rfl
  induction links generalizing errL with
  | nil => rw [Chain.linksFromPb] at hlinks; cases hlinks
  | cons hd tl ih =>
    rw [Chain.linksFromPb] at hlinks
    cases hsend : hd.send with
    | none => rw [hsend] at hlinks; cases hlinks; rfl
    | some sPb =>
      rw [hsend] at hlinks; dsimp only [Bind.bind, Except.bind] at hlinks
      cases hs : CryptoVerification.LibsignalSpqrV1.ChainEpochDirection.fromPb sPb with
      | error e => rw [hs] at hlinks; cases hlinks; exact hced hs
      | ok s =>
        rw [hs] at hlinks; dsimp only [Bind.bind, Except.bind] at hlinks
        cases hrecv : hd.recv with
        | none => rw [hrecv] at hlinks; cases hlinks; rfl
        | some rPb =>
          rw [hrecv] at hlinks; dsimp only [Bind.bind, Except.bind] at hlinks
          cases hr : CryptoVerification.LibsignalSpqrV1.ChainEpochDirection.fromPb rPb with
          | error e => rw [hr] at hlinks; cases hlinks; exact hced hr
          | ok r =>
            rw [hr] at hlinks; dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hlinks
            cases htl : Chain.linksFromPb tl with
            | error e => rw [htl] at hlinks; cases hlinks; exact ih htl
            | ok rest => rw [htl] at hlinks; cases hlinks

private theorem readSlice_append_mid (a b c : List (BitVec 8)) (off n : Nat)
    (ha : a.length = off) (hb : b.length = n) :
    Carbon.Pure.readSlice (a ++ (b ++ c)) off n = b := by
  unfold Carbon.Pure.readSlice
  rw [List.drop_append, ← ha, Nat.sub_self, List.drop_zero,
    List.drop_eq_nil_of_le (Nat.le_refl _), List.nil_append,
    List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

theorem chainPBHdr80_read64 {cap : Nat} {bufPtr : BitVec 64} {linksLen nrCap : Nat}
    {nrBufPtr : BitVec 64} {nrLen : Nat} {curEp sendEp : BitVec 64}
    {pTag : BitVec 32} {pTail8 : List (BitVec 8)} {dir : BitVec 32} :
    Carbon.Pure.readSlice
      (chainPBHdr80 cap bufPtr linksLen nrCap nrBufPtr nrLen curEp sendEp pTag pTail8 dir)
      64 4 = leBytes32 pTag := by
  unfold chainPBHdr80
  rw [show leBytes64 (BitVec.ofNat 64 cap) ++ (leBytes64 bufPtr ++
        (leBytes64 (BitVec.ofNat 64 linksLen) ++ (leBytes64 (BitVec.ofNat 64 nrCap) ++
        (leBytes64 nrBufPtr ++ (leBytes64 (BitVec.ofNat 64 nrLen) ++
        (leBytes64 curEp ++ (leBytes64 sendEp ++ (leBytes32 pTag ++ (pTail8 ++ leBytes32 dir))))))))) =
      (leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 linksLen) ++
        leBytes64 (BitVec.ofNat 64 nrCap) ++ leBytes64 nrBufPtr ++ leBytes64 (BitVec.ofNat 64 nrLen) ++
        leBytes64 curEp ++ leBytes64 sendEp) ++ (leBytes32 pTag ++ (pTail8 ++ leBytes32 dir)) by
      simp [List.append_assoc]]
  exact readSlice_append_mid _ _ _ 64 4 (by simp) (by simp)

theorem chainPBHdr80_read68 {cap : Nat} {bufPtr : BitVec 64} {linksLen nrCap : Nat}
    {nrBufPtr : BitVec 64} {nrLen : Nat} {curEp sendEp : BitVec 64}
    {pTag : BitVec 32} {pTail8 : List (BitVec 8)} {dir : BitVec 32}
    (hpTail : pTail8.length = 8) :
    Carbon.Pure.readSlice
      (chainPBHdr80 cap bufPtr linksLen nrCap nrBufPtr nrLen curEp sendEp pTag pTail8 dir)
      68 8 = pTail8 := by
  unfold chainPBHdr80
  rw [show leBytes64 (BitVec.ofNat 64 cap) ++ (leBytes64 bufPtr ++
        (leBytes64 (BitVec.ofNat 64 linksLen) ++ (leBytes64 (BitVec.ofNat 64 nrCap) ++
        (leBytes64 nrBufPtr ++ (leBytes64 (BitVec.ofNat 64 nrLen) ++
        (leBytes64 curEp ++ (leBytes64 sendEp ++ (leBytes32 pTag ++ (pTail8 ++ leBytes32 dir))))))))) =
      (leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 linksLen) ++
        leBytes64 (BitVec.ofNat 64 nrCap) ++ leBytes64 nrBufPtr ++ leBytes64 (BitVec.ofNat 64 nrLen) ++
        leBytes64 curEp ++ leBytes64 sendEp ++ leBytes32 pTag) ++ (pTail8 ++ leBytes32 dir) by
      simp [List.append_assoc]]
  exact readSlice_append_mid _ _ _ 68 8 (by simp) hpTail

private theorem machineRegs_eq_sp_x21_x22 (r : Carbon.MachineRegs) (sp x21 x22 : BitVec 64)
    (hsp : r.sp = sp) (hx21 : r.x21 = x21) (hx22 : r.x22 = x22) :
    r = { r with sp := sp, x21 := x21, x22 := x22 } := by
  cases r; subst hsp hx21 hx22; rfl

local macro "fromPb_finish_err_body" m:ident hpl:ident hdealloc:ident
    pb:ident nrCap:ident nrBufPtr:ident phys:ident slots:ident fsn:ident
    rb0:ident rb:ident hsp:ident hx21:ident hx22:ident hsimd:ident hlnNr:ident hnrBnd:ident : tactic =>
  `(tactic| (
    intro spF
    unfold exactAbiPost
    have hsimd_cs : Carbon.CalleeSavedPreserved $rb0 { $rb0 with simd := ($rb).simd } := $hsimd
    have hven_410 := ($hpl).ven_from_pb_dealloc_410
    have hrb := machineRegs_eq_sp_x21_x22 $rb (($rb0).sp - 192#64) (BitVec.ofNat 64 $nrCap) $nrBufPtr $hsp $hx21 $hx22
    dsimp only [spF, CalleeSavedSlots192]
    conv in regsOwn $rb => rw [hrb]
    by_cases hnr0 : $nrCap = 0
    · simp only [hnr0, eq_self, ite_true]
      sym_steps to 0x490; sym_stack_free; sym_ret
    · have hcbz_nr : (BitVec.ofNat 64 $nrCap == 0#64) = false := by
        rw [Bool.eq_false_iff]; intro h
        exact hnr0 ((ofNat64_eq_zero_iff (by omega)).mp h)
      refine reaches_prep_vec_dealloc ($m).Block $nrCap $nrBufPtr ($pb).nextRoot hnr0 $hlnNr $hnrBnd
        (by sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x410; sym_stack_free
      sym_call (dealloc_no_refund_ok $m $nrBufPtr $nrCap $phys $slots $fsn $hdealloc)))

theorem fromPb_finish_err_3e4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (pbPtr sretPtr nrBufPtr : BitVec 64) (pb : ChainPB)
    (nrCap physAvail slotsAvail freeStackNeed : Nat)
    (rb0 rb : Carbon.MachineRegs)
    (hpl : SpqrChainPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded chainFromPbAtom pl)
    (hdealloc : ∀ (ptr : BitVec 64) (req pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa freeStackNeed))
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_ge : 192 ≤ rb0.sp.toNat)
    (hlnNr : pb.nextRoot.length ≤ nrCap) (hnrCap : nrCap < 2 ^ 63)
    (_hnrNe : nrBufPtr ≠ 0#64) (hnrBnd : nrBufPtr.toNat + nrCap ≤ 2 ^ 64)
    (hsp : rb.sp = rb0.sp - 192#64)
    (hx21 : rb.x21 = BitVec.ofNat 64 nrCap) (hx22 : rb.x22 = nrBufPtr)
    (hsimd : SimdPreserved rb0 rb) :
    let spF := rb0.sp - 192#64
    Reaches onExit (pl.atomAddr chainFromPbAtom.id + 0x3e4#64)
      (ctx ∗ regsOwn rb ∗
        Carbon.StackBelow spF (256 + freeStackNeed - 192) ∗
        ptsToUninit spF 96 ∗
        CalleeSavedSlots192 rb0 ∗
        ptsToUninit pbPtr 80 ∗
        ChainResultOwn m.Block sretPtr .full (Chain.fromPb pb) ∗
        (if nrCap = 0 then emp
         else ptsTo nrBufPtr .full pb.nextRoot ∗
           ptsToUninit (nrBufPtr + BitVec.ofNat 64 pb.nextRoot.length)
             (nrCap - pb.nextRoot.length) ∗
           m.Block nrBufPtr nrCap) ∗
        m.Heap physAvail slotsAvail)
      (exactAbiPost rb0
        (chainFromPbSpec m.Heap m.Block pbPtr sretPtr pb physAvail slotsAvail freeStackNeed)) := by
  fromPb_finish_err_body m hpl hdealloc pb nrCap nrBufPtr physAvail slotsAvail freeStackNeed
    rb0 rb hsp hx21 hx22 hsimd hlnNr hnrBnd

theorem fromPb_finish_err_470 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (pbPtr sretPtr nrBufPtr : BitVec 64)
    (pb : ChainPB) (nrCap physAvail slotsAvail freeStackNeed : Nat)
    (rb0 rb : Carbon.MachineRegs)
    (hpl : SpqrChainPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded chainFromPbAtom pl)
    (hdealloc : ∀ (ptr : BitVec 64) (req pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa freeStackNeed))
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_ge : 192 ≤ rb0.sp.toNat)
    (hlnNr : pb.nextRoot.length ≤ nrCap) (hnrCap : nrCap < 2 ^ 63)
    (_hnrNe : nrBufPtr ≠ 0#64) (hnrBnd : nrBufPtr.toNat + nrCap ≤ 2 ^ 64)
    (hsp : rb.sp = rb0.sp - 192#64)
    (hx21 : rb.x21 = BitVec.ofNat 64 nrCap) (hx22 : rb.x22 = nrBufPtr)
    (hsimd : SimdPreserved rb0 rb) :
    let spF := rb0.sp - 192#64
    Reaches onExit (pl.atomAddr chainFromPbAtom.id + 0x470#64)
      (ctx ∗ regsOwn rb ∗
        Carbon.StackBelow spF (256 + freeStackNeed - 192) ∗
        ptsToUninit spF 96 ∗
        CalleeSavedSlots192 rb0 ∗
        ptsToUninit pbPtr 80 ∗
        ChainResultOwn m.Block sretPtr .full (Chain.fromPb pb) ∗
        (if nrCap = 0 then emp
         else ptsTo nrBufPtr .full pb.nextRoot ∗
           ptsToUninit (nrBufPtr + BitVec.ofNat 64 pb.nextRoot.length)
             (nrCap - pb.nextRoot.length) ∗
           m.Block nrBufPtr nrCap) ∗
        m.Heap physAvail slotsAvail)
      (exactAbiPost rb0
        (chainFromPbSpec m.Heap m.Block pbPtr sretPtr pb physAvail slotsAvail freeStackNeed)) := by
  fromPb_finish_err_body m hpl hdealloc pb nrCap nrBufPtr physAvail slotsAvail freeStackNeed
    rb0 rb hsp hx21 hx22 hsimd hlnNr hnrBnd

end LibsignalBinary.Proofs.Spqr.ChainFromPbAfterBase
