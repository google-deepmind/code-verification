/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.ChainDefs
public import LibsignalBinary.Proofs.Spqr.KeyHistoryDrop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KeyHistoryGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainIntoPbPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainFromPbPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainFromPbExitsBase -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `Chain::from_pb` In-Place Loop (`LibsignalBinary.Proofs.Spqr.ChainFromPbLoop`)

Proves `fromPb_loop` (`0x88 -> 0x318`) by structural induction over `rem : List ChainEpochPB`,
using `ChainFromPbExitsBase` for all four element-error exits in `LibsignalBinary`
Phase 2.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChainFromPbLoop

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Entails Reaches ReachesAt
  ptsTo regsOwn
  sepExists_intro sepExists_sepConj_left sepConj_mono sepConj_mono_left
  pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoVerification.LibsignalSpqrV1 (
  EpochDirectionPB ChainEpochPB ChainEpoch Chain
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord OptEpochDirectionPBOwn ChainEpochOwn ChainEpochPBOwn
  ChainEpochSliceOwn ChainEpochPBSliceOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (
  chainFromPbAtom SpqrChainPlacement add_ofNat_bound addr_add_nat_add
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (
  reachesAt_done reaches_bind_framed
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryGrow (
  reaches_join_ptsTo reaches_split_ptsTo
)
open LibsignalBinary.Proofs.Spqr.ChainIntoPbPure (ofNat64_add)
open LibsignalBinary.Proofs.Spqr.ChainFromPbPure (
  some_cmn1_false ced_fromPb_ok_of_tst ced_fromPb_err_of_tst
  linksFromPb_cons_ok linksFromPb_cons_err
  DirVecHeaps epochDirPBOwn_to_flat56 flat56_to_chainEpochDirOwn optNone_to_flat56
)
open LibsignalBinary.Proofs.Spqr.ChainFromPbExitsBase (
  SimdPreserved noneSpine56 tail48_eq_words6 someSpine56 pad4_eq_leBytes32
  spine112_append noneSpine56_append FromPbAt318 FromPbExitCtx RecvOptHeap
  fromPb_exit_208 fromPb_exit_1c4 fromPb_exit_17c fromPb_exit_284
)

/-! ## In-Place Loop `0x88 -> 0x318` -/

private theorem ofNat64_mul112_beq_false {N j : Nat}
    (hj : j < N) (hN : N * 112 < 2 ^ 63) :
    (BitVec.ofNat 64 (N * 112) == BitVec.ofNat 64 (j * 112)) = false := by
  have hj112 : j * 112 < N * 112 := Nat.mul_lt_mul_of_pos_right hj (by decide)
  have hltN : N * 112 < 2 ^ 64 := Nat.lt_trans hN (by decide)
  have hltJ : j * 112 < 2 ^ 64 := Nat.lt_trans hj112 hltN
  rw [Bool.eq_false_iff]; intro heq
  have ht := congrArg BitVec.toNat (beq_iff_eq.mp heq)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltN,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltJ] at ht
  omega

private theorem reaches_bind_ptsTo112 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) {bs : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsTo addr .full bs ∗ R)
    (hlen : bs.length = 112)
    (hk : ∀ elemBs : List (BitVec 8), elemBs.length = 112 →
      Reaches onExit pc (ptsTo addr .full elemBs ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm (hk bs hlen)

private theorem sepExists4_pure_intro {α β γ δ : Type}
    {φ : α → β → γ → δ → Prop} {g : α → β → γ → δ → SepProp}
    (a : α) (b : β) (c : γ) (d : δ) (h : φ a b c d) :
    g a b c d ⊢ ∃ₛ x y z w, ⌜φ x y z w⌝ ∗ g x y z w :=
  Entails.trans (pure_sepConj_intro_left h Entails.rfl)
    (Entails.trans (sepExists_intro (fun w => ⌜φ a b c w⌝ ∗ g a b c w) d)
      (Entails.trans (sepExists_intro (fun z => ∃ₛ w, ⌜φ a b z w⌝ ∗ g a b z w) c)
        (Entails.trans (sepExists_intro (fun y => ∃ₛ z w, ⌜φ a y z w⌝ ∗ g a y z w) b)
          (sepExists_intro (fun x => ∃ₛ y z w, ⌜φ x y z w⌝ ∗ g x y z w) a))))

private theorem pack_recvOptHeap_some (block : BitVec 64 → Nat → SepProp)
    {ep : ChainEpochPB} {r : EpochDirectionPB} (hrecv : ep.recv = some r)
    {capRN capRP : Nat} {ptrRN ptrRP : BitVec 64}
    (hlnRN : r.next.length ≤ capRN) (hcapRN : capRN < 2 ^ 63) (hneRN : ptrRN ≠ 0#64)
    (hbRN : ptrRN.toNat + capRN ≤ 2 ^ 64)
    (hlnRP : r.prev.length ≤ capRP) (hcapRP : capRP < 2 ^ 63) (hneRP : ptrRP ≠ 0#64)
    (hbRP : ptrRP.toNat + capRP ≤ 2 ^ 64) :
    DirVecHeaps block capRN ptrRN r.next capRP ptrRP r.prev ⊢
      RecvOptHeap block ep (BitVec.ofNat 64 capRN) ptrRN (BitVec.ofNat 64 capRP) ptrRP := by
  dsimp only [RecvOptHeap]; rw [hrecv]; dsimp only
  apply Entails.trans _ (sepExists_intro _ capRN)
  apply Entails.trans _ (sepExists_intro _ capRP)
  apply Entails.trans _ (sepExists_intro _ ptrRN)
  apply Entails.trans _ (sepExists_intro _ ptrRP)
  exact pure_sepConj_intro_left
    ⟨rfl, rfl, rfl, rfl, hlnRN, hcapRN, hneRN, hbRN, hlnRP, hcapRP, hneRP, hbRP⟩ Entails.rfl

private theorem reaches_unpack_opt_none {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ OptEpochDirectionPBOwn block ptr .full none ∗ R)
    (hk : ∀ w1 w2 w3 w4 w5 w6 : BitVec 64,
      ptr.toNat + 56 ≤ 2 ^ 64 →
      Reaches onExit pc (ptsTo ptr .full (noneSpine56 w1 w2 w3 w4 w5 w6) ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre (Entails.trans hperm (sepConj_mono_left R (optNone_to_flat56 block ptr))) ?_
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro tail48
  refine Reaches.mono_pre
    (show _ ⊢ ⌜ptr.toNat + 56 ≤ 2 ^ 64 ∧ tail48.length = 48⌝ ∗
      (ptsTo ptr .full (leBytes64 vecNoneNicheWord ++ tail48) ∗ R) by sep_perm) ?_
  apply Reaches.pure_left; rintro ⟨hptr, htail⟩
  rw [tail48_eq_words6 htail]
  exact hk _ _ _ _ _ _ hptr

private theorem reaches_unpack_opt_some {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (d : EpochDirectionPB)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ OptEpochDirectionPBOwn block ptr .full (some d) ∗ R)
    (hk : ∀ (capN capP : Nat) (ptrN ptrP : BitVec 64) (padW : BitVec 32),
      ptr.toNat + 56 ≤ 2 ^ 64 →
      d.next.length ≤ capN → capN < 2 ^ 63 → ptrN ≠ 0#64 → ptrN.toNat + capN ≤ 2 ^ 64 →
      d.prev.length ≤ capP → capP < 2 ^ 63 → ptrP ≠ 0#64 → ptrP.toNat + capP ≤ 2 ^ 64 →
      Reaches onExit pc
        ((ptsTo ptr .full
            (someSpine56 capN ptrN d.next.length capP ptrP d.prev.length d.ctr padW) ∗
          DirVecHeaps block capN ptrN d.next capP ptrP d.prev) ∗ R) post) :
    Reaches onExit pc P post := by
  dsimp only [OptEpochDirectionPBOwn] at hperm
  refine Reaches.mono_pre
    (Entails.trans hperm (sepConj_mono_left R (epochDirPBOwn_to_flat56 block ptr d))) ?_
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro capN
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro capP
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro ptrN
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro ptrP
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro pad
  refine Reaches.mono_pre
    (show _ ⊢ ⌜ptr.toNat + 56 ≤ 2 ^ 64 ∧ pad.length = 4 ∧
        d.next.length ≤ capN ∧ capN < 2 ^ 63 ∧ ptrN ≠ 0#64 ∧ ptrN.toNat + capN ≤ 2 ^ 64 ∧
        d.prev.length ≤ capP ∧ capP < 2 ^ 63 ∧ ptrP ≠ 0#64 ∧ ptrP.toNat + capP ≤ 2 ^ 64⌝ ∗
      ((ptsTo ptr .full
          (ChainFromPbPure.dirHdr56 capN ptrN d.next.length capP ptrP d.prev.length d.ctr pad) ∗
        DirVecHeaps block capN ptrN d.next capP ptrP d.prev) ∗ R) by sep_perm) ?_
  apply Reaches.pure_left
  rintro ⟨hptr, hpad, hlnN, hcapN, hneN, hbN, hlnP, hcapP, hneP, hbP⟩
  rw [pad4_eq_leBytes32 hpad]
  exact hk capN capP ptrN ptrP (word32OfBytesLE pad 0)
    hptr hlnN hcapN hneN hbN hlnP hcapP hneP hbP

set_option maxHeartbeats 600000 in
theorem fromPb_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (spF pbPtr sretPtr bufPtr nrBufPtr : BitVec 64)
    (nrCap N physAvail slotsAvail freeStackNeed : Nat)
    (rbRef : AtomSep.MachineRegs)
    (hpl : SpqrChainPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded chainFromPbAtom pl)
    (hdealloc : ∀ (ptr : BitVec 64) (req pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa freeStackNeed))
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 192 ≤ 2 ^ 64)
    (hN_lt63 : N * 112 < 2 ^ 63) (hbuf_bnd : bufPtr.toNat + N * 112 ≤ 2 ^ 64) :
    ∀ (ep : ChainEpochPB) (rest : List ChainEpochPB) (i : Nat)
      (sp0Bs : List (BitVec 8)) (rb : AtomSep.MachineRegs),
      i + (ep :: rest).length = N →
      sp0Bs.length = 8 →
      rb.sp = spF → rb.x29 = spF + 0x60#64 →
      rb.x11 = bufPtr → rb.x8 = BitVec.ofNat 64 (N * 112) →
      rb.x25 = BitVec.ofNat 64 (i * 112) →
      SimdPreserved rbRef rb →
      ReachesAt onExit (pl.atomAddr chainFromPbAtom.id + 0x88#64)
        (pl.atomAddr chainFromPbAtom.id + 0x318#64)
        (ctx ∗ regsOwn rb ∗
          AtomSep.StackBelow spF freeStackNeed ∗
          ptsTo spF .full sp0Bs ∗
          ptsTo (spF + 8#64) .full (leBytes64 (bufPtr + BitVec.ofNat 64 (N * 112))) ∗
          ptsTo (spF + 0x30#64) .full (leBytes64 pbPtr) ∗
          ptsTo (spF + 0x38#64) .full
            (leBytes64 sretPtr ++ (leBytes64 nrBufPtr ++ leBytes64 (BitVec.ofNat 64 nrCap))) ∗
          ptsTo (spF + 0x58#64) .full (leBytes64 bufPtr) ∗
          ChainEpochPBSliceOwn m.Block (bufPtr + BitVec.ofNat 64 (i * 112)) .full (ep :: rest) ∗
          m.Heap physAvail slotsAvail)
        (ctx ∗ AtomSep.StackBelow spF freeStackNeed ∗
          FromPbAt318 m.Heap m.Block spF pbPtr sretPtr bufPtr nrBufPtr
            nrCap i N physAvail slotsAvail (ep :: rest) rbRef)
  | ep, rest, i, sp0Bs, rb, hiN, hsp0, hsp, hx29, hx11, hx8, hx25, hsimd => by
    let curPtr := bufPtr + BitVec.ofNat 64 (i * 112)
    let mkCtx (herr : Chain.linksFromPb (ep :: rest) = .error .stateDecode) :
        FromPbExitCtx ctx m :=
      { spF, pbPtr, sretPtr, bufPtr, nrBufPtr, nrCap, i, N, physAvail, slotsAvail, freeStackNeed,
        ep, rest, rbRef, hpl, hcode, hdealloc, hsp_al, hsp_bnd, hiN, hN_lt63, hbuf_bnd, herr }
    have hrb : rb = { rb with
        sp := spF, x29 := spF + 0x60#64, x11 := bufPtr,
        x8 := BitVec.ofNat 64 (N * 112), x25 := BitVec.ofNat 64 (i * 112) } := by
      cases rb; dsimp only at *; simp only [hsp, hx29, hx11, hx8, hx25]
    have hcur_bnd : curPtr.toNat + 0x70 ≤ 2 ^ 64 :=
      add_ofNat_bound (n1 := i * 112) (n2 := 112)
        (by simp [List.length_cons] at hiN; omega)
    unfold ReachesAt
    conv in regsOwn rb => rw [hrb]
    dsimp only [ChainEpochPBSliceOwn, ChainEpochPBOwn, curPtr]
    dsimp only [curPtr] at hcur_bnd
    simp only [hcur_bnd, AtomSep.pure_true, AtomSep.emp_sepConj]
    cases hsend : ep.send with
    | none =>
      refine reaches_unpack_opt_none m.Block curPtr (by sep_frame; exact Entails.rfl)
        fun sw1 sw2 sw3 sw4 sw5 sw6 _ => ?_
      cases hrecv : ep.recv with
      | none =>
        refine reaches_unpack_opt_none m.Block (curPtr + 0x38#64)
          (by sep_frame; exact Entails.rfl) fun rw1 rw2 rw3 rw4 rw5 rw6 _ => ?_
        refine reaches_join_ptsTo curPtr (noneSpine56 sw1 sw2 sw3 sw4 sw5 sw6)
          (noneSpine56 rw1 rw2 rw3 rw4 rw5 rw6) (by simp [noneSpine56])
          (by show _ ⊢ (ptsTo curPtr .full _ ∗ ptsTo (curPtr + 0x38#64) .full _) ∗ _
              sep_frame; exact Entails.rfl) ?_
        rw [noneSpine56_append, ← List.append_nil (noneSpine56 rw1 rw2 rw3 rw4 rw5 rw6),
          noneSpine56_append rw1 rw2 rw3 rw4 rw5 rw6 [], List.append_nil]
        dsimp only [curPtr]
        generalize hoff25 : BitVec.ofNat 64 (i * 112) = off25
        sym_steps to 0x208; subst hoff25; sym_bind_regs rb208
        have herr := linksFromPb_cons_err (ep := ep) (rest := rest) (Or.inl hsend)
        refine reaches_bind_ptsTo112 (bufPtr + BitVec.ofNat 64 (i * 112))
          (by sep_frame; exact Entails.rfl) (by simp) fun elemBs helem => ?_
        exact Reaches.mono_pre
          (by dsimp only [mkCtx, FromPbExitCtx.fixedSlots, FromPbExitCtx.endPtr,
                FromPbExitCtx.curPtr, RecvOptHeap]; rw [hrecv]; dsimp only; sep_perm)
          (fromPb_exit_208 (mkCtx herr) sp0Bs elemBs rb208 vecNoneNicheWord rb208.x19 rb208.x26
            rb208.x12 hsp0 helem rfl rfl rfl rfl rfl rfl rfl rfl hsimd (Or.inl ⟨hrecv, rfl⟩))
      | some r =>
        refine reaches_unpack_opt_some m.Block (curPtr + 0x38#64) r
          (by sep_frame; exact Entails.rfl)
          fun capRN capRP ptrRN ptrRP padRW _ hlnRN hcapRN hneRN hbRN hlnRP hcapRP hneRP hbRP => ?_
        refine reaches_join_ptsTo curPtr (noneSpine56 sw1 sw2 sw3 sw4 sw5 sw6)
          (someSpine56 capRN ptrRN r.next.length capRP ptrRP r.prev.length r.ctr padRW)
          (by simp [noneSpine56, someSpine56, ChainFromPbPure.dirHdr56])
          (by show _ ⊢ (ptsTo curPtr .full _ ∗ ptsTo (curPtr + 0x38#64) .full _) ∗ _
              sep_frame; exact Entails.rfl) ?_
        rw [noneSpine56_append,
          ← List.append_nil (someSpine56 capRN ptrRN r.next.length capRP ptrRP r.prev.length r.ctr padRW),
          spine112_append [], List.append_nil]
        dsimp only [curPtr]
        generalize hoff25 : BitVec.ofNat 64 (i * 112) = off25
        sym_steps to 0x208; subst hoff25; sym_bind_regs rb208
        have herr := linksFromPb_cons_err (ep := ep) (rest := rest) (Or.inl hsend)
        refine reaches_bind_ptsTo112 (bufPtr + BitVec.ofNat 64 (i * 112))
          (by sep_frame; exact Entails.rfl) (by simp) fun elemBs helem => ?_
        sep_rw [pack_recvOptHeap_some m.Block hrecv hlnRN hcapRN hneRN hbRN hlnRP hcapRP hneRP hbRP]
        exact Reaches.mono_pre
          (by dsimp only [mkCtx, FromPbExitCtx.fixedSlots, FromPbExitCtx.endPtr,
                FromPbExitCtx.curPtr]; sep_perm)
          (fromPb_exit_208 (mkCtx herr) sp0Bs elemBs rb208
            (BitVec.ofNat 64 capRN) ptrRN (BitVec.ofNat 64 capRP) ptrRP hsp0 helem
            rfl rfl rfl rfl rfl rfl rfl rfl hsimd
            (Or.inr ⟨r, capRN, capRP, ptrRN, ptrRP, hrecv, hlnRN, hcapRN, hneRN, hbRN,
              hlnRP, hcapRP, hneRP, hbRP, rfl, rfl, rfl, rfl⟩))
    | some s =>
      refine reaches_unpack_opt_some m.Block curPtr s (by sep_frame; exact Entails.rfl)
        fun capSN capSP ptrSN ptrSP padSW hptrS hlnSN hcapSN hneSN hbSN hlnSP hcapSP hneSP hbSP => ?_
      have hcmnS : (BitVec.ofNat 64 capSN + 1#64 == 0#64) = false := some_cmn1_false hcapSN
      cases hrecv : ep.recv with
      | none =>
        refine reaches_unpack_opt_none m.Block (curPtr + 0x38#64)
          (by sep_frame; exact Entails.rfl) fun rw1 rw2 rw3 rw4 rw5 rw6 _ => ?_
        refine reaches_join_ptsTo curPtr
          (someSpine56 capSN ptrSN s.next.length capSP ptrSP s.prev.length s.ctr padSW)
          (noneSpine56 rw1 rw2 rw3 rw4 rw5 rw6)
          (by simp [someSpine56, ChainFromPbPure.dirHdr56, noneSpine56])
          (by show _ ⊢ (ptsTo curPtr .full _ ∗ ptsTo (curPtr + 0x38#64) .full _) ∗ _
              sep_frame; exact Entails.rfl) ?_
        rw [spine112_append, ← List.append_nil (noneSpine56 rw1 rw2 rw3 rw4 rw5 rw6),
          noneSpine56_append rw1 rw2 rw3 rw4 rw5 rw6 [], List.append_nil]
        dsimp only [curPtr]
        generalize hoff25 : BitVec.ofNat 64 (i * 112) = off25
        sym_steps to 0xb0
        by_cases htstS : ((BitVec.ofNat 64 s.next.length &&& 0xffffffffffffffdf#64) == 0#64) = true
        · have htstS_bne :
              ((BitVec.ofNat 64 s.next.length &&& 0xffffffffffffffdf#64) != 0#64) = false := by
            simp [bne, htstS]
          have hs_ok := ced_fromPb_ok_of_tst (by omega) htstS
          have herr := linksFromPb_cons_err (ep := ep) (rest := rest)
            (Or.inr (Or.inr (Or.inl ⟨s, _, hsend, hs_ok, hrecv⟩)))
          sym_steps to 0x17c; subst hoff25; sym_bind_regs rb17c
          refine reaches_bind_ptsTo112 (bufPtr + BitVec.ofNat 64 (i * 112))
            (by sep_frame; exact Entails.rfl) (by simp) fun elemBs helem => ?_
          exact Reaches.mono_pre
            (by dsimp only [mkCtx, FromPbExitCtx.fixedSlots, FromPbExitCtx.endPtr,
                  FromPbExitCtx.curPtr]; sep_perm)
            (fromPb_exit_17c (mkCtx herr) s capSN capSP ptrSN ptrSP sp0Bs elemBs rb17c
              hsp0 helem hlnSN hcapSN hneSN hbSN hlnSP hcapSP hneSP hbSP
              rfl rfl rfl rfl rfl rfl rfl rfl hsimd)
        · have htstS_f : ((BitVec.ofNat 64 s.next.length &&& 0xffffffffffffffdf#64) == 0#64) = false :=
            Bool.eq_false_iff.mpr htstS
          have htstS_bne :
              ((BitVec.ofNat 64 s.next.length &&& 0xffffffffffffffdf#64) != 0#64) = true := by
            simp [bne, htstS_f]
          have hs_err := ced_fromPb_err_of_tst (by omega) htstS_f
          have herr := linksFromPb_cons_err (ep := ep) (rest := rest)
            (Or.inr (Or.inl ⟨s, hsend, hs_err⟩))
          sym_steps to 0x1c4; subst hoff25; sym_bind_regs rb1c4
          refine reaches_bind_ptsTo112 (bufPtr + BitVec.ofNat 64 (i * 112))
            (by sep_frame; exact Entails.rfl) (by simp) fun elemBs helem => ?_
          exact Reaches.mono_pre
            (by dsimp only [mkCtx, FromPbExitCtx.fixedSlots, FromPbExitCtx.endPtr,
                  FromPbExitCtx.curPtr, RecvOptHeap]; rw [hrecv]; dsimp only; sep_perm)
            (fromPb_exit_1c4 (mkCtx herr) s capSN capSP ptrSN ptrSP sp0Bs elemBs rb1c4
              vecNoneNicheWord rb1c4.x19 rb1c4.x26 rb1c4.x12 hsp0 helem
              hlnSN hcapSN hneSN hbSN hlnSP hcapSP hneSP hbSP
              rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd (Or.inl ⟨hrecv, rfl⟩))
      | some r =>
        refine reaches_unpack_opt_some m.Block (curPtr + 0x38#64) r
          (by sep_frame; exact Entails.rfl)
          fun capRN capRP ptrRN ptrRP padRW hptrR hlnRN hcapRN hneRN hbRN hlnRP hcapRP hneRP hbRP => ?_
        have hcmnR : (BitVec.ofNat 64 capRN + 1#64 == 0#64) = false := some_cmn1_false hcapRN
        refine reaches_join_ptsTo curPtr
          (someSpine56 capSN ptrSN s.next.length capSP ptrSP s.prev.length s.ctr padSW)
          (someSpine56 capRN ptrRN r.next.length capRP ptrRP r.prev.length r.ctr padRW)
          (by simp [someSpine56, ChainFromPbPure.dirHdr56])
          (by show _ ⊢ (ptsTo curPtr .full _ ∗ ptsTo (curPtr + 0x38#64) .full _) ∗ _
              sep_frame; exact Entails.rfl) ?_
        rw [spine112_append,
          ← List.append_nil (someSpine56 capRN ptrRN r.next.length capRP ptrRP r.prev.length r.ctr padRW),
          spine112_append [], List.append_nil]
        dsimp only [curPtr]
        generalize hoff25 : BitVec.ofNat 64 (i * 112) = off25
        sym_steps to 0xb0
        by_cases htstS : ((BitVec.ofNat 64 s.next.length &&& 0xffffffffffffffdf#64) == 0#64) = true
        · have htstS_bne :
              ((BitVec.ofNat 64 s.next.length &&& 0xffffffffffffffdf#64) != 0#64) = false := by
            simp [bne, htstS]
          have hs_ok := ced_fromPb_ok_of_tst (by omega) htstS
          sym_steps to 0xc4
          by_cases htstR : ((BitVec.ofNat 64 r.next.length &&& 0xffffffffffffffdf#64) == 0#64) = true
          · -- Both `s` and `r` valid: in-place conversion succeeds!
            have htstR_bne :
                ((BitVec.ofNat 64 r.next.length &&& 0xffffffffffffffdf#64) != 0#64) = false := by
              simp [bne, htstR]
            have hr_ok := ced_fromPb_ok_of_tst (by omega) htstR
            sym_steps to 0x100; subst hoff25
            conv in ptsTo (bufPtr + BitVec.ofNat 64 (i * 112)) _ _ =>
              rw [← List.append_nil (leBytes32 padRW), ← spine112_append (rest := []),
                List.append_nil, ← spine112_append]
            refine reaches_split_ptsTo curPtr
              (someSpine56 capSN ptrSN s.next.length capSP ptrSP s.prev.length s.ctr padSW)
              (someSpine56 capRN ptrRN r.next.length capRP ptrRP r.prev.length r.ctr padRW)
              (by simp [someSpine56, ChainFromPbPure.dirHdr56])
              (by dsimp only [curPtr]; sep_frame; exact Entails.rfl) ?_
            rw [show BitVec.ofNat 64
                (someSpine56 capSN ptrSN s.next.length capSP ptrSP s.prev.length s.ctr padSW).length =
                0x38#64 by simp [someSpine56, ChainFromPbPure.dirHdr56]]
            have hcedS := flat56_to_chainEpochDirOwn m.Block curPtr s capSN capSP ptrSN ptrSP
              (leBytes32 padSW) hptrS (by simp) hlnSN hcapSN hneSN hbSN hlnSP hcapSP hneSP hbSP
            have hcedR := flat56_to_chainEpochDirOwn m.Block (curPtr + 0x38#64) r
              capRN capRP ptrRN ptrRP (leBytes32 padRW) hptrR (by simp)
              hlnRN hcapRN hneRN hbRN hlnRP hcapRP hneRP hbRP
            let ced : ChainEpoch :=
              { send := { ctr := s.ctr, next := s.next, prev := { data := s.prev } }
                recv := { ctr := r.ctr, next := r.next, prev := { data := r.prev } } }
            have hep_own :
                (ptsTo curPtr .full
                    (someSpine56 capSN ptrSN s.next.length capSP ptrSP s.prev.length s.ctr padSW) ∗
                  DirVecHeaps m.Block capSN ptrSN s.next capSP ptrSP s.prev ∗
                  ptsTo (curPtr + 0x38#64) .full
                    (someSpine56 capRN ptrRN r.next.length capRP ptrRP r.prev.length r.ctr padRW) ∗
                  DirVecHeaps m.Block capRN ptrRN r.next capRP ptrRP r.prev) ⊢
                ChainEpochOwn m.Block curPtr .full ced := by
              unfold ChainEpochOwn someSpine56
              refine pure_sepConj_intro_left hcur_bnd ?_
              refine Entails.trans ?_ (sepConj_mono hcedS hcedR)
              sep_cancel
            refine Reaches.mono_pre
              (Entails.trans (by dsimp only [curPtr] at *; sep_frame; exact Entails.rfl)
                (sepConj_mono_left _ hep_own)) ?_
            have hx25_step : BitVec.ofNat 64 (i * 112) + 0x70#64 =
                BitVec.ofNat 64 ((i + 1) * 112) := by
              rw [ofNat64_add (by simp [List.length_cons] at hiN; omega),
                Nat.add_mul, Nat.one_mul]
            conv in regsOwn _ => rw [hx25_step]
            cases rest with
            | nil =>
              have hi1_eq : i + 1 = N := by simpa [List.length_singleton] using hiN
              rw [hi1_eq]
              sym_steps to 0x318
              sym_bind_regs rb318
              apply reachesAt_done rfl
              unfold FromPbAt318
              rw [linksFromPb_cons_ok hsend hs_ok hrecv hr_ok]
              simp only [Chain.linksFromPb, Except.map, ChainEpochSliceOwn,
                AtomSep.sepConj_emp]
              sym_pack_post [rb318, sp0Bs]
            | cons e2 rest2 =>
              have hi1_lt : i + 1 < N := by
                have hlen_c : (ep :: e2 :: rest2).length = rest2.length + 2 := rfl
                rw [hlen_c] at hiN; omega
              have hne_end : (BitVec.ofNat 64 (N * 112) == BitVec.ofNat 64 ((i + 1) * 112)) = false :=
                ofNat64_mul112_beq_false hi1_lt hN_lt63
              have hne_end_bne : (BitVec.ofNat 64 (N * 112) != BitVec.ofNat 64 ((i + 1) * 112)) = true := by
                simp [bne, hne_end]
              sym_steps to 0x88; sym_bind_regs rbNext
              have hcur_next : curPtr + 0x70#64 = bufPtr + BitVec.ofNat 64 ((i + 1) * 112) := by
                dsimp only [curPtr]
                rw [show (0x70#64 : BitVec 64) = BitVec.ofNat 64 112 from rfl,
                  addr_add_nat_add, Nat.add_mul, Nat.one_mul]
              rw [hcur_next]
              have hi_next : i + 1 + (e2 :: rest2).length = N := by
                have hlen_c1 : (ep :: e2 :: rest2).length = (e2 :: rest2).length + 1 := rfl
                rw [hlen_c1] at hiN; omega
              have hih := fromPb_loop m spF pbPtr sretPtr bufPtr nrBufPtr nrCap N
                physAvail slotsAvail freeStackNeed rbRef hpl hcode hdealloc hsp_al hsp_bnd
                hN_lt63 hbuf_bnd e2 rest2 (i + 1) sp0Bs rbNext
                hi_next hsp0
                rfl rfl rfl rfl rfl hsimd
              refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hih ?_
              unfold FromPbAt318
              rw [linksFromPb_cons_ok hsend hs_ok hrecv hr_ok]
              cases htail : Chain.linksFromPb (e2 :: rest2) with
              | ok cesTail =>
                dsimp only [Functor.map, Except.map]
                sym_open_inv as ⟨rbF, sp0F, hlenT, hsp0F, hspF, hx29F, hx0F, hx20F, hx23F,
                  hx11F, hx19F, hx27F, hx24F, hx22F, hx21F, hx25F, hsimdF⟩
                apply reachesAt_done rfl
                have hlen_ok : (ced :: cesTail).length = (ep :: e2 :: rest2).length := by
                  change cesTail.length + 1 = (e2 :: rest2).length + 1
                  omega
                dsimp only [ChainEpochSliceOwn]
                rw [← hcur_next]
                sym_pack_post [rbF, sp0F]
              | error err =>
                dsimp only [Functor.map, Except.map]
                sym_open_inv as ⟨rbF, sp0F, validPref, remSuffix, hlenT, hsp0F, hspF, hx29F,
                  hx23F, hx0F, hx20F, hx11F, hx19F, hx27F, hx24F, hx22F, hx21F, hx25F, hsimdF⟩
                apply reachesAt_done rfl
                have hadd1 : i + (ced :: validPref).length = i + 1 + validPref.length := by
                  change i + (validPref.length + 1) = i + 1 + validPref.length; omega
                have hlen_err :
                    (ced :: validPref).length + 1 + remSuffix.length =
                      (ep :: e2 :: rest2).length := by
                  change (validPref.length + 1) + 1 + remSuffix.length = (e2 :: rest2).length + 1
                  omega
                rw [← hadd1] at hx23F hx0F
                refine Entails.trans ?_ (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
                  (sepExists4_pure_intro rbF sp0F (ced :: validPref) remSuffix
                    ⟨hlen_err, hsp0F, hspF, hx29F, hx23F, hx0F, hx20F, hx11F, hx19F, hx27F,
                      hx24F, hx22F, hx21F, hx25F, hsimdF⟩)))
                dsimp only [ChainEpochSliceOwn, curPtr] at hcur_next ⊢
                rw [← hcur_next, ← hadd1]
                sep_cancel
          · have htstR_f : ((BitVec.ofNat 64 r.next.length &&& 0xffffffffffffffdf#64) == 0#64) = false :=
              Bool.eq_false_iff.mpr htstR
            have htstR_bne :
                ((BitVec.ofNat 64 r.next.length &&& 0xffffffffffffffdf#64) != 0#64) = true := by
              simp [bne, htstR_f]
            have hr_err := ced_fromPb_err_of_tst (by omega) htstR_f
            have herr := linksFromPb_cons_err (ep := ep) (rest := rest)
              (Or.inr (Or.inr (Or.inr ⟨s, _, r, hsend, hs_ok, hrecv, hr_err⟩)))
            sym_steps to 0x284; subst hoff25; sym_bind_regs rb284
            refine reaches_bind_ptsTo112 (bufPtr + BitVec.ofNat 64 (i * 112))
              (by sep_frame; exact Entails.rfl) (by simp) fun elemBs helem => ?_
            exact Reaches.mono_pre
              (by dsimp only [mkCtx, FromPbExitCtx.fixedSlots, FromPbExitCtx.endPtr,
                    FromPbExitCtx.curPtr]; sep_perm)
              (fromPb_exit_284 (mkCtx herr) s r capSN capSP capRN capRP ptrSN ptrSP ptrRN ptrRP
                sp0Bs elemBs rb284 hsp0 helem hlnSN hcapSN hneSN hbSN hlnSP hcapSP hneSP hbSP
                hlnRN hcapRN hneRN hbRN hlnRP hcapRP hneRP hbRP
                rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd)
        · have htstS_f : ((BitVec.ofNat 64 s.next.length &&& 0xffffffffffffffdf#64) == 0#64) = false :=
            Bool.eq_false_iff.mpr htstS
          have htstS_bne :
              ((BitVec.ofNat 64 s.next.length &&& 0xffffffffffffffdf#64) != 0#64) = true := by
            simp [bne, htstS_f]
          have hs_err := ced_fromPb_err_of_tst (by omega) htstS_f
          have herr := linksFromPb_cons_err (ep := ep) (rest := rest)
            (Or.inr (Or.inl ⟨s, hsend, hs_err⟩))
          sym_steps to 0x1c4; subst hoff25; sym_bind_regs rb1c4
          refine reaches_bind_ptsTo112 (bufPtr + BitVec.ofNat 64 (i * 112))
            (by sep_frame; exact Entails.rfl) (by simp) fun elemBs helem => ?_
          sep_rw [pack_recvOptHeap_some m.Block hrecv hlnRN hcapRN hneRN hbRN hlnRP hcapRP hneRP hbRP]
          exact Reaches.mono_pre
            (by dsimp only [mkCtx, FromPbExitCtx.fixedSlots, FromPbExitCtx.endPtr,
                  FromPbExitCtx.curPtr]; sep_perm)
            (fromPb_exit_1c4 (mkCtx herr) s capSN capSP ptrSN ptrSP sp0Bs elemBs rb1c4
              (BitVec.ofNat 64 capRN) ptrRN (BitVec.ofNat 64 capRP) ptrRP hsp0 helem
              hlnSN hcapSN hneSN hbSN hlnSP hcapSP hneSP hbSP
              rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd
              (Or.inr ⟨r, capRN, capRP, ptrRN, ptrRP, hrecv, hlnRN, hcapRN, hneRN, hbRN,
                hlnRP, hcapRP, hneRP, hbRP, rfl, rfl, rfl, rfl⟩))

end LibsignalBinary.Proofs.Spqr.ChainFromPbLoop
