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
public import LibsignalBinary.Proofs.Spqr.ChainNewPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainFromPbPure -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Spqr.ChainNewPure

/-!
# SPQR v1.6.0 `Chain::from_pb` Error Exits (`LibsignalBinary.Proofs.Spqr.ChainFromPbExitsBase`)

Defines the shared convergence assertion `FromPbAt318` and proves all four per-element error
cleanup paths (`0x208`, `0x1c4`, `0x17c`, and `0x284 -> 0x318`) for `Chain::from_pb` in
`LibsignalBinary` Phase 2.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChainFromPbExitsBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Entails Reaches ReachesAt
  emp ptsTo regsOwn
)
open AtomSep.Pure (leBytes32_word32OfBytesLE leBytes64_word64OfBytesLE)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoVerification.LibsignalSpqrV1 (
  EpochDirectionPB ChainEpochPB ChainEpoch Chain
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord ChainEpochSliceOwn ChainEpochPBSliceOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (
  chainFromPbAtom SpqrChainPlacement add_ofNat_bound addr_add_nat_add
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (
  dealloc_no_refund_ok reachesAt_done reaches_forget_ptsTo reaches_merge_uninit ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Spqr.ChainFromPbPure (
  some_cmn1_false dirHdr56 DirVecHeaps
)

/-! ## 1. Spine Helpers & `FromPbAt318` -/

export LibsignalBinary.Proofs.Spqr.ChainNewPure (SimdPreserved)

@[expose] def noneSpine56 (w1 w2 w3 w4 w5 w6 : BitVec 64) : List (BitVec 8) :=
  leBytes64 vecNoneNicheWord ++
    (leBytes64 w1 ++ (leBytes64 w2 ++ (leBytes64 w3 ++
      (leBytes64 w4 ++ (leBytes64 w5 ++ leBytes64 w6)))))

theorem tail48_eq_words6 {bs : List (BitVec 8)} (h : bs.length = 48) :
    leBytes64 vecNoneNicheWord ++ bs =
      noneSpine56 (word64OfBytesLE bs 0) (word64OfBytesLE bs 8) (word64OfBytesLE bs 16)
        (word64OfBytesLE bs 24) (word64OfBytesLE bs 32) (word64OfBytesLE bs 40) := by
  unfold noneSpine56; congr 1
  have hk : ∀ off, off + 8 ≤ 48 → leBytes64 (word64OfBytesLE bs off) = (bs.drop off).take 8 :=
    fun off hoff => leBytes64_word64OfBytesLE (by omega)
  have jm : ∀ a b : Nat, (bs.drop a).take b ++ bs.drop (a + b) = bs.drop a := fun a b => by
    rw [show bs.drop (a + b) = (bs.drop a).drop b from List.drop_drop.symm, List.take_append_drop]
  rw [hk 0 (by omega), hk 8 (by omega), hk 16 (by omega), hk 24 (by omega), hk 32 (by omega),
    hk 40 (by omega), List.drop_zero,
    show (bs.drop 40).take 8 = bs.drop 40 from List.take_of_length_le (by simp [h]),
    jm 32 8, jm 24 8, jm 16 8, jm 8 8, List.take_append_drop]

@[expose] def someSpine56 (capN : Nat) (ptrN : BitVec 64) (lenN : Nat)
    (capP : Nat) (ptrP : BitVec 64) (lenP : Nat) (ctr padW : BitVec 32) : List (BitVec 8) :=
  dirHdr56 capN ptrN lenN capP ptrP lenP ctr (leBytes32 padW)

theorem pad4_eq_leBytes32 {pad : List (BitVec 8)} (h : pad.length = 4) :
    pad = leBytes32 (word32OfBytesLE pad 0) := by
  rw [leBytes32_word32OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]

theorem spine112_append {capN : Nat} {ptrN : BitVec 64} {lenN capP : Nat}
    {ptrP : BitVec 64} {lenP : Nat} {ctr padW : BitVec 32} (rest : List (BitVec 8)) :
    someSpine56 capN ptrN lenN capP ptrP lenP ctr padW ++ rest =
      leBytes64 (BitVec.ofNat 64 capN) ++ (leBytes64 ptrN ++ (leBytes64 (BitVec.ofNat 64 lenN) ++
        (leBytes64 (BitVec.ofNat 64 capP) ++ (leBytes64 ptrP ++
          (leBytes64 (BitVec.ofNat 64 lenP) ++ (leBytes32 ctr ++ (leBytes32 padW ++ rest))))))) := by
  simp only [someSpine56, dirHdr56, List.append_assoc]

theorem noneSpine56_append (w1 w2 w3 w4 w5 w6 : BitVec 64) (rest : List (BitVec 8)) :
    noneSpine56 w1 w2 w3 w4 w5 w6 ++ rest =
      leBytes64 vecNoneNicheWord ++ (leBytes64 w1 ++ (leBytes64 w2 ++ (leBytes64 w3 ++
        (leBytes64 w4 ++ (leBytes64 w5 ++ (leBytes64 w6 ++ rest)))))) := by
  simp only [noneSpine56, List.append_assoc]

theorem reaches_prep_vec_dealloc {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (ptr : BitVec 64) (bs : List (BitVec 8))
    {post : BitVec 64 → SepProp}
    (hcap_ne0 : cap ≠ 0) (hle : bs.length ≤ cap) (hbnd : ptr.toNat + cap ≤ 2 ^ 64)
    (hperm : P ⊢
      (if cap = 0 then emp
      else ptsTo ptr .full bs ∗
        AtomSep.ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
        block ptr cap) ∗ R)
    (hk : Reaches onExit pc ((AtomSep.ptsToUninit ptr cap ∗ block ptr cap) ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  simp only [hcap_ne0, ite_false]
  refine reaches_forget_ptsTo ptr bs.length (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit ptr bs.length (cap - bs.length) (by omega)
    (by sep_frame; exact Entails.rfl) ?_
  rw [show bs.length + (cap - bs.length) = cap by omega]
  exact Reaches.mono_pre (by sep_perm) hk

/-- Unified post-loop assertion at `0x318` for decoding `rem` starting at index `i` (`i + rem.length = N`). -/
@[expose] def FromPbAt318 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (spF pbPtr sretPtr bufPtr nrBufPtr : BitVec 64)
    (nrCap i N physAvail slotsAvail : Nat)
    (rem : List ChainEpochPB) (rbRef : AtomSep.MachineRegs) : SepProp :=
  let endPtr := bufPtr + BitVec.ofNat 64 (N * 112)
  match Chain.linksFromPb rem with
  | .ok ces =>
    ∃ₛ (rb' : AtomSep.MachineRegs) (sp0Bs' : List (BitVec 8)),
      ⌜ces.length = rem.length ∧ sp0Bs'.length = 8 ∧
        rb'.sp = spF ∧ rb'.x29 = spF + 0x60#64 ∧
        rb'.x0 = endPtr ∧ rb'.x20 = endPtr ∧ rb'.x23 = endPtr ∧
        rb'.x11 = bufPtr ∧ rb'.x19 = 1#64 ∧ rb'.x27 = 255#64 ∧
        rb'.x24 = sretPtr ∧ rb'.x22 = nrBufPtr ∧
        rb'.x21 = BitVec.ofNat 64 nrCap ∧ rb'.x25 = pbPtr ∧
        SimdPreserved rbRef rb'⌝ ∗
      regsOwn rb' ∗
      ptsTo spF .full sp0Bs' ∗
      ptsTo (spF + 8#64) .full (leBytes64 endPtr) ∗
      ptsTo (spF + 0x30#64) .full (leBytes64 pbPtr) ∗
      ptsTo (spF + 0x38#64) .full
        (leBytes64 sretPtr ++ (leBytes64 nrBufPtr ++ leBytes64 (BitVec.ofNat 64 nrCap))) ∗
      ptsTo (spF + 0x58#64) .full (leBytes64 bufPtr) ∗
      ChainEpochSliceOwn block (bufPtr + BitVec.ofNat 64 (i * 112)) .full ces ∗
      heap physAvail slotsAvail
  | .error _ =>
    ∃ₛ (rb' : AtomSep.MachineRegs) (sp0Bs' : List (BitVec 8))
       (validPref : List ChainEpoch) (remSuffix : List ChainEpochPB),
      ⌜validPref.length + 1 + remSuffix.length = rem.length ∧ sp0Bs'.length = 8 ∧
        rb'.sp = spF ∧ rb'.x29 = spF + 0x60#64 ∧
        rb'.x23 = bufPtr + BitVec.ofNat 64 ((i + validPref.length) * 112) ∧
        rb'.x0 = bufPtr + BitVec.ofNat 64 ((i + validPref.length + 1) * 112) ∧
        rb'.x20 = endPtr ∧
        rb'.x11 = bufPtr ∧ rb'.x19 = 0#64 ∧ rb'.x27 = 0#64 ∧
        rb'.x24 = sretPtr ∧ rb'.x22 = nrBufPtr ∧
        rb'.x21 = BitVec.ofNat 64 nrCap ∧ rb'.x25 = pbPtr ∧
        SimdPreserved rbRef rb'⌝ ∗
      regsOwn rb' ∗
      ptsTo spF .full sp0Bs' ∗
      ptsTo (spF + 8#64) .full (leBytes64 endPtr) ∗
      ptsTo (spF + 0x30#64) .full (leBytes64 pbPtr) ∗
      ptsTo (spF + 0x38#64) .full
        (leBytes64 sretPtr ++ (leBytes64 nrBufPtr ++ leBytes64 (BitVec.ofNat 64 nrCap))) ∗
      ptsTo (spF + 0x58#64) .full (leBytes64 bufPtr) ∗
      ChainEpochSliceOwn block (bufPtr + BitVec.ofNat 64 (i * 112)) .full validPref ∗
      AtomSep.ptsToUninit (bufPtr + BitVec.ofNat 64 ((i + validPref.length) * 112)) 112 ∗
      ChainEpochPBSliceOwn block (bufPtr + BitVec.ofNat 64 ((i + validPref.length + 1) * 112))
        .full remSuffix ∗
      heap physAvail slotsAvail

/-! ## 2. Shared Error-Exit Context & Helpers -/

/-- Bundled invariant context shared by all four per-element `Chain::from_pb` error exits. -/
structure FromPbExitCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) (m : MallocngIface onExit pl) where
  spF : BitVec 64
  pbPtr : BitVec 64
  sretPtr : BitVec 64
  bufPtr : BitVec 64
  nrBufPtr : BitVec 64
  nrCap : Nat
  i : Nat
  N : Nat
  physAvail : Nat
  slotsAvail : Nat
  freeStackNeed : Nat
  ep : ChainEpochPB
  rest : List ChainEpochPB
  rbRef : AtomSep.MachineRegs
  hpl : SpqrChainPlacement pl
  hcode : ctx ⊢ CodeAtomLoaded chainFromPbAtom pl
  hdealloc : ∀ (ptr : BitVec 64) (req pa sa : Nat),
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa freeStackNeed)
  hsp_al : spF.toNat % 16 = 0
  hsp_bnd : spF.toNat + 192 ≤ 2 ^ 64
  hiN : i + (ep :: rest).length = N
  hN_lt63 : N * 112 < 2 ^ 63
  hbuf_bnd : bufPtr.toNat + N * 112 ≤ 2 ^ 64
  herr : Chain.linksFromPb (ep :: rest) = .error .stateDecode

abbrev FromPbExitCtx.endPtr {onExit pl ctx m} (c : @FromPbExitCtx onExit pl ctx m) : BitVec 64 :=
  c.bufPtr + BitVec.ofNat 64 (c.N * 112)

abbrev FromPbExitCtx.curPtr {onExit pl ctx m} (c : @FromPbExitCtx onExit pl ctx m) : BitVec 64 :=
  c.bufPtr + BitVec.ofNat 64 (c.i * 112)

abbrev FromPbExitCtx.fixedSlots {onExit pl ctx m} (c : @FromPbExitCtx onExit pl ctx m) : SepProp :=
  ptsTo (c.spF + 8#64) .full (leBytes64 c.endPtr) ∗
  ptsTo (c.spF + 0x30#64) .full (leBytes64 c.pbPtr) ∗
  ptsTo (c.spF + 0x38#64) .full
    (leBytes64 c.sretPtr ++ (leBytes64 c.nrBufPtr ++ leBytes64 (BitVec.ofNat 64 c.nrCap))) ∗
  ptsTo (c.spF + 0x58#64) .full (leBytes64 c.bufPtr)

abbrev FromPbExitCtx.post318 {onExit pl ctx m} (c : @FromPbExitCtx onExit pl ctx m) : SepProp :=
  ctx ∗ AtomSep.StackBelow c.spF c.freeStackNeed ∗
    FromPbAt318 m.Heap m.Block c.spF c.pbPtr c.sretPtr c.bufPtr c.nrBufPtr
      c.nrCap c.i c.N c.physAvail c.slotsAvail (c.ep :: c.rest) c.rbRef

abbrev VecBufOwn (block : BitVec 64 → Nat → SepProp) (cap : Nat) (ptr : BitVec 64)
    (bs : List (BitVec 8)) : SepProp :=
  if cap = 0 then emp
  else ptsTo ptr .full bs ∗
    AtomSep.ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptr cap

abbrev RecvOptCase (ep : ChainEpochPB) (x20 x19 x26 x12 : BitVec 64) : Prop :=
  (ep.recv = none ∧ x20 = vecNoneNicheWord) ∨
  ∃ (r : EpochDirectionPB) (capRN capRP : Nat) (ptrRN ptrRP : BitVec 64),
    ep.recv = some r ∧
    r.next.length ≤ capRN ∧ capRN < 2 ^ 63 ∧ ptrRN ≠ 0#64 ∧ ptrRN.toNat + capRN ≤ 2 ^ 64 ∧
    r.prev.length ≤ capRP ∧ capRP < 2 ^ 63 ∧ ptrRP ≠ 0#64 ∧ ptrRP.toNat + capRP ≤ 2 ^ 64 ∧
    x20 = BitVec.ofNat 64 capRN ∧ x19 = ptrRN ∧ x26 = BitVec.ofNat 64 capRP ∧ x12 = ptrRP

abbrev RecvOptHeap (block : BitVec 64 → Nat → SepProp)
    (ep : ChainEpochPB) (x20 x19 x26 x12 : BitVec 64) : SepProp :=
  match ep.recv with
  | none => emp
  | some r =>
    ∃ₛ (capRN capRP : Nat) (ptrRN ptrRP : BitVec 64),
      ⌜x20 = BitVec.ofNat 64 capRN ∧ x19 = ptrRN ∧ x26 = BitVec.ofNat 64 capRP ∧ x12 = ptrRP ∧
        r.next.length ≤ capRN ∧ capRN < 2 ^ 63 ∧ ptrRN ≠ 0#64 ∧ ptrRN.toNat + capRN ≤ 2 ^ 64 ∧
        r.prev.length ≤ capRP ∧ capRP < 2 ^ 63 ∧ ptrRP ≠ 0#64 ∧ ptrRP.toNat + capRP ≤ 2 ^ 64⌝ ∗
      DirVecHeaps block capRN ptrRN r.next capRP ptrRP r.prev

private theorem bv64_ne0_beq_false {n : Nat} (hne : n ≠ 0) (hlt : n < 2 ^ 64) :
    (BitVec.ofNat 64 n == 0#64) = false := by
  rw [Bool.eq_false_iff]; intro h; exact hne ((ofNat64_eq_zero_iff hlt).mp h)

private theorem FromPbExitCtx.hcur_bnd {onExit pl ctx m}
    (c : @FromPbExitCtx onExit pl ctx m) : c.curPtr.toNat + 112 ≤ 2 ^ 64 :=
  have := c.hbuf_bnd; have := c.hiN
  add_ofNat_bound (n1 := c.i * 112) (n2 := 112) (by simp [List.length_cons] at *; omega)

private theorem FromPbExitCtx.hcur_next {onExit pl ctx m}
    (c : @FromPbExitCtx onExit pl ctx m) :
    c.curPtr + 0x70#64 = c.bufPtr + BitVec.ofNat 64 ((c.i + 1) * 112) := by
  dsimp only [FromPbExitCtx.curPtr]
  rw [show (0x70#64 : BitVec 64) = BitVec.ofNat 64 112 from rfl, addr_add_nat_add,
    Nat.add_mul, Nat.one_mul]

local macro "fp_err_done" c:ident rb:ident sp0:term : tactic =>
  `(tactic| (
    have hcur_next := ($c).hcur_next
    apply reachesAt_done rfl
    unfold FromPbExitCtx.post318 FromPbAt318; rw [($c).herr]; dsimp only
    sym_pack_post [$rb, $sp0, ([] : List ChainEpoch), ($c).rest]
    all_goals first
      | by_cs_preserved
      | (dsimp only [$rb:term, FromPbExitCtx.curPtr, FromPbExitCtx.endPtr, FromPbExitCtx.fixedSlots] at *
         simp (config := { failIfUnchanged := false }) only [
           ChainEpochSliceOwn, List.length_nil, Nat.add_zero, ← hcur_next, AtomSep.emp_sepConj]
         first | trivial | omega | sep_perm | bv_omega)))

local macro "fp_dealloc_step" m:ident c:ident cap:ident ptr:ident "(" bs:term ")" hln:ident hb:ident
    callPc:num nextPc:num rbOut:ident "|" cont:tactic : tactic =>
  `(tactic| (
    by_cases hc : $cap = 0 <;> (
      first
      | (subst hc; (try dsimp only [VecBufOwn]); simp only [ite_true]; sym_steps to $nextPc)
      | (have hcbz := bv64_ne0_beq_false hc (by omega)
         refine reaches_prep_vec_dealloc ($m).Block $cap $ptr $bs hc $hln $hb
           (by sep_frame; exact Entails.rfl) ?_
         sym_steps to $callPc
         sym_call (dealloc_no_refund_ok $m $ptr $cap ($c).physAvail ($c).slotsAvail ($c).freeStackNeed ($c).hdealloc)
         sym_steps to $nextPc)
      sym_bind_regs $rbOut
      $cont)))

/-! ## 3. Error Exits `0x208`, `0x1c4`, `0x17c`, and `0x284 -> 0x318` -/

set_option maxHeartbeats 400000 in
theorem fromPb_exit_208 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (c : FromPbExitCtx ctx m) (sp0Bs elemBs : List (BitVec 8))
    (rb : AtomSep.MachineRegs) (x20 x19 x26 x12 : BitVec 64)
    (hsp0 : sp0Bs.length = 8) (helem : elemBs.length = 112)
    (hsp : rb.sp = c.spF) (hx29 : rb.x29 = c.spF + 0x60#64)
    (hx11 : rb.x11 = c.bufPtr) (hx23 : rb.x23 = c.curPtr)
    (hx20 : rb.x20 = x20) (hx19 : rb.x19 = x19) (hx26 : rb.x26 = x26) (hx12 : rb.x12 = x12)
    (hsimd : SimdPreserved c.rbRef rb)
    (hrecv_case : RecvOptCase c.ep x20 x19 x26 x12) :
    ReachesAt onExit (pl.atomAddr chainFromPbAtom.id + 0x208#64)
      (pl.atomAddr chainFromPbAtom.id + 0x318#64)
      (ctx ∗ regsOwn rb ∗ AtomSep.StackBelow c.spF c.freeStackNeed ∗
        ptsTo c.spF .full sp0Bs ∗ c.fixedSlots ∗ ptsTo c.curPtr .full elemBs ∗
        RecvOptHeap m.Block c.ep x20 x19 x26 x12 ∗
        ChainEpochPBSliceOwn m.Block (c.curPtr + 0x70#64) .full c.rest ∗
        m.Heap c.physAvail c.slotsAvail)
      c.post318 := by
  unfold ReachesAt
  have hcode := c.hcode; have hsp_al := c.hsp_al; have hsp_bnd := c.hsp_bnd; have hcur_bnd := c.hcur_bnd
  have hven_d5 := c.hpl.ven_from_pb_dealloc_244; have hven_d6 := c.hpl.ven_from_pb_dealloc_268
  dsimp only [FromPbExitCtx.fixedSlots, FromPbExitCtx.endPtr]
  rcases hrecv_case with ⟨hr_none, hx20_none⟩ | ⟨r, _, _, _, _, hr_some, _⟩
  · have hrb : rb = { rb with
        sp := c.spF, x29 := c.spF + 0x60#64, x11 := c.bufPtr,
        x23 := c.curPtr, x20 := vecNoneNicheWord } := by
      cases rb; dsimp only at *; simp only [hsp, hx29, hx11, hx23, hx20, hx20_none]
    dsimp only [RecvOptHeap]; rw [hr_none]
    conv in regsOwn rb => rw [hrb]
    refine reaches_forget_ptsTo c.curPtr 112 (by sep_frame; exact Entails.rfl) helem ?_
    sym_steps to 0x318; sym_bind_regs rb318
    fp_err_done c rb318 sp0Bs
  · dsimp only [RecvOptHeap]; rw [hr_some]; dsimp only
    sym_open_inv as ⟨capRN, capRP, ptrRN, ptrRP, h20, h19, h26, h12,
      hlnRN, hcapRN, hneRN, hbRN, hlnRP, hcapRP, hneRP, hbRP⟩
    dsimp only [DirVecHeaps]
    have hrb : rb = { rb with
        sp := c.spF, x29 := c.spF + 0x60#64, x11 := c.bufPtr,
        x23 := c.curPtr, x20 := BitVec.ofNat 64 capRN, x19 := ptrRN,
        x26 := BitVec.ofNat 64 capRP, x12 := ptrRP } := by
      cases rb; dsimp only at *
      simp only [hsp, hx29, hx11, hx23, hx20, hx19, hx26, hx12, h20, h19, h26, h12]
    conv in regsOwn rb => rw [hrb]
    refine reaches_forget_ptsTo c.curPtr 112 (by sep_frame; exact Entails.rfl) helem ?_
    have hcmnRN : (BitVec.ofNat 64 capRN + 1#64 != 0#64) = true := by
      rw [bne_iff_ne]; intro heq; have h := some_cmn1_false hcapRN
      change (BitVec.ofNat 64 capRN + 1#64 == 0#64) = false at h; rw [heq] at h; contradiction
    fp_dealloc_step m c capRN ptrRN (r.next) hlnRN hbRN 0x244 0x258 rb1 |
      (fp_dealloc_step m c capRP ptrRP (r.prev) hlnRP hbRP 0x268 0x318 rb318 |
        fp_err_done c rb318 sp0Bs)

set_option maxHeartbeats 400000 in
theorem fromPb_exit_1c4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (c : FromPbExitCtx ctx m) (s : EpochDirectionPB)
    (capSN capSP : Nat) (ptrSN ptrSP : BitVec 64)
    (sp0Bs elemBs : List (BitVec 8)) (rb : AtomSep.MachineRegs) (x20 x19 x26 x12 : BitVec 64)
    (hsp0 : sp0Bs.length = 8) (helem : elemBs.length = 112)
    (hlnSN : s.next.length ≤ capSN) (hcapSN : capSN < 2 ^ 63)
    (hneSN : ptrSN ≠ 0#64) (hbSN : ptrSN.toNat + capSN ≤ 2 ^ 64)
    (hlnSP : s.prev.length ≤ capSP) (hcapSP : capSP < 2 ^ 63)
    (hneSP : ptrSP ≠ 0#64) (hbSP : ptrSP.toNat + capSP ≤ 2 ^ 64)
    (hsp : rb.sp = c.spF) (hx29 : rb.x29 = c.spF + 0x60#64)
    (hx11 : rb.x11 = c.bufPtr) (hx23 : rb.x23 = c.curPtr)
    (hx24 : rb.x24 = BitVec.ofNat 64 capSN) (hx21 : rb.x21 = ptrSN)
    (hx9 : rb.x9 = BitVec.ofNat 64 s.next.length)
    (hx27 : rb.x27 = BitVec.ofNat 64 capSP) (hx28 : rb.x28 = ptrSP)
    (hx20 : rb.x20 = x20) (hx19 : rb.x19 = x19) (hx26 : rb.x26 = x26) (hx12 : rb.x12 = x12)
    (hsimd : SimdPreserved c.rbRef rb)
    (hrecv_case : RecvOptCase c.ep x20 x19 x26 x12) :
    ReachesAt onExit (pl.atomAddr chainFromPbAtom.id + 0x1c4#64)
      (pl.atomAddr chainFromPbAtom.id + 0x318#64)
      (ctx ∗ regsOwn rb ∗ AtomSep.StackBelow c.spF c.freeStackNeed ∗
        ptsTo c.spF .full sp0Bs ∗ c.fixedSlots ∗ ptsTo c.curPtr .full elemBs ∗
        DirVecHeaps m.Block capSN ptrSN s.next capSP ptrSP s.prev ∗
        RecvOptHeap m.Block c.ep x20 x19 x26 x12 ∗
        ChainEpochPBSliceOwn m.Block (c.curPtr + 0x70#64) .full c.rest ∗
        m.Heap c.physAvail c.slotsAvail)
      c.post318 := by
  unfold ReachesAt
  have hcode := c.hcode; have hsp_al := c.hsp_al
  have hven_d3 := c.hpl.ven_from_pb_dealloc_1dc; have hven_d4 := c.hpl.ven_from_pb_dealloc_1fc
  dsimp only [DirVecHeaps, FromPbExitCtx.fixedSlots, FromPbExitCtx.endPtr]
  have hrb : rb = { rb with
      sp := c.spF, x29 := c.spF + 0x60#64, x11 := c.bufPtr, x23 := c.curPtr,
      x24 := BitVec.ofNat 64 capSN, x21 := ptrSN, x9 := BitVec.ofNat 64 s.next.length,
      x27 := BitVec.ofNat 64 capSP, x28 := ptrSP } := by
    cases rb; dsimp only at *; simp only [hsp, hx29, hx11, hx23, hx24, hx21, hx9, hx27, hx28]
  conv in regsOwn rb => rw [hrb]
  refine reaches_forget_ptsTo c.spF 8 (by sep_frame; exact Entails.rfl) hsp0 ?_
  suffices h1e8 : ∀ rb1 : AtomSep.MachineRegs,
      rb1.sp = c.spF → rb1.x29 = c.spF + 0x60#64 → rb1.x11 = c.bufPtr → rb1.x23 = c.curPtr →
      rb1.x27 = BitVec.ofNat 64 capSP → rb1.x28 = ptrSP →
      rb1.x20 = x20 → rb1.x19 = x19 → rb1.x26 = x26 → rb1.x12 = x12 →
      SimdPreserved c.rbRef rb1 →
      ReachesAt onExit (pl.atomAddr chainFromPbAtom.id + 0x1e8#64)
        (pl.atomAddr chainFromPbAtom.id + 0x318#64)
        (ctx ∗ regsOwn rb1 ∗ AtomSep.StackBelow c.spF c.freeStackNeed ∗
          ptsTo c.spF .full (leBytes64 (BitVec.ofNat 64 s.next.length)) ∗ c.fixedSlots ∗
          ptsTo c.curPtr .full elemBs ∗ VecBufOwn m.Block capSP ptrSP s.prev ∗
          RecvOptHeap m.Block c.ep x20 x19 x26 x12 ∗
          ChainEpochPBSliceOwn m.Block (c.curPtr + 0x70#64) .full c.rest ∗
          m.Heap c.physAvail c.slotsAvail) c.post318 by
    fp_dealloc_step m c capSN ptrSN (s.next) hlnSN hbSN 0x1dc 0x1e8 rb1 |
      exact Reaches.mono_pre (by dsimp only [FromPbExitCtx.fixedSlots, FromPbExitCtx.endPtr]; sep_perm)
        (h1e8 rb1 rfl rfl rfl rfl rfl rfl (by simp [rb1, hx20]) (by simp [rb1, hx19])
          (by simp [rb1, hx26]) (by simp [rb1, hx12]) (by by_cs_preserved))
  intro rb1 hsp1 hx29_1 hx11_1 hx23_1 hx27_1 hx28_1 hx20_1 hx19_1 hx26_1 hx12_1 hsimd1
  unfold ReachesAt; dsimp only [FromPbExitCtx.fixedSlots, FromPbExitCtx.endPtr]
  have hrb1 : rb1 = { rb1 with
      sp := c.spF, x29 := c.spF + 0x60#64, x11 := c.bufPtr,
      x23 := c.curPtr, x27 := BitVec.ofNat 64 capSP, x28 := ptrSP } := by
    cases rb1; dsimp only at *; simp only [hsp1, hx29_1, hx11_1, hx23_1, hx27_1, hx28_1]
  conv in regsOwn rb1 => rw [hrb1]
  fp_dealloc_step m c capSP ptrSP (s.prev) hlnSP hbSP 0x1fc 0x208 rb208 |
    exact Reaches.mono_pre (by dsimp only [FromPbExitCtx.fixedSlots, FromPbExitCtx.endPtr]; sep_perm)
      (fromPb_exit_208 c (leBytes64 (BitVec.ofNat 64 s.next.length)) elemBs rb208
        x20 x19 x26 x12 (by simp) helem rfl rfl rfl rfl (by simp [rb208, hx20_1])
        (by simp [rb208, hx19_1]) (by simp [rb208, hx26_1]) (by simp [rb208, hx12_1])
        (by by_cs_preserved) hrecv_case)

set_option maxHeartbeats 400000 in
theorem fromPb_exit_17c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (c : FromPbExitCtx ctx m) (s : EpochDirectionPB)
    (capSN capSP : Nat) (ptrSN ptrSP : BitVec 64)
    (sp0Bs elemBs : List (BitVec 8)) (rb : AtomSep.MachineRegs)
    (hsp0 : sp0Bs.length = 8) (helem : elemBs.length = 112)
    (hlnSN : s.next.length ≤ capSN) (hcapSN : capSN < 2 ^ 63)
    (hneSN : ptrSN ≠ 0#64) (hbSN : ptrSN.toNat + capSN ≤ 2 ^ 64)
    (hlnSP : s.prev.length ≤ capSP) (hcapSP : capSP < 2 ^ 63)
    (hneSP : ptrSP ≠ 0#64) (hbSP : ptrSP.toNat + capSP ≤ 2 ^ 64)
    (hsp : rb.sp = c.spF) (hx29 : rb.x29 = c.spF + 0x60#64)
    (hx11 : rb.x11 = c.bufPtr) (hx25 : rb.x25 = BitVec.ofNat 64 (c.i * 112))
    (hx24 : rb.x24 = BitVec.ofNat 64 capSN) (hx21 : rb.x21 = ptrSN)
    (hx27 : rb.x27 = BitVec.ofNat 64 capSP) (hx28 : rb.x28 = ptrSP)
    (hsimd : SimdPreserved c.rbRef rb) :
    ReachesAt onExit (pl.atomAddr chainFromPbAtom.id + 0x17c#64)
      (pl.atomAddr chainFromPbAtom.id + 0x318#64)
      (ctx ∗ regsOwn rb ∗ AtomSep.StackBelow c.spF c.freeStackNeed ∗
        ptsTo c.spF .full sp0Bs ∗ c.fixedSlots ∗ ptsTo c.curPtr .full elemBs ∗
        DirVecHeaps m.Block capSN ptrSN s.next capSP ptrSP s.prev ∗
        ChainEpochPBSliceOwn m.Block (c.curPtr + 0x70#64) .full c.rest ∗
        m.Heap c.physAvail c.slotsAvail)
      c.post318 := by
  unfold ReachesAt
  have hcode := c.hcode; have hsp_al := c.hsp_al; have hsp_bnd := c.hsp_bnd; have hcur_bnd := c.hcur_bnd
  have hven_d1 := c.hpl.ven_from_pb_dealloc_190; have hven_d2 := c.hpl.ven_from_pb_dealloc_1b0
  dsimp only [DirVecHeaps, FromPbExitCtx.fixedSlots, FromPbExitCtx.endPtr]
  have hrb : rb = { rb with
      sp := c.spF, x29 := c.spF + 0x60#64, x11 := c.bufPtr,
      x25 := BitVec.ofNat 64 (c.i * 112), x24 := BitVec.ofNat 64 capSN, x21 := ptrSN,
      x27 := BitVec.ofNat 64 capSP, x28 := ptrSP } := by
    cases rb; dsimp only at *; simp only [hsp, hx29, hx11, hx25, hx24, hx21, hx27, hx28]
  conv in regsOwn rb => rw [hrb]
  refine reaches_forget_ptsTo c.curPtr 112 (by sep_frame; exact Entails.rfl) helem ?_
  suffices h1a0 : ∀ rb1 : AtomSep.MachineRegs,
      rb1.sp = c.spF → rb1.x29 = c.spF + 0x60#64 → rb1.x11 = c.bufPtr →
      rb1.x23 = c.curPtr → rb1.x20 = c.endPtr → rb1.x25 = c.pbPtr →
      rb1.x27 = BitVec.ofNat 64 capSP → rb1.x28 = ptrSP → SimdPreserved c.rbRef rb1 →
      ReachesAt onExit (pl.atomAddr chainFromPbAtom.id + 0x1a0#64)
        (pl.atomAddr chainFromPbAtom.id + 0x318#64)
        (ctx ∗ regsOwn rb1 ∗ AtomSep.StackBelow c.spF c.freeStackNeed ∗
          ptsTo c.spF .full sp0Bs ∗ c.fixedSlots ∗ AtomSep.ptsToUninit c.curPtr 112 ∗
          VecBufOwn m.Block capSP ptrSP s.prev ∗
          ChainEpochPBSliceOwn m.Block (c.curPtr + 0x70#64) .full c.rest ∗
          m.Heap c.physAvail c.slotsAvail) c.post318 by
    fp_dealloc_step m c capSN ptrSN (s.next) hlnSN hbSN 0x190 0x1a0 rb1 |
      exact Reaches.mono_pre (by dsimp only [FromPbExitCtx.fixedSlots, FromPbExitCtx.endPtr]; sep_perm)
        (h1a0 rb1 rfl rfl rfl rfl rfl rfl rfl rfl (by by_cs_preserved))
  intro rb1 hsp1 hx29_1 hx11_1 hx23_1 hx20_1 hx25_1 hx27_1 hx28_1 hsimd1
  unfold ReachesAt; dsimp only [FromPbExitCtx.fixedSlots, FromPbExitCtx.endPtr]
  have hrb1 : rb1 = { rb1 with
      sp := c.spF, x29 := c.spF + 0x60#64, x11 := c.bufPtr, x23 := c.curPtr,
      x20 := c.endPtr, x25 := c.pbPtr, x27 := BitVec.ofNat 64 capSP, x28 := ptrSP } := by
    cases rb1; dsimp only at *; simp only [hsp1, hx29_1, hx11_1, hx23_1, hx20_1, hx25_1, hx27_1, hx28_1]
  conv in regsOwn rb1 => rw [hrb1]
  fp_dealloc_step m c capSP ptrSP (s.prev) hlnSP hbSP 0x1b0 0x318 rb318 | fp_err_done c rb318 sp0Bs

set_option maxHeartbeats 500000 in
theorem fromPb_exit_284 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (c : FromPbExitCtx ctx m) (s r : EpochDirectionPB)
    (capSN capSP capRN capRP : Nat) (ptrSN ptrSP ptrRN ptrRP : BitVec 64)
    (sp0Bs elemBs : List (BitVec 8)) (rb : AtomSep.MachineRegs)
    (hsp0 : sp0Bs.length = 8) (helem : elemBs.length = 112)
    (hlnSN : s.next.length ≤ capSN) (hcapSN : capSN < 2 ^ 63)
    (hneSN : ptrSN ≠ 0#64) (hbSN : ptrSN.toNat + capSN ≤ 2 ^ 64)
    (hlnSP : s.prev.length ≤ capSP) (hcapSP : capSP < 2 ^ 63)
    (hneSP : ptrSP ≠ 0#64) (hbSP : ptrSP.toNat + capSP ≤ 2 ^ 64)
    (hlnRN : r.next.length ≤ capRN) (hcapRN : capRN < 2 ^ 63)
    (hneRN : ptrRN ≠ 0#64) (hbRN : ptrRN.toNat + capRN ≤ 2 ^ 64)
    (hlnRP : r.prev.length ≤ capRP) (hcapRP : capRP < 2 ^ 63)
    (hneRP : ptrRP ≠ 0#64) (hbRP : ptrRP.toNat + capRP ≤ 2 ^ 64)
    (hsp : rb.sp = c.spF) (hx29 : rb.x29 = c.spF + 0x60#64)
    (hx11 : rb.x11 = c.bufPtr) (hx25 : rb.x25 = BitVec.ofNat 64 (c.i * 112))
    (hx24 : rb.x24 = BitVec.ofNat 64 capSN) (hx21 : rb.x21 = ptrSN)
    (hx27 : rb.x27 = BitVec.ofNat 64 capSP) (hx28 : rb.x28 = ptrSP)
    (hx20 : rb.x20 = BitVec.ofNat 64 capRN) (hx19 : rb.x19 = ptrRN)
    (hx22 : rb.x22 = BitVec.ofNat 64 r.next.length)
    (hx26 : rb.x26 = BitVec.ofNat 64 capRP) (hx12 : rb.x12 = ptrRP)
    (hsimd : SimdPreserved c.rbRef rb) :
    ReachesAt onExit (pl.atomAddr chainFromPbAtom.id + 0x284#64)
      (pl.atomAddr chainFromPbAtom.id + 0x318#64)
      (ctx ∗ regsOwn rb ∗ AtomSep.StackBelow c.spF c.freeStackNeed ∗
        ptsTo c.spF .full sp0Bs ∗ c.fixedSlots ∗ ptsTo c.curPtr .full elemBs ∗
        DirVecHeaps m.Block capSN ptrSN s.next capSP ptrSP s.prev ∗
        DirVecHeaps m.Block capRN ptrRN r.next capRP ptrRP r.prev ∗
        ChainEpochPBSliceOwn m.Block (c.curPtr + 0x70#64) .full c.rest ∗
        m.Heap c.physAvail c.slotsAvail)
      c.post318 := by
  have hcode := c.hcode; have hsp_al := c.hsp_al; have hsp_bnd := c.hsp_bnd; have hcur_bnd := c.hcur_bnd
  have hven_d7 := c.hpl.ven_from_pb_dealloc_298; have hven_d8 := c.hpl.ven_from_pb_dealloc_2b8
  have hven_d9 := c.hpl.ven_from_pb_dealloc_2d4; have hven_d10 := c.hpl.ven_from_pb_dealloc_2f0
  dsimp only [DirVecHeaps, FromPbExitCtx.fixedSlots, FromPbExitCtx.endPtr]
  have hrb : rb = { rb with
      sp := c.spF, x29 := c.spF + 0x60#64, x11 := c.bufPtr,
      x25 := BitVec.ofNat 64 (c.i * 112), x24 := BitVec.ofNat 64 capSN, x21 := ptrSN,
      x27 := BitVec.ofNat 64 capSP, x28 := ptrSP, x20 := BitVec.ofNat 64 capRN, x19 := ptrRN,
      x22 := BitVec.ofNat 64 r.next.length, x26 := BitVec.ofNat 64 capRP, x12 := ptrRP } := by
    cases rb; dsimp only at *
    simp only [hsp, hx29, hx11, hx25, hx24, hx21, hx27, hx28, hx20, hx19, hx22, hx26, hx12]
  conv in regsOwn rb => rw [hrb]
  refine reaches_forget_ptsTo c.curPtr 112 (by sep_frame; exact Entails.rfl) helem ?_
  refine reaches_forget_ptsTo c.spF 8 (by sep_frame; exact Entails.rfl) hsp0 ?_
  let base284 := fun (r0 : AtomSep.MachineRegs) (extra : SepProp) =>
    ctx ∗ regsOwn r0 ∗ AtomSep.StackBelow c.spF c.freeStackNeed ∗ AtomSep.ptsToUninit c.spF 8 ∗
    c.fixedSlots ∗ AtomSep.ptsToUninit c.curPtr 112 ∗ extra ∗
    ChainEpochPBSliceOwn m.Block (c.curPtr + 0x70#64) .full c.rest ∗ m.Heap c.physAvail c.slotsAvail
  suffices h2a8 : ∀ rbA : AtomSep.MachineRegs,
      rbA.sp = c.spF → rbA.x29 = c.spF + 0x60#64 → rbA.x11 = c.bufPtr → rbA.x23 = c.curPtr →
      rbA.x24 = BitVec.ofNat 64 capSN → rbA.x21 = ptrSN → rbA.x27 = BitVec.ofNat 64 capSP →
      rbA.x28 = ptrSP → rbA.x22 = BitVec.ofNat 64 r.next.length →
      rbA.x26 = BitVec.ofNat 64 capRP → rbA.x12 = ptrRP → SimdPreserved c.rbRef rbA →
      ReachesAt onExit (pl.atomAddr chainFromPbAtom.id + 0x2a8#64)
        (pl.atomAddr chainFromPbAtom.id + 0x318#64)
        (base284 rbA (VecBufOwn m.Block capSN ptrSN s.next ∗ VecBufOwn m.Block capSP ptrSP s.prev ∗
          VecBufOwn m.Block capRP ptrRP r.prev)) c.post318 by
    fp_dealloc_step m c capRN ptrRN (r.next) hlnRN hbRN 0x298 0x2a8 rbA |
      exact Reaches.mono_pre (by dsimp only [base284, FromPbExitCtx.fixedSlots, FromPbExitCtx.endPtr]; sep_perm)
        (h2a8 rbA rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by by_cs_preserved))
  intro rbA hspA hx29A hx11A hx23A hx24A hx21A hx27A hx28A hx22A hx26A hx12A hsimdA
  suffices h2c0 : ∀ rbB : AtomSep.MachineRegs,
      rbB.sp = c.spF → rbB.x29 = c.spF + 0x60#64 → rbB.x11 = c.bufPtr → rbB.x23 = c.curPtr →
      rbB.x24 = BitVec.ofNat 64 capSN → rbB.x21 = ptrSN → rbB.x27 = BitVec.ofNat 64 capSP →
      rbB.x28 = ptrSP → rbB.x22 = BitVec.ofNat 64 r.next.length → SimdPreserved c.rbRef rbB →
      ReachesAt onExit (pl.atomAddr chainFromPbAtom.id + 0x2c0#64) (pl.atomAddr chainFromPbAtom.id + 0x318#64)
        (base284 rbB (VecBufOwn m.Block capSN ptrSN s.next ∗ VecBufOwn m.Block capSP ptrSP s.prev)) c.post318 by
    unfold ReachesAt; dsimp only [base284, FromPbExitCtx.fixedSlots, FromPbExitCtx.endPtr]
    have hrbA : rbA = { rbA with
        sp := c.spF, x29 := c.spF + 0x60#64, x11 := c.bufPtr,
        x23 := c.curPtr, x26 := BitVec.ofNat 64 capRP, x12 := ptrRP } := by
      cases rbA; dsimp only at *; simp only [hspA, hx29A, hx11A, hx23A, hx26A, hx12A]
    conv in regsOwn rbA => rw [hrbA]
    fp_dealloc_step m c capRP ptrRP (r.prev) hlnRP hbRP 0x2b8 0x2c0 rbB |
      exact Reaches.mono_pre (by dsimp only [base284, FromPbExitCtx.fixedSlots, FromPbExitCtx.endPtr]; sep_perm)
        (h2c0 rbB rfl rfl rfl rfl hx24A hx21A hx27A hx28A hx22A (by by_cs_preserved))
  intro rbB hspB hx29B hx11B hx23B hx24B hx21B hx27B hx28B hx22B hsimdB
  suffices h2dc : ∀ rbC : AtomSep.MachineRegs,
      rbC.sp = c.spF → rbC.x29 = c.spF + 0x60#64 → rbC.x11 = c.bufPtr →
      rbC.x20 = c.endPtr → rbC.x23 = c.curPtr → rbC.x27 = BitVec.ofNat 64 capSP →
      rbC.x28 = ptrSP → rbC.x22 = BitVec.ofNat 64 r.next.length → SimdPreserved c.rbRef rbC →
      ReachesAt onExit (pl.atomAddr chainFromPbAtom.id + 0x2dc#64) (pl.atomAddr chainFromPbAtom.id + 0x318#64)
        (base284 rbC (VecBufOwn m.Block capSP ptrSP s.prev)) c.post318 by
    unfold ReachesAt; dsimp only [base284, FromPbExitCtx.fixedSlots, FromPbExitCtx.endPtr]
    have hrbB : rbB = { rbB with
        sp := c.spF, x29 := c.spF + 0x60#64, x11 := c.bufPtr,
        x23 := c.curPtr, x24 := BitVec.ofNat 64 capSN, x21 := ptrSN } := by
      cases rbB; dsimp only at *; simp only [hspB, hx29B, hx11B, hx23B, hx24B, hx21B]
    conv in regsOwn rbB => rw [hrbB]
    fp_dealloc_step m c capSN ptrSN (s.next) hlnSN hbSN 0x2d4 0x2dc rbC |
      exact Reaches.mono_pre (by dsimp only [base284, FromPbExitCtx.fixedSlots, FromPbExitCtx.endPtr]; sep_perm)
        (h2dc rbC rfl rfl rfl rfl rfl hx27B hx28B hx22B (by by_cs_preserved))
  intro rbC hspC hx29C hx11C hx20C hx23C hx27C hx28C hx22C hsimdC
  unfold ReachesAt; dsimp only [base284, FromPbExitCtx.fixedSlots, FromPbExitCtx.endPtr]
  have hrbC : rbC = { rbC with
      sp := c.spF, x29 := c.spF + 0x60#64, x11 := c.bufPtr, x20 := c.endPtr,
      x23 := c.curPtr, x27 := BitVec.ofNat 64 capSP, x28 := ptrSP, x22 := BitVec.ofNat 64 r.next.length } := by
    cases rbC; dsimp only at *; simp only [hspC, hx29C, hx11C, hx20C, hx23C, hx27C, hx28C, hx22C]
  conv in regsOwn rbC => rw [hrbC]
  fp_dealloc_step m c capSP ptrSP (s.prev) hlnSP hbSP 0x2f0 0x318 rb318 |
    fp_err_done c rb318 (leBytes64 (BitVec.ofNat 64 r.next.length))

end LibsignalBinary.Proofs.Spqr.ChainFromPbExitsBase
