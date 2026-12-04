/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import VerifiedLibraries.RustStd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import

/-! # `libsignal_cli_ratchet` `<Coins as RngCore>::fill_bytes` & `RawVecInner` (`Cli.SpqrSendRawVec`) — [LibsignalBinary](../../../README.md) -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendRawVec

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  emp_sepConj sepConj_emp sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left false_elim ptsTo_append
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
)
open VerifiedLibraries.RustStd (rustReallocSym rdlReallocGrowSpec)
open VerifiedLibraries.RustStd.Pure (
  rawVecGrowCap rawVecGrowCap_ge_req rawVecGrowCap_ge_double rawVecGrowCap_ge_eight
)
open LibsignalBinary.Proofs.Runtime.Defs (finishGrowU8FreshSpec finishGrowU8ReallocSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Cli.Coins (
  CoinsState coinsDraw coins_fill_sym_ok
  ratchetCoinsFillBytesUninitSpec ratchet_coins_fill_bytes_uninit_atom_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  ratchetCoinsFillBytesAtom ratchetFinishGrowAtom ratchetDoReserveAtom
  CliSpqrSendPlacement CliSpqrSendLoadedCtx
)

/-! ## 1. Shared Arithmetic & Separation-Logic Helpers -/
theorem max_malloc_req_lt_pow63 : MAX_MALLOC_REQ < 2 ^ 63 := by
  dsimp [MAX_MALLOC_REQ]; omega
private theorem getLsbD_63_false_of_toNat_lt {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    x.getLsbD 63 = false := by
  have heq : x = BitVec.ofNat 64 x.toNat := by simp
  rw [heq, BitVec.getLsbD_ofNat]
  simp [Nat.testBit_lt_two_pow hx]
private theorem reaches_contradict_false {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp} (hf : R ⊢ ⌜False⌝) :
    Reaches onExit pc R post :=
  Reaches.mono_pre (Entails.trans hf (false_elim (⌜False⌝ ∗ emp))) (Reaches.pure_left False.elim)
theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)
theorem reaches_exists_4th {α : Sort _} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {Φ : α → SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ x, Reaches onExit pc (A ∗ B ∗ C ∗ (Φ x ∗ rest)) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ((∃ₛ x, Φ x) ∗ rest)) post := by
  rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right,
    sepExists_sepConj_right]
  exact Reaches.exists_left hk
theorem reaches_pure_in_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C inner rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ (inner ∗ rest)) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ((⌜P⌝ ∗ inner) ∗ rest)) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)
/-- Discharges a procedure-return `Reaches` goal at `entry` from an `AbiCallOk` contract `hok`
with framed invariant `F` and pre-call callee-saved preservation `hcs0`. -/
theorem reaches_of_abiCallOk_frame {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx F P : SepProp} {spec : AbiSpec} {rb0 rb : MachineRegs} {cap : Nat}
    {Q : MachineRegs → SepProp}
    (hok : AbiCallOk onExit entry ctx spec)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp_eq : rb.sp = rb0.sp) (hx30_eq : rb.x30 = rb0.x30)
    (hcs0 : CalleeSavedPreserved rb0 rb)
    (hneed : spec.stackNeed ≤ cap)
    (hpre : P ⊢ spec.pre rb ∗ F)
    (hpost : ∀ rb', CalleeSavedPreserved rb rb' → spec.post rb rb' ∗ F ⊢ Q rb') :
    Reaches onExit entry (ctx ∗ regsOwn rb ∗ StackBelow rb0.sp cap ∗ P)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp cap ∗ Q rb') := by
  have hf := (AbiCallOk.frame F hok) rb cap hsp hneed
  dsimp only [AbiSpec.frame] at hf
  rw [hsp_eq, hx30_eq] at hf
  refine Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hpre))) ?_
  refine Reaches.mono_post (fun _ => sepConj_mono_right _ (sepExists_mono fun rb' => ?_)) hf
  refine pure_sepConj_elim_left fun hcs =>
    pure_sepConj_intro_left (CalleeSavedPreserved.trans hcs0 hcs) ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (hpost rb' hcs))
private theorem sp64_sret_props {sp : BitVec 64} (hsp_al : sp.toNat % 16 = 0)
    (h64 : 64 ≤ sp.toNat) :
    ((sp - 64#64) + 8#64) ≠ 0#64 ∧ ((sp - 64#64) + 8#64).toNat % 8 = 0 ∧
      ((sp - 64#64) + 8#64).toNat + 24 ≤ 2 ^ 64 := by
  have hsp_lt : sp.toNat < 2 ^ 64 := sp.isLt
  have hsub : (sp - 64#64).toNat = sp.toNat - 64 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 64 ≤ sp.toNat; exact h64)]; rfl
  have hadd : ((sp - 64#64) + 8#64).toNat = (sp.toNat - 64) + 8 := by
    rw [BitVec.toNat_add, hsub]
    change (sp.toNat - 64 + 8) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨fun heq => ?_, by omega, by omega⟩
  have hz : ((sp - 64#64) + 8#64).toNat = 0 := by rw [heq]; rfl
  omega
theorem ptsToU64_pair_eq (addr a b : BitVec 64) :
    (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b) =
      ptsTo addr .full (leBytes64 a ++ leBytes64 b) := by
  have hlen1 : (leBytes64 a).length = 8 := by simp [leBytes64]
  have hlen2 : (leBytes64 b).length = 8 := by simp [leBytes64]
  have happ := ptsTo_append (addr := addr) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b)
    (by rw [hlen1, hlen2]; decide)
  rw [hlen1] at happ
  exact happ.symm
private theorem bv_max_if {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (if BitVec.ofNat 64 y < BitVec.ofNat 64 x then BitVec.ofNat 64 x else BitVec.ofNat 64 y) =
      BitVec.ofNat 64 (Nat.max x y) := by
  have hlt_iff : (BitVec.ofNat 64 y < BitVec.ofNat 64 x) ↔ y < x := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  by_cases hlt : y < x
  · simp [hlt_iff.mpr hlt, Nat.max_eq_left (Nat.le_of_lt hlt)]
  · simp [show ¬ (BitVec.ofNat 64 y < BitVec.ofNat 64 x) from fun h => hlt (hlt_iff.mp h),
      Nat.max_eq_right (Nat.le_of_not_lt hlt)]
private theorem req_sum_lt_pow64 {oldCap a b : Nat}
    (h : rawVecGrowCap oldCap (a + b) ≤ MAX_MALLOC_REQ) : a + b < 2 ^ 64 := by
  have := rawVecGrowCap_ge_req oldCap (a + b); have := max_malloc_req_lt_pow63; omega
private theorem oldCap_dbl_lt_pow64 {oldCap req : Nat}
    (h : rawVecGrowCap oldCap req ≤ MAX_MALLOC_REQ) : 2 * oldCap < 2 ^ 64 := by
  have := rawVecGrowCap_ge_double oldCap req; have := max_malloc_req_lt_pow63; omega
private theorem grow_cap_eval_u8 {oldCap : Nat} {x1 x2 : BitVec 64}
    (hmax : rawVecGrowCap oldCap (x1.toNat + x2.toNat) ≤ MAX_MALLOC_REQ) :
    let sum := x2 + x1
    let dbl := (BitVec.ofNat 64 oldCap) <<< 1
    let m1 := if decide (dbl < sum) = true then sum else dbl
    let m2 := if decide (8#64 < m1) = true then m1 else 8#64
    m2 = BitVec.ofNat 64 (rawVecGrowCap oldCap (x1.toNat + x2.toNat)) := by
  have hsum_lt : x1.toNat + x2.toNat < 2 ^ 64 := req_sum_lt_pow64 hmax
  have hdbl_lt : 2 * oldCap < 2 ^ 64 := oldCap_dbl_lt_pow64 hmax
  have hsum_eq : x2 + x1 = BitVec.ofNat 64 (x1.toNat + x2.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_comm x2.toNat x1.toNat,
      Nat.mod_eq_of_lt hsum_lt]
  have hdbl_eq : (BitVec.ofNat 64 oldCap) <<< 1 = BitVec.ofNat 64 (2 * oldCap) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : oldCap < 2 ^ 64), Nat.shiftLeft_eq,
      show oldCap * 2 ^ 1 = 2 * oldCap by omega, Nat.mod_eq_of_lt hdbl_lt]
  dsimp only
  simp only [decide_eq_true_eq, hsum_eq, hdbl_eq]
  rw [bv_max_if hsum_lt hdbl_lt]
  have hm1_lt : Nat.max (x1.toNat + x2.toNat) (2 * oldCap) < 2 ^ 64 := by
    have hle8 : Nat.max (x1.toNat + x2.toNat) (2 * oldCap) ≤
        rawVecGrowCap oldCap (x1.toNat + x2.toNat) := Nat.le_max_left _ 8
    have := max_malloc_req_lt_pow63; omega
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv_max_if hm1_lt (by omega)]
  rfl
private theorem grow_cap_reg_fresh {x1 x2 : BitVec 64}
    (hmax : rawVecGrowCap 0 (x1.toNat + x2.toNat) ≤ MAX_MALLOC_REQ) :
    (let dbl := if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then (0#64 : BitVec 64)
       else (0#64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
     let m1 := if decide (dbl < x2 + x1) = true then x2 + x1 else dbl
     if decide (8#64 < m1) = true then m1 else BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)) =
      BitVec.ofNat 64 (rawVecGrowCap 0 (x1.toNat + x2.toNat)) :=
  grow_cap_eval_u8 (oldCap := 0) hmax
private theorem grow_cap_reg_grow {oldCap : Nat} {x1 x2 : BitVec 64}
    (hmax : rawVecGrowCap oldCap (x1.toNat + x2.toNat) ≤ MAX_MALLOC_REQ) :
    (let dbl := if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then
        BitVec.ofNat 64 oldCap <<< 1
       else (BitVec.ofNat 64 oldCap &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
     let m1 := if decide (dbl < x2 + x1) = true then x2 + x1 else dbl
     if decide (8#64 < m1) = true then m1 else BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)) =
      BitVec.ofNat 64 (rawVecGrowCap oldCap (x1.toNat + x2.toNat)) :=
  grow_cap_eval_u8 (oldCap := oldCap) hmax
/-! ## 2. `<libsignal_cli_ratchet::Coins as RngCore>::fill_bytes` (`ratchetCoinsFillBytesAtom`) -/
/-- `AbiSpec` for `<Coins as RngCore>::fill_bytes(&mut self, dst: &mut [u8])` overwriting an
initialized slice `ptsTo dstPtr .full oldDst` (wrapping `Coins.coinsFillSpec`). -/
@[expose] def ratchetCoinsFillBytesSpec (pl : LinkPlacement) (dqTape : Dfrac)
    (dstPtr nextPtr : BitVec 64) (oldDst tape : List (BitVec 8)) : AbiSpec where
  stackNeed := 80
  pre := fun rb =>
    ⌜rb.x1 = dstPtr ∧ rb.x2.toNat = oldDst.length ∧ dstPtr.toNat + oldDst.length ≤ 2 ^ 64⌝ ∗
    ptsTo dstPtr .full oldDst ∗ CoinsState pl dqTape nextPtr tape
  post := fun _ _ =>
    let nowLen := min tape.length oldDst.length
    ptsTo dstPtr .full (coinsDraw tape oldDst.length).1 ∗
    ptsTo nextPtr dqTape (tape.take nowLen) ∗
    CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen)
@[simp] theorem ratchetCoinsFillBytesSpec_frameX16 (pl : LinkPlacement) (dqTape : Dfrac)
    (dstPtr nextPtr : BitVec 64) (oldDst tape : List (BitVec 8)) :
    (ratchetCoinsFillBytesSpec pl dqTape dstPtr nextPtr oldDst tape).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem ratchetCoinsFillBytesSpec_frameX30 (pl : LinkPlacement) (dqTape : Dfrac)
    (dstPtr nextPtr : BitVec 64) (oldDst tape : List (BitVec 8)) :
    (ratchetCoinsFillBytesSpec pl dqTape dstPtr nextPtr oldDst tape).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
/-- `<Coins as RngCore>::fill_bytes` (`ratchetCoinsFillBytesAtom`) satisfies
`ratchetCoinsFillBytesUninitSpec` under `CliSpqrSendPlacement` + `CliSpqrSendLoadedCtx`. -/
theorem ratchet_coins_fill_bytes_uninit_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dqTape : Dfrac) (dstPtr nextPtr : BitVec 64) (len : Nat) (tape : List (BitVec 8))
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr ratchetCoinsFillBytesAtom.id) ctx
      (ratchetCoinsFillBytesUninitSpec pl dqTape dstPtr nextPtr len tape) :=
  ratchet_coins_fill_bytes_uninit_atom_ok dqTape dstPtr nextPtr len tape hpl.coins
    (Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel))
/-- `<Coins as RngCore>::fill_bytes` (`ratchetCoinsFillBytesAtom`) satisfies
`ratchetCoinsFillBytesSpec` (initialized destination buffer) under `CliSpqrSendPlacement` +
`CliSpqrSendLoadedCtx`. -/
theorem ratchet_coins_fill_bytes_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dqTape : Dfrac) (dstPtr nextPtr : BitVec 64) (oldDst tape : List (BitVec 8))
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr ratchetCoinsFillBytesAtom.id) ctx
      (ratchetCoinsFillBytesSpec pl dqTape dstPtr nextPtr oldDst tape) := by
  have hcoins : ctx ⊢ LibsignalBinary.Proofs.Cli.Coins.CoinsCodeCtx pl :=
    Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
  have hcode : ctx ⊢ CodeAtomLoaded ratchetCoinsFillBytesAtom pl :=
    Entails.trans hcoins (by unfold LibsignalBinary.Proofs.Cli.Coins.CoinsCodeCtx; sep_cancel)
  have hndef := hpl.coins.ndef_coins_fill
  have hven := hpl.coins.ven_ratchet_fill_tail
  have hcallee := coins_fill_sym_ok (onExit := onExit) dqTape dstPtr nextPtr oldDst tape
    hpl.coins hcoins
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [ratchetCoinsFillBytesSpec]
  refine reaches_pure_4th fun ⟨hx1, hx2, hdst_bnd⟩ => ?_
  sym_steps 2
  sym_call hcallee
/-! ## 3. Explicit-Capacity `Vec<u8>` Ownership & Reserve Budget Models -/
/-- Rust `Vec<u8>` / `String` (`24` B header `[cap @ +0x00, ptr @ +0x08, len @ +0x10]`) with
explicit capacity `cap`, `rfl`-refining `RustVecU8Own`. -/
@[expose] def RustVecU8CapOwn (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (bs : List (BitVec 8)) : SepProp :=
  ∃ₛ bufPtr : BitVec 64,
    ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
    ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗
    ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
    ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
    (if cap = 0 then emp
     else ptsTo bufPtr dq bs ∗
       (if dq = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
        else emp))
theorem rustVecU8Own_eq_exists_cap (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    RustVecU8Own block hdrPtr dq bs = ∃ₛ cap, RustVecU8CapOwn block hdrPtr dq cap bs := rfl
theorem rustVecU8CapOwn_to_own {block : BitVec 64 → Nat → SepProp}
    {hdrPtr : BitVec 64} {dq : Dfrac} {cap : Nat} {bs : List (BitVec 8)} :
    RustVecU8CapOwn block hdrPtr dq cap bs ⊢ RustVecU8Own block hdrPtr dq bs :=
  sepExists_intro (fun c => RustVecU8CapOwn block hdrPtr dq c bs) cap
theorem pack_rustVecU8CapOwn {block : BitVec 64 → Nat → SepProp}
    {ptr bufPtr : BitVec 64} {cap : Nat} {bs : List (BitVec 8)}
    (hp : ptr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
      ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      (if cap = 0 then emp
       else ptsTo bufPtr .full bs ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
         block bufPtr cap)) ⊢
      RustVecU8CapOwn block ptr .full cap bs := by
  dsimp only [RustVecU8CapOwn]
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left hp ?_
  simp only [↓reduceIte]
  sep_frame
/-- Combined allocator sub-stack budget covering both fresh `malloc` and `realloc`. -/
@[expose] def ratchetRawVecSubStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed)
@[expose] def ratchetGrowPhysAfter (oldCap newCap physAvail : Nat) : Nat :=
  if oldCap = 0 then physAvail - mallocPhysCost newCap
  else physAvail - reallocPhysCost newCap + freePhysRefund oldCap
@[expose] def ratchetGrowSlotsAfter (oldCap newCap slotsAvail : Nat) : Nat :=
  if oldCap = 0 then slotsAvail - mallocSlotsCost newCap else slotsAvail - reallocSlotsCost newCap
@[expose] def RatchetGrowBudgetOk (oldCap newCap physAvail slotsAvail : Nat) : Prop :=
  1 ≤ newCap ∧ newCap ≤ MAX_MALLOC_REQ ∧
    (if oldCap = 0 then mallocPhysCost newCap ≤ physAvail ∧ mallocSlotsCost newCap ≤ slotsAvail
     else reallocPhysCost newCap ≤ physAvail ∧ reallocSlotsCost newCap ≤ slotsAvail)
@[expose] def ratchetReserveCapAfter (cap len additional : Nat) : Nat :=
  if len + additional ≤ cap then cap else rawVecGrowCap cap (len + additional)
@[expose] def ratchetReservePhysAfter (cap len additional physAvail : Nat) : Nat :=
  if len + additional ≤ cap then physAvail
  else ratchetGrowPhysAfter cap (rawVecGrowCap cap (len + additional)) physAvail
@[expose] def ratchetReserveSlotsAfter (cap len additional slotsAvail : Nat) : Nat :=
  if len + additional ≤ cap then slotsAvail
  else ratchetGrowSlotsAfter cap (rawVecGrowCap cap (len + additional)) slotsAvail
@[expose] def RatchetReserveBudgetOk (cap len additional physAvail slotsAvail : Nat) : Prop :=
  if len + additional ≤ cap then True
  else RatchetGrowBudgetOk cap (rawVecGrowCap cap (len + additional)) physAvail slotsAvail
/-- Fast-path `Vec::reserve` identity when `bs.length + additional ≤ cap`. -/
theorem ratchet_vec_reserve_noop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (cap additional physAvail slotsAvail : Nat)
    (bs : List (BitVec 8)) (hfit : bs.length + additional ≤ cap) :
    bs.length + additional ≤ ratchetReserveCapAfter cap bs.length additional ∧
    ((RustVecU8CapOwn m.Block selfPtr .full cap bs ∗ m.Heap physAvail slotsAvail) ⊢
      (RustVecU8CapOwn m.Block selfPtr .full
          (ratchetReserveCapAfter cap bs.length additional) bs ∗
        m.Heap (ratchetReservePhysAfter cap bs.length additional physAvail)
          (ratchetReserveSlotsAfter cap bs.length additional slotsAvail))) := by
  simp only [ratchetReserveCapAfter, ratchetReservePhysAfter, ratchetReserveSlotsAfter,
    hfit, ↓reduceIte]
  exact ⟨trivial, Entails.rfl⟩
/-! ## 4. `<RawVecInner>::finish_grow` (`ratchetFinishGrowAtom`, `42i`) -/
/-- Fresh-allocation (`oldCap = 0`) contract for `ratchetFinishGrowAtom`. -/
theorem ratchet_finish_grow_fresh_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr : BitVec 64) (physAvail slotsAvail : Nat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hrt : RuntimeSatisfiesModule pl) :
    AbiCallOk onExit (pl.atomAddr ratchetFinishGrowAtom.id) ctx
      (finishGrowU8FreshSpec m.Heap m.Block outPtr physAvail slotsAvail m.mallocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded ratchetFinishGrowAtom pl :=
    Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
  have hven_shim := hpl.no_veneers ratchetFinishGrowAtom.id 0x54
  have hven_alloc := hpl.no_veneers ratchetFinishGrowAtom.id 0x60
  have hshim := hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx
  have halloc := hrt.rust_alloc_ok m physAvail slotsAvail hrt_ctx hm
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [finishGrowU8FreshSpec]
  refine reaches_pure_4th fun ⟨hx0, hout_nz, hout_al, hout_bnd, hx1, hnew1, hnewMax, hphys, hslots⟩ => ?_
  subst hx0
  have hlt63 : rb.x3.toNat < 2 ^ 63 := Nat.lt_of_le_of_lt hnewMax max_malloc_req_lt_pow63
  have hx3_ofNat : BitVec.ofNat 64 rb.x3.toNat = rb.x3 := by simp
  sym_stack_alloc 32
  sym_steps
  sym_branch hbr_bit63
  · exfalso
    rw [getLsbD_63_false_of_toNat_lt hlt63] at hbr_bit63
    exact Bool.false_ne_true hbr_bit63
  · sym_steps
    sym_branch hbr_old0
    · sym_branch hbr_new0
      · exfalso
        simp only [beq_iff_eq] at hbr_new0
        have hz : rb.x3.toNat = 0 := by rw [hbr_new0]; rfl
        omega
      · sym_call hshim
        sym_steps
        have halign1 : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat = 1 := rfl
        have hpure_alloc : 1 ≤ rb.x3.toNat ∧ rb.x3.toNat ≤ MAX_MALLOC_REQ ∧
            (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
            (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ rb.x3.toNat ∧
            mallocPhysCost rb.x3.toNat ≤ physAvail ∧ mallocSlotsCost rb.x3.toNat ≤ slotsAvail := by
          rw [halign1]; exact ⟨hnew1, hnewMax, by omega, hnew1, hphys, hslots⟩
        sym_call halloc
        sym_branch hbr_nz
        · sym_steps; sym_stack_free; rw [hx3_ofNat]; sym_ret; sym_pack_post [rb_ret.x0]
        · simp only [bne_eq_false_iff_eq] at hbr_nz
          simp only [hbr_nz, ne_eq, not_true_eq_false, false_and]
          exact reaches_contradict_false (by sep_cancel)
    · exfalso; simp [hx1] at hbr_old0
/-- Reallocation (`oldCap ≠ 0`) growth contract for `ratchetFinishGrowAtom`. -/
theorem ratchet_finish_grow_realloc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hrt : RuntimeSatisfiesModule pl) :
    AbiCallOk onExit (pl.atomAddr ratchetFinishGrowAtom.id) ctx
      (finishGrowU8ReallocSpec m.Heap m.Block outPtr oldPtr bs physAvail slotsAvail
        (Nat.max 64 m.reallocStackNeed)) := by
  have hcode : ctx ⊢ CodeAtomLoaded ratchetFinishGrowAtom pl :=
    Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
  have hven_realloc := hpl.no_veneers ratchetFinishGrowAtom.id 0x28
  have hrealloc : ∀ oldReq : Nat, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail
        (Nat.max 64 m.reallocStackNeed)) :=
    fun oldReq => hrt.rust_realloc_ok m oldPtr bs oldReq physAvail slotsAvail hrt_ctx hm
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [finishGrowU8ReallocSpec]
  refine reaches_pure_4th fun ⟨hx0, hout_nz, hout_al, hout_bnd, hx1_ne, hx2, hold_nz, hbsOld,
    holdNew, hnew1, hnewMax, hphys, hslots⟩ => ?_
  subst hx0 hx2
  have hlt63 : rb.x3.toNat < 2 ^ 63 := Nat.lt_of_le_of_lt hnewMax max_malloc_req_lt_pow63
  have hx3_ofNat : BitVec.ofNat 64 rb.x3.toNat = rb.x3 := by simp
  sym_stack_alloc 32
  sym_steps
  sym_branch hbr_bit63
  · exfalso
    rw [getLsbD_63_false_of_toNat_lt hlt63] at hbr_bit63
    exact Bool.false_ne_true hbr_bit63
  · sym_steps
    sym_branch hbr_old0
    · exfalso; simp only [beq_iff_eq] at hbr_old0; exact hx1_ne hbr_old0
    · sym_steps
      have halign1 : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat = 1 := rfl
      have hpure_realloc : rb.x2 ≠ 0#64 ∧
          (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
          (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ rb.x3.toNat ∧
          bs.length ≤ rb.x1.toNat ∧ rb.x1.toNat ≤ rb.x3.toNat ∧
          1 ≤ rb.x3.toNat ∧ rb.x3.toNat ≤ MAX_MALLOC_REQ ∧
          reallocPhysCost rb.x3.toNat ≤ physAvail ∧ reallocSlotsCost rb.x3.toNat ≤ slotsAvail := by
        rw [halign1]
        exact ⟨hold_nz, by omega, hnew1, hbsOld, holdNew, hnew1, hnewMax, hphys, hslots⟩
      have hcall_realloc := hrealloc rb.x1.toNat
      sym_call hcall_realloc
      sym_branch hbr_nz
      · sym_steps; sym_stack_free; rw [hx3_ofNat]; sym_ret; sym_pack_post [rb_ret.x0]
      · simp only [bne_eq_false_iff_eq] at hbr_nz
        simp only [hbr_nz, ne_eq, not_true_eq_false, false_and]
        exact reaches_contradict_false (by sep_cancel)
/-- Unified `AbiSpec` for `ratchetFinishGrowAtom` covering both `oldCap = 0` (`alloc`) and
`1 ≤ oldCap` (`realloc`). -/
@[expose] def ratchetFinishGrowSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (outPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail subStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + subStackNeed
  pre := fun rb =>
    let newReq := rb.x3.toNat
    ⌜rb.x0 = outPtr ∧ outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧
      rb.x1 = BitVec.ofNat 64 oldCap ∧ rb.x2 = oldPtr ∧
      oldPtr ≠ 0#64 ∧ bs.length ≤ oldCap ∧ oldCap ≤ newReq ∧
      RatchetGrowBudgetOk oldCap newReq physAvail slotsAvail⌝ ∗
    ptsToUninit outPtr 24 ∗
    (if oldCap = 0 then emp
     else ptsTo oldPtr .full bs ∗
       ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldCap - bs.length) ∗
       block oldPtr oldCap) ∗
    heap physAvail slotsAvail
  post := fun rb _ =>
    let newReq := rb.x3.toNat
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 outPtr .full 0#64 ∗ ptsToU64 (outPtr + 8#64) .full newPtr ∗
      ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗
      ptsTo newPtr .full bs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      block newPtr newReq ∗
      heap (ratchetGrowPhysAfter oldCap newReq physAvail)
        (ratchetGrowSlotsAfter oldCap newReq slotsAvail)
@[simp] theorem ratchetFinishGrowSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (outPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (pa sa sn : Nat) :
    (ratchetFinishGrowSpec heap block outPtr oldPtr oldCap bs pa sa sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem ratchetFinishGrowSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (outPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (pa sa sn : Nat) :
    (ratchetFinishGrowSpec heap block outPtr oldPtr oldCap bs pa sa sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
/-- Unified `AbiCallOk` for `ratchetFinishGrowAtom` across both fresh and realloc growth. -/
theorem ratchet_finish_grow_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (outPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hrt : RuntimeSatisfiesModule pl) :
    AbiCallOk onExit (pl.atomAddr ratchetFinishGrowAtom.id) ctx
      (ratchetFinishGrowSpec m.Heap m.Block outPtr oldPtr oldCap bs physAvail slotsAvail
        (ratchetRawVecSubStackNeed m)) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [ratchetFinishGrowSpec, RatchetGrowBudgetOk]
  refine reaches_pure_4th fun ⟨hx0, hout_nz, hout_al, hout_bnd, hx1, hx2, hold_nz, hbsOld, holdNew,
    hnew1, hnewMax, hcost⟩ => ?_
  by_cases hc0 : oldCap = 0
  · subst hc0
    have hbs_nil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hbs_nil; simp only [↓reduceIte, emp_sepConj] at hcost ⊢
    refine reaches_of_abiCallOk_frame (F := emp)
      (ratchet_finish_grow_fresh_ok m outPtr physAvail slotsAvail hpl hctx hrt_ctx hm hrt)
      hsp rfl rfl (CalleeSavedPreserved.refl rb)
      (Nat.add_le_add_left (Nat.le_max_left _ _) 32) ?_ ?_
    · dsimp only [finishGrowU8FreshSpec]; rw [sepConj_emp]
      exact pure_sepConj_intro_left
        ⟨hx0, hout_nz, hout_al, hout_bnd, hx1, hnew1, hnewMax, hcost.1, hcost.2⟩ Entails.rfl
    · intro rb' _
      dsimp only [finishGrowU8FreshSpec, ratchetGrowPhysAfter, ratchetGrowSlotsAfter]
      simp only [↓reduceIte, sepConj_emp, List.length_nil, Nat.sub_zero, BitVec.add_zero]
      refine sepExists_mono fun newPtr => ?_
      rw [Carbon.ptsTo_nil newPtr .full]; sep_frame
  · simp only [hc0, ↓reduceIte] at hcost ⊢
    have hold_lt63 : oldCap < 2 ^ 63 :=
      Nat.lt_of_le_of_lt (Nat.le_trans holdNew hnewMax) max_malloc_req_lt_pow63
    have hold_tn : (BitVec.ofNat 64 oldCap).toNat = oldCap := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hold_bv_ne : BitVec.ofNat 64 oldCap ≠ 0#64 := by
      intro hz; have ht := congrArg BitVec.toNat hz; rw [hold_tn] at ht
      change oldCap = 0 at ht; exact hc0 ht
    refine reaches_of_abiCallOk_frame (F := emp)
      (ratchet_finish_grow_realloc_ok m outPtr oldPtr bs physAvail slotsAvail hpl hctx hrt_ctx hm hrt)
      hsp rfl rfl (CalleeSavedPreserved.refl rb)
      (Nat.add_le_add_left (Nat.le_max_right _ _) 32) ?_ ?_
    · dsimp only [finishGrowU8ReallocSpec]; rw [sepConj_emp, hx1, hold_tn]
      refine pure_sepConj_intro_left ⟨hx0, hout_nz, hout_al, hout_bnd, hold_bv_ne, hx2, hold_nz,
        hbsOld, holdNew, hnew1, hnewMax, hcost.1, hcost.2⟩ ?_
      sep_perm
    · intro rb' _
      dsimp only [finishGrowU8ReallocSpec, ratchetGrowPhysAfter, ratchetGrowSlotsAfter]
      rw [hx1, hold_tn]; simp only [hc0, ↓reduceIte, sepConj_emp]; exact Entails.rfl
/-! ## 5. `<RawVecInner>::do_reserve_and_handle` (`ratchetDoReserveAtom`, `30i`) -/
/-- Fresh-allocation (`oldCap = 0`) 3-argument `(selfPtr @ x0, len @ x1, additional @ x2)`
contract for `ratchetDoReserveAtom` (`u8` elements). -/
@[expose] def ratchetDoReserveFreshSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64)
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 96 + allocStackNeed
  pre := fun rb =>
    let newCap := rawVecGrowCap 0 (rb.x1.toNat + rb.x2.toNat)
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ newCap ≤ MAX_MALLOC_REQ ∧
      mallocPhysCost newCap ≤ physAvail ∧ mallocSlotsCost newCap ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    heap physAvail slotsAvail
  post := fun rb _ =>
    let newCap := rawVecGrowCap 0 (rb.x1.toNat + rb.x2.toNat)
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr newCap ∗ block newPtr newCap ∗
      heap (physAvail - mallocPhysCost newCap) (slotsAvail - mallocSlotsCost newCap)
@[simp] theorem ratchetDoReserveFreshSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64) (pa sa sn : Nat) :
    (ratchetDoReserveFreshSpec heap block selfPtr oldPtr pa sa sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem ratchetDoReserveFreshSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64) (pa sa sn : Nat) :
    (ratchetDoReserveFreshSpec heap block selfPtr oldPtr pa sa sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
/-- Reallocation (`1 ≤ oldCap`) 3-argument `(selfPtr @ x0, len @ x1, additional @ x2)`
growth contract for `ratchetDoReserveAtom` (`u8` elements). -/
@[expose] def ratchetDoReserveGrowSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 96 + reallocStackNeed
  pre := fun rb =>
    let newCap := rawVecGrowCap oldCap (rb.x1.toNat + rb.x2.toNat)
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ 1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧
      bs.length ≤ oldCap ∧ newCap ≤ MAX_MALLOC_REQ ∧
      reallocPhysCost newCap ≤ physAvail ∧ reallocSlotsCost newCap ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
    ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗
    ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldCap - bs.length) ∗
    block oldPtr oldCap ∗ heap physAvail slotsAvail
  post := fun rb _ =>
    let newCap := rawVecGrowCap oldCap (rb.x1.toNat + rb.x2.toNat)
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsTo newPtr .full bs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
      block newPtr newCap ∗
      heap (physAvail - reallocPhysCost newCap + freePhysRefund oldCap)
        (slotsAvail - reallocSlotsCost newCap)
@[simp] theorem ratchetDoReserveGrowSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (pa sa sn : Nat) :
    (ratchetDoReserveGrowSpec heap block selfPtr oldPtr oldCap bs pa sa sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem ratchetDoReserveGrowSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (pa sa sn : Nat) :
    (ratchetDoReserveGrowSpec heap block selfPtr oldPtr oldCap bs pa sa sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
/-- Fresh-allocation (`oldCap = 0`) `AbiCallOk` for `ratchetDoReserveAtom`. -/
theorem ratchet_do_reserve_fresh_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (physAvail slotsAvail : Nat) (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hrt : RuntimeSatisfiesModule pl) :
    AbiCallOk onExit (pl.atomAddr ratchetDoReserveAtom.id) ctx
      (ratchetDoReserveFreshSpec m.Heap m.Block selfPtr oldPtr physAvail slotsAvail m.mallocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded ratchetDoReserveAtom pl :=
    Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
  have hven_fg := hpl.no_veneers ratchetDoReserveAtom.id 0x40
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [ratchetDoReserveFreshSpec]
  refine reaches_pure_4th fun ⟨hx0, hself16, hcapMax, hphys, hslots⟩ => ?_
  subst hx0
  let newCap := rawVecGrowCap 0 (rb.x1.toNat + rb.x2.toNat)
  have hsum_lt : rb.x1.toNat + rb.x2.toNat < 2 ^ 64 := req_sum_lt_pow64 hcapMax
  have hcap_lt64 : newCap < 2 ^ 64 := by have := max_malloc_req_lt_pow63; dsimp [newCap]; omega
  have hcap_ge8 : 8 ≤ newCap := rawVecGrowCap_ge_eight 0 (rb.x1.toNat + rb.x2.toNat)
  have hcap_toNat : (BitVec.ofNat 64 newCap).toNat = newCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt64]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 0#64 oldPtr)]
  sym_stack_alloc 64; sym_steps
  sym_branch hbr_ovf
  · exfalso; simp at hbr_ovf; omega
  · sym_steps; rw [grow_cap_reg_fresh hcapMax]
    obtain ⟨hout_nz, hout_al, hout_bnd⟩ := sp64_sret_props hsp hsp_bound
    have hpure_fg : ((rb.sp - 64#64) + 8#64) = ((rb.sp - 64#64) + 8#64) ∧
        ((rb.sp - 64#64) + 8#64) ≠ 0#64 ∧ ((rb.sp - 64#64) + 8#64).toNat % 8 = 0 ∧
        ((rb.sp - 64#64) + 8#64).toNat + 24 ≤ 2 ^ 64 ∧ 0#64 = 0#64 ∧
        1 ≤ (BitVec.ofNat 64 newCap).toNat ∧ (BitVec.ofNat 64 newCap).toNat ≤ MAX_MALLOC_REQ ∧
        mallocPhysCost (BitVec.ofNat 64 newCap).toNat ≤ physAvail ∧
        mallocSlotsCost (BitVec.ofNat 64 newCap).toNat ≤ slotsAvail := by
      rw [hcap_toNat]; exact ⟨rfl, hout_nz, hout_al, hout_bnd, rfl, by omega, hcapMax, hphys, hslots⟩
    dsimp only [newCap] at hcap_toNat hpure_fg
    have hfg := ratchet_finish_grow_fresh_ok m ((rb.sp - 64#64) + 8#64) physAvail slotsAvail
      hpl hctx hrt_ctx hm hrt
    sym_call hfg; rw [hcap_toNat]
    sym_open_inv as ⟨newPtr, hnew_nz, hnew_al, hnew_va, hnew_bnd⟩
    sym_steps; sym_stack_free; rw [← ptsToU64_pair_eq]; sym_ret; sym_pack_post [newPtr]
/-- Reallocation (`1 ≤ oldCap`) `AbiCallOk` for `ratchetDoReserveAtom`. -/
theorem ratchet_do_reserve_grow_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hrt : RuntimeSatisfiesModule pl) :
    AbiCallOk onExit (pl.atomAddr ratchetDoReserveAtom.id) ctx
      (ratchetDoReserveGrowSpec m.Heap m.Block selfPtr oldPtr oldCap bs physAvail slotsAvail
        (Nat.max 64 m.reallocStackNeed)) := by
  have hcode : ctx ⊢ CodeAtomLoaded ratchetDoReserveAtom pl :=
    Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
  have hven_fg := hpl.no_veneers ratchetDoReserveAtom.id 0x40
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [ratchetDoReserveGrowSpec]
  refine reaches_pure_4th fun ⟨hx0, hself16, hold1, hold_ne, hbsOld, hcapMax, hphys, hslots⟩ => ?_
  subst hx0
  let newCap := rawVecGrowCap oldCap (rb.x1.toNat + rb.x2.toNat)
  have hsum_lt : rb.x1.toNat + rb.x2.toNat < 2 ^ 64 := req_sum_lt_pow64 hcapMax
  have hold_lt64 : oldCap < 2 ^ 64 := by have := oldCap_dbl_lt_pow64 hcapMax; omega
  have hcap_lt64 : newCap < 2 ^ 64 := by have := max_malloc_req_lt_pow63; dsimp [newCap]; omega
  have hcap_ge8 : 8 ≤ newCap := rawVecGrowCap_ge_eight oldCap (rb.x1.toNat + rb.x2.toNat)
  have hold_le_new : oldCap ≤ newCap := by
    have := rawVecGrowCap_ge_double oldCap (rb.x1.toNat + rb.x2.toNat); dsimp [newCap]; omega
  have hold_toNat : (BitVec.ofNat 64 oldCap).toNat = oldCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt64]
  have hcap_toNat : (BitVec.ofNat 64 newCap).toNat = newCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt64]
  have hold_bv_ne : BitVec.ofNat 64 oldCap ≠ 0#64 := by
    intro heq; have ht := congrArg BitVec.toNat heq; rw [hold_toNat] at ht
    change oldCap = 0 at ht; omega
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 (BitVec.ofNat 64 oldCap) oldPtr)]
  sym_stack_alloc 64; sym_steps
  sym_branch hbr_ovf
  · exfalso; simp at hbr_ovf; omega
  · sym_steps; rw [grow_cap_reg_grow (oldCap := oldCap) hcapMax]
    obtain ⟨hout_nz, hout_al, hout_bnd⟩ := sp64_sret_props hsp hsp_bound
    have hpure_fg : ((rb.sp - 64#64) + 8#64) = ((rb.sp - 64#64) + 8#64) ∧
        ((rb.sp - 64#64) + 8#64) ≠ 0#64 ∧ ((rb.sp - 64#64) + 8#64).toNat % 8 = 0 ∧
        ((rb.sp - 64#64) + 8#64).toNat + 24 ≤ 2 ^ 64 ∧ BitVec.ofNat 64 oldCap ≠ 0#64 ∧
        oldPtr = oldPtr ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ (BitVec.ofNat 64 oldCap).toNat ∧
        (BitVec.ofNat 64 oldCap).toNat ≤ (BitVec.ofNat 64 newCap).toNat ∧
        1 ≤ (BitVec.ofNat 64 newCap).toNat ∧ (BitVec.ofNat 64 newCap).toNat ≤ MAX_MALLOC_REQ ∧
        reallocPhysCost (BitVec.ofNat 64 newCap).toNat ≤ physAvail ∧
        reallocSlotsCost (BitVec.ofNat 64 newCap).toNat ≤ slotsAvail := by
      rw [hold_toNat, hcap_toNat]
      exact ⟨rfl, hout_nz, hout_al, hout_bnd, hold_bv_ne, rfl, hold_ne, hbsOld, hold_le_new,
        by omega, hcapMax, hphys, hslots⟩
    dsimp only [newCap] at hcap_toNat hpure_fg
    have hblk_eq : m.Block oldPtr oldCap = m.Block oldPtr (BitVec.ofNat 64 oldCap).toNat := by
      rw [hold_toNat]
    have huninit_eq : ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldCap - bs.length) =
        ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length)
          ((BitVec.ofNat 64 oldCap).toNat - bs.length) := by rw [hold_toNat]
    sep_rw [Entails.of_eq hblk_eq]; sep_rw [Entails.of_eq huninit_eq]
    have hfg := ratchet_finish_grow_realloc_ok m ((rb.sp - 64#64) + 8#64) oldPtr bs
      physAvail slotsAvail hpl hctx hrt_ctx hm hrt
    sym_call hfg; rw [hold_toNat, hcap_toNat]
    sym_open_inv as ⟨newPtr, hnew_nz, hnew_al, hnew_va, hnew_bnd⟩
    sym_steps; sym_stack_free; rw [← ptsToU64_pair_eq]; sym_ret; sym_pack_post [newPtr]
/-- Unified `Vec<u8>`-header `AbiSpec` for `ratchetDoReserveAtom` (`oldCap = 0` or `1 ≤ oldCap`). -/
@[expose] def ratchetDoReserveSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail subStackNeed : Nat) : AbiSpec where
  stackNeed := 96 + subStackNeed
  pre := fun rb =>
    let newCap := rawVecGrowCap oldCap (rb.x1.toNat + rb.x2.toNat)
    ⌜rb.x0 = selfPtr ∧ RatchetGrowBudgetOk oldCap newCap physAvail slotsAvail⌝ ∗
    RustVecU8CapOwn block selfPtr .full oldCap bs ∗
    heap physAvail slotsAvail
  post := fun rb _ =>
    let newCap := rawVecGrowCap oldCap (rb.x1.toNat + rb.x2.toNat)
    RustVecU8CapOwn block selfPtr .full newCap bs ∗
    heap (ratchetGrowPhysAfter oldCap newCap physAvail)
      (ratchetGrowSlotsAfter oldCap newCap slotsAvail)
@[simp] theorem ratchetDoReserveSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (pa sa sn : Nat) :
    (ratchetDoReserveSpec heap block selfPtr oldCap bs pa sa sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem ratchetDoReserveSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (pa sa sn : Nat) :
    (ratchetDoReserveSpec heap block selfPtr oldCap bs pa sa sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
/-- Unified `AbiCallOk` for `ratchetDoReserveAtom` across both `oldCap = 0` (`alloc`) and
`1 ≤ oldCap` (`realloc`) on `RustVecU8CapOwn`. -/
theorem ratchet_do_reserve_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hrt : RuntimeSatisfiesModule pl) :
    AbiCallOk onExit (pl.atomAddr ratchetDoReserveAtom.id) ctx
      (ratchetDoReserveSpec m.Heap m.Block selfPtr oldCap bs physAvail slotsAvail
        (ratchetRawVecSubStackNeed m)) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [ratchetDoReserveSpec, RatchetGrowBudgetOk]
  refine reaches_pure_4th fun ⟨hx0, _, hnewMax, hcost⟩ => ?_
  conv in RustVecU8CapOwn _ _ _ oldCap bs => dsimp only [RustVecU8CapOwn]
  refine reaches_exists_4th fun bufPtr =>
    reaches_pure_in_4th fun ⟨hself24, hbsCap, hcap63, hbufNe, hbufBnd⟩ => ?_
  let newCap := rawVecGrowCap oldCap (rb.x1.toNat + rb.x2.toNat)
  have hnc8 : 8 ≤ newCap := rawVecGrowCap_ge_eight oldCap _
  have hnc63 : newCap < 2 ^ 63 := Nat.lt_of_le_of_lt hnewMax max_malloc_req_lt_pow63
  have hnc_ne0 : newCap ≠ 0 := by omega
  have hold_le_nc : oldCap ≤ newCap := by
    have := rawVecGrowCap_ge_double oldCap (rb.x1.toNat + rb.x2.toNat); dsimp [newCap]; omega
  by_cases hc0 : oldCap = 0
  · subst hc0
    have hbs_nil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hbs_nil; simp only [↓reduceIte, List.length_nil, sepConj_emp] at hcost ⊢
    refine reaches_of_abiCallOk_frame (F := ptsToU64 (selfPtr + 16#64) .full 0#64)
      (ratchet_do_reserve_fresh_ok m selfPtr bufPtr physAvail slotsAvail hpl hctx hrt_ctx hm hrt)
      hsp rfl rfl (CalleeSavedPreserved.refl rb)
      (Nat.add_le_add_left (Nat.le_max_left _ _) 96) ?_ ?_
    · dsimp only [ratchetDoReserveFreshSpec]
      refine Entails.trans ?_ (sepConj_mono_left _
        (pure_sepConj_intro_left ⟨hx0, by omega, hnewMax, hcost.1, hcost.2⟩ Entails.rfl))
      sep_perm
    · intro rb' _
      dsimp only [ratchetDoReserveFreshSpec, ratchetGrowPhysAfter, ratchetGrowSlotsAfter]
      simp only [↓reduceIte]; rw [sepExists_sepConj_left]
      refine sepExists_elim fun newPtr => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hnewNe, _, _, hnewBnd⟩ => ?_
      have hpack := pack_rustVecU8CapOwn (block := m.Block) (ptr := selfPtr) (bufPtr := newPtr)
        (cap := newCap) (bs := []) ⟨hself24, by simp, hnc63, hnewNe, hnewBnd⟩
      simp only [hnc_ne0, ↓reduceIte, List.length_nil, Nat.sub_zero, BitVec.add_zero,
        Carbon.ptsTo_nil newPtr .full, emp_sepConj] at hpack
      sep_rw [hpack]; sep_frame
  · simp only [hc0, ↓reduceIte] at hcost ⊢
    refine reaches_of_abiCallOk_frame
      (F := ptsToU64 (selfPtr + 16#64) .full (BitVec.ofNat 64 bs.length))
      (ratchet_do_reserve_grow_ok m selfPtr bufPtr oldCap bs physAvail slotsAvail
        hpl hctx hrt_ctx hm hrt)
      hsp rfl rfl (CalleeSavedPreserved.refl rb)
      (Nat.add_le_add_left (Nat.le_max_right _ _) 96) ?_ ?_
    · dsimp only [ratchetDoReserveGrowSpec]
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
        ⟨hx0, by omega, by omega, hbufNe, hbsCap, hnewMax, hcost.1, hcost.2⟩ Entails.rfl))
      sep_perm
    · intro rb' _
      dsimp only [ratchetDoReserveGrowSpec, ratchetGrowPhysAfter, ratchetGrowSlotsAfter]
      simp only [hc0, ↓reduceIte]; rw [sepExists_sepConj_left]
      refine sepExists_elim fun newPtr => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hnewNe, _, _, hnewBnd⟩ => ?_
      have hpack := pack_rustVecU8CapOwn (block := m.Block) (ptr := selfPtr) (bufPtr := newPtr)
        (cap := newCap) (bs := bs) ⟨hself24, Nat.le_trans hbsCap hold_le_nc, hnc63, hnewNe, hnewBnd⟩
      simp only [hnc_ne0, ↓reduceIte] at hpack; sep_rw [hpack]; sep_frame
end LibsignalBinary.Proofs.Cli.SpqrSendRawVec
