/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Prologue -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Prologue -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Keccak
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Keccak
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep

/-!
# `Decaps768` `SampleNTT` Row Sponge Loops `DEC#0..DEC#5` (`Decaps768SampleNttSponge`)

Proves the per-row 6-permutation `SHAKE-128` sponge block (`+0x42f4 .. +0x59e8`) of
`decapsulateNeonAtom`, plus shared `Decaps768` `MetaM` framing tactics (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 262144

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttSponge

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  MachineRegs SimdRegs SepProp Entails Reaches StackBelow
  regsOwn ptsTo ptsToUninit ptsTo_append ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  libcrux_ml_kem_cst16_off430Atom libcrux_ml_kem_cst16_off440Atom libcrux_ml_kem_cst16_off450Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure (decapsCtx_neonCode decapsCtx_sampleNttSubCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  decapsulateNeonAtom zetasAtom Decaps768Placement Decaps768LoadedCtx decapsulateNeonAtom_len
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Keccak (
  dec0Regs dec0EntryStack dec0ExitStack step_dec0_loop
  dec1Regs dec1EntryStack dec1ExitStack step_dec1_loop
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Keccak (
  dec2Regs dec2EntryStack dec2ExitStack step_dec2_loop
  dec3Regs dec3EntryStack dec3ExitStack step_dec3_loop
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Keccak (
  dec4Regs dec4EntryStack dec4ExitStack step_dec4_loop
  dec5Regs dec5EntryStack dec5ExitStack step_dec5_loop
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase (step_decaps_memset_uninit)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Prologue (seedDupVec)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase (
  sAbs colState0 cst0Vec cst10Vec cst20Vec seedDupVec_eq_dualLane
  zero_eq_dualLane_colState0 fneg0_eq_dualLane_colState0 regs_eq_of_simd
  rawSlots16 materialize_rawSlots16 ptsTo_addr_val_eq ptsTo_addr_to_scratch
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta (
  collectAtomsI mkSepChainI proveDirectPermI parseSpAddOffExt?
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom dualLane lane64_dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom shiftPl codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs (
  simd_ext_eq shake128InitState_getD keccakAbsorb_shake128_seed34
)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase (scratchSlot regsOwn_entails_of_eq)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (ext_lane64)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (packHalfwordsLE)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (KeccakState keccakF1600)

/-! ## 1. Constant Stack Bundles, Context Duplication, & `Decaps768` `MetaM` Tactics -/

/-- The `4 × 16`-byte duplicated `rho` vectors stored at `[sp + 0x200 .. sp + 0x240)`. -/
@[expose] def rhoDupSlots (sp : BitVec 64) (rho : List (BitVec 8)) : SepProp :=
  ptsTo (sp + 0x200#64) .full (leBytes128 (seedDupVec rho 3)) ∗ ptsTo (sp + 0x210#64) .full (leBytes128 (seedDupVec rho 2)) ∗
  ptsTo (sp + 0x220#64) .full (leBytes128 (seedDupVec rho 1)) ∗ ptsTo (sp + 0x230#64) .full (leBytes128 (seedDupVec rho 0))

/-- Read-only constant and pointer spill slots in `[sp + 0xb0 .. sp + 0x100) ∪ [sp + 0x1f0 .. sp + 0x240)`. -/
@[expose] def decapsSampleConstKeep (sp : BitVec 64) (rho : List (BitVec 8)) : SepProp :=
  ptsToUninit (sp + 0xb0#64) 8 ∗ ptsTo (sp + 0xb8#64) .full (leBytes64 (sp + 0x5d18#64)) ∗
  ptsTo (sp + 0xc0#64) .full libcrux_ml_kem_cst16_off450Atom.bytes ∗
  ptsTo (sp + 0xd0#64) .full libcrux_ml_kem_cst16_off440Atom.bytes ∗
  ptsToUninit (sp + 0xe0#64) 8 ∗ ptsTo (sp + 0xe8#64) .full (leBytes64 ((sp + 0x5800#64) + 11#64)) ∗
  ptsTo (sp + 0xf0#64) .full (leBytes64 (sp + 0x34d0#64)) ∗ ptsTo (sp + 0xf8#64) .full (leBytes64 (sp + 0x5908#64)) ∗
  ptsTo (sp + 0x1f0#64) .full libcrux_ml_kem_cst16_off430Atom.bytes ∗ rhoDupSlots sp rho

/-- Full `[sp + 0xb0 .. sp + 0x240)` constant/spill bundle across `SampleNTT` rows. -/
@[expose] def decapsSampleConstSlots (sp : BitVec 64) (rho : List (BitVec 8)) : SepProp :=
  ptsToUninit (sp + 0x100#64) 0xf0 ∗ decapsSampleConstKeep sp rho

/-- Live-in outer-loop register invariant at `SampleNTT` row header `+0x42f4`. -/
@[expose] def decapsOuterRegs (rb : MachineRegs) (pl : LinkPlacement) (sp rowVal : BitVec 64) : MachineRegs :=
  { rb with
    sp := sp, x8 := rowVal, x19 := 544#64, x21 := pl.atomAddr keccakRcAtom.id,
    x22 := pl.atomAddr zetasAtom.id, x23 := (sp + 0x5160#64) + 11#64, x24 := sp + 0x16b0#64,
    x25 := sp + 0x5268#64, x26 := 256#64, x27 := sp + 0x4b60#64, x28 := sp + 0x5160#64, x29 := sp + 0x6500#64 }

theorem dup_decaps_ctx {pl : LinkPlacement} {P : SepProp} (h : Decaps768LoadedCtx pl ⊢ P) :
    Decaps768LoadedCtx pl ⊢ Decaps768LoadedCtx pl ∗ P := by
  conv => lhs; rw [AtomSep.pers_dup (Decaps768LoadedCtx pl)]
  exact AtomSep.sepConj_mono_right _ h

theorem decaps_ctx_rc (pl : LinkPlacement) :
    Decaps768LoadedCtx pl ⊢ RODataAtomLoaded keccakRcAtom pl :=
  (decapsCtx_sampleNttSubCtx pl).trans ((AtomSep.sepConj_elim_right _ _).trans (AtomSep.sepConj_elim_left _ _))

theorem assoc4_r (a b c d e : AtomSep.SepProp) :
    ((a ∗ b ∗ c ∗ d) ∗ e) ⊢ (a ∗ b ∗ c ∗ d ∗ e) := by
  simp only [AtomSep.sepConj_assoc]; exact AtomSep.Entails.refl _

@[expose] def scratchListF : List (BitVec 64) → AtomSep.SepProp
  | [] => AtomSep.emp
  | [a] => SampleNttLoopKeccakBase.scratchSlot a
  | a :: tl => SampleNttLoopKeccakBase.scratchSlot a ∗ scratchListF tl

@[expose] def ptsTo128ListF : List (BitVec 64) → (Nat → BitVec 128) → Nat → AtomSep.SepProp
  | [], _, _ => AtomSep.emp
  | [a], f, i => AtomSep.ptsTo a .full (Arm64.leBytes128 (f i))
  | a :: tl, f, i => AtomSep.ptsTo a .full (Arm64.leBytes128 (f i)) ∗ ptsTo128ListF tl f (i + 1)

private theorem sepConj_exists_right_eq {α : Type} (P : AtomSep.SepProp) (Q : α → AtomSep.SepProp) :
    (P ∗ ∃ₛ x, Q x) = (∃ₛ x, P ∗ Q x) := by
  rw [AtomSep.sepConj_comm P, AtomSep.sepExists_sepConj_left Q P]
  congr 1; funext x; exact AtomSep.sepConj_comm (Q x) P

private theorem scratchListF_entails_exists : ∀ (addrs : List (BitVec 64)) (i : Nat),
    scratchListF addrs ⊢ ∃ₛ f : Nat → BitVec 128, ptsTo128ListF addrs f i
  | [], i => AtomSep.sepExists_intro (fun f => ptsTo128ListF [] f i) (fun _ => 0#128)
  | [a], i =>
    AtomSep.sepExists_elim fun v =>
      AtomSep.sepExists_intro (fun f => AtomSep.ptsTo a .full (Arm64.leBytes128 (f i))) (fun _ => v)
  | a :: b :: rest, i => by
    dsimp only [scratchListF]
    refine AtomSep.Entails.trans
      (AtomSep.sepConj_mono (AtomSep.Entails.refl _) (scratchListF_entails_exists (b :: rest) (i + 1))) ?_
    dsimp only [SampleNttLoopKeccakBase.scratchSlot]
    rw [AtomSep.sepExists_sepConj_left]
    refine AtomSep.sepExists_elim fun v => ?_
    rw [sepConj_exists_right_eq]
    refine AtomSep.sepExists_elim fun f => ?_
    refine AtomSep.Entails.trans ?_
      (AtomSep.sepExists_intro (fun g => ptsTo128ListF (a :: b :: rest) g i) (fun j => if j = i then v else f j))
    simp only [ptsTo128ListF, ↓reduceIte]
    have heq : ∀ (xs : List (BitVec 64)) (k : Nat), i < k →
        ptsTo128ListF xs f k = ptsTo128ListF xs (fun j => if j = i then v else f j) k := by
      intro xs; induction xs with
      | nil => intro _ _; rfl
      | cons x xs ih =>
        cases xs with
        | nil => intro k hk; simp [ptsTo128ListF, Nat.ne_of_gt hk]
        | cons y ys =>
          intro k hk; simp only [ptsTo128ListF, Nat.ne_of_gt hk, ↓reduceIte]
          rw [ih (k + 1) (by omega)]
    rw [← heq (b :: rest) (i + 1) (by omega)]
    exact AtomSep.Entails.refl _

theorem reaches_open_scratchListF {onExit : Arm64.Process.ProcessOutcome → Prop} {pc : BitVec 64}
    (addrs : List (BitVec 64)) {H R : AtomSep.SepProp} {post : BitVec 64 → AtomSep.SepProp}
    (h : ∀ f : Nat → BitVec 128, AtomSep.Reaches onExit pc (H ∗ ptsTo128ListF addrs f 0 ∗ R) post) :
    AtomSep.Reaches onExit pc (H ∗ scratchListF addrs ∗ R) post :=
  AtomSep.Reaches.mono_pre
    (AtomSep.Entails.trans
      (AtomSep.sepConj_mono (AtomSep.Entails.refl H)
        (AtomSep.Entails.trans (AtomSep.sepConj_mono (scratchListF_entails_exists addrs 0) (AtomSep.Entails.refl R))
          (by rw [AtomSep.sepExists_sepConj_left]; exact AtomSep.Entails.refl _)))
      (by rw [sepConj_exists_right_eq]; exact AtomSep.Entails.refl _))
    (AtomSep.Reaches.exists_left h)

inductive SEnv where
  | leaf (p : AtomSep.SepProp)
  | node (even odd : SEnv)

@[expose] noncomputable def SEnv.get : SEnv → Nat → AtomSep.SepProp :=
  @SEnv.rec (fun _ => Nat → AtomSep.SepProp)
    (fun p _ => p)
    (fun _ _ ihE ihO idx =>
      @Bool.rec (fun _ => AtomSep.SepProp)
        (ihO (Nat.div idx 2))
        (ihE (Nat.div idx 2))
        (Nat.beq (Nat.mod idx 2) 0))

inductive STree where
  | emp
  | leaf (idx : Nat)
  | node (l r : STree)

@[expose] noncomputable def STree.eval (env : Nat → AtomSep.SepProp) : STree → AtomSep.SepProp :=
  @STree.rec (fun _ => AtomSep.SepProp) AtomSep.emp env (fun _ _ ihl ihr => ihl ∗ ihr)

@[expose] noncomputable def STree.flatten : STree → List Nat → List Nat :=
  @STree.rec (fun _ => List Nat → List Nat)
    (fun acc => acc)
    (fun idx acc => idx :: acc)
    (fun _ _ ihl ihr acc => ihl (ihr acc))

private noncomputable def evalNatList (env : Nat → AtomSep.SepProp) : List Nat → AtomSep.SepProp
  | [] => AtomSep.emp
  | x :: xs => env x ∗ evalNatList env xs

private theorem STree.eval_flatten (env : Nat → AtomSep.SepProp) (t : STree) (acc : List Nat) :
    t.eval env ∗ evalNatList env acc = evalNatList env (t.flatten acc) := by
  induction t generalizing acc with
  | emp => exact AtomSep.emp_sepConj _
  | leaf idx => rfl
  | node l r ihl ihr =>
    change (l.eval env ∗ r.eval env) ∗ evalNatList env acc = evalNatList env (l.flatten (r.flatten acc))
    rw [AtomSep.sepConj_assoc, ihr, ihl]

private theorem STree.eval_eq_flatten_nil (env : Nat → AtomSep.SepProp) (t : STree) :
    t.eval env = evalNatList env (t.flatten []) := by
  rw [← AtomSep.sepConj_emp (t.eval env)]
  exact STree.eval_flatten env t []

@[expose] noncomputable def splitNatList : List Nat → List Nat × List Nat :=
  @List.rec Nat (fun _ => List Nat × List Nat) ([], [])
    (fun x _ ih => (x :: ih.2, ih.1))

private theorem evalNatList_split (env : Nat → AtomSep.SepProp) (xs : List Nat) :
    evalNatList env xs = evalNatList env (splitNatList xs).1 ∗ evalNatList env (splitNatList xs).2 := by
  induction xs with
  | nil => exact (AtomSep.sepConj_emp _).symm
  | cons x rest ih =>
    change env x ∗ evalNatList env rest = (env x ∗ evalNatList env (splitNatList rest).2) ∗ evalNatList env (splitNatList rest).1
    rw [ih, AtomSep.sepConj_assoc, AtomSep.sepConj_comm (evalNatList env (splitNatList rest).1)]

@[expose] noncomputable def mergeNatList (xs : List Nat) : List Nat → List Nat :=
  @List.rec Nat (fun _ => List Nat → List Nat) (fun ys => ys)
    (fun x xs' ihX =>
      @List.rec Nat (fun _ => List Nat) (x :: xs')
        (fun y ys' ihY =>
          @Bool.rec (fun _ => List Nat) (y :: ihY) (x :: ihX (y :: ys')) (Nat.ble x y)))
    xs

private theorem evalNatList_merge (env : Nat → AtomSep.SepProp) (xs ys : List Nat) :
    evalNatList env (mergeNatList xs ys) = evalNatList env xs ∗ evalNatList env ys := by
  induction xs generalizing ys with
  | nil => exact (AtomSep.emp_sepConj _).symm
  | cons x xs' ihX =>
    induction ys with
    | nil => exact (AtomSep.sepConj_emp _).symm
    | cons y ys' ihY =>
      change evalNatList env (@Bool.rec (fun _ => List Nat)
        (y :: mergeNatList (x :: xs') ys') (x :: mergeNatList xs' (y :: ys')) (Nat.ble x y)) = _
      cases Nat.ble x y
      · change env y ∗ evalNatList env (mergeNatList (x :: xs') ys') = _
        rw [ihY]
        change env y ∗ (evalNatList env (x :: xs') ∗ evalNatList env ys') =
          evalNatList env (x :: xs') ∗ (env y ∗ evalNatList env ys')
        rw [← AtomSep.sepConj_assoc, AtomSep.sepConj_comm (env y), AtomSep.sepConj_assoc]
      · change env x ∗ evalNatList env (mergeNatList xs' (y :: ys')) = _
        rw [ihX (y :: ys')]
        exact (AtomSep.sepConj_assoc _ _ _).symm

@[expose] noncomputable def msortNatList : Nat → List Nat → List Nat :=
  @Nat.rec (fun _ => List Nat → List Nat) (fun xs => xs)
    (fun _ ih xs =>
      @List.rec Nat (fun _ => List Nat) []
        (fun x tl _ =>
          @List.rec Nat (fun _ => List Nat) [x]
            (fun _ _ _ => let p := splitNatList xs; mergeNatList (ih p.1) (ih p.2)) tl) xs)

private theorem evalNatList_msort (env : Nat → AtomSep.SepProp) (fuel : Nat) (xs : List Nat) :
    evalNatList env (msortNatList fuel xs) = evalNatList env xs := by
  induction fuel generalizing xs with
  | zero => rfl
  | succ f ih =>
    cases xs with
    | nil => rfl
    | cons x tl =>
      cases tl with
      | nil => rfl
      | cons y rest =>
        change evalNatList env (mergeNatList (msortNatList f (splitNatList (x :: y :: rest)).1)
          (msortNatList f (splitNatList (x :: y :: rest)).2)) = _
        rw [evalNatList_merge, ih, ih, ← evalNatList_split]

@[expose] noncomputable def natListBeq : List Nat → List Nat → Bool :=
  @List.rec Nat (fun _ => List Nat → Bool)
    (fun ys => @List.rec Nat (fun _ => Bool) true (fun _ _ _ => false) ys)
    (fun x _ ih ys =>
      @List.rec Nat (fun _ => Bool) false
        (fun y ys' _ => @Bool.rec (fun _ => Bool) false (ih ys') (Nat.beq x y)) ys)

private theorem natListBeq_eq : ∀ (xs ys : List Nat), natListBeq xs ys = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    change @Bool.rec (fun _ => Bool) false (natListBeq xs ys) (Nat.beq x y) = true at h
    cases hx : Nat.beq x y
    · rw [hx] at h; cases h
    · rw [hx] at h
      exact congrArg₂ List.cons (Nat.eq_of_beq_eq_true hx) (natListBeq_eq xs ys h)

theorem STree.eq_of_msort (envE : SEnv) (t1 t2 : STree)
    (h : natListBeq (msortNatList 9 (t1.flatten [])) (msortNatList 9 (t2.flatten [])) = true) :
    t1.eval (SEnv.get envE) = t2.eval (SEnv.get envE) := by
  rw [STree.eval_eq_flatten_nil, STree.eval_eq_flatten_nil,
      ← evalNatList_msort (SEnv.get envE) 9 (t1.flatten []),
      ← evalNatList_msort (SEnv.get envE) 9 (t2.flatten []),
      natListBeq_eq _ _ h]

theorem mregs_simd_eq
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
     x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64)
    (pstate : Arm64.PState) (fpsr : BitVec 32) (simd : SimdRegs) :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
      x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr simd).simd = simd := rfl

theorem simd_mk_proj_all
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
     v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : BitVec 128) :
    let s := SimdRegs.mk v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
      v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31
    s.v0 = v0 ∧ s.v1 = v1 ∧ s.v2 = v2 ∧ s.v3 = v3 ∧ s.v4 = v4 ∧ s.v5 = v5 ∧ s.v6 = v6 ∧ s.v7 = v7 ∧
    s.v8 = v8 ∧ s.v9 = v9 ∧ s.v10 = v10 ∧ s.v11 = v11 ∧ s.v12 = v12 ∧ s.v13 = v13 ∧ s.v14 = v14 ∧ s.v15 = v15 ∧
    s.v16 = v16 ∧ s.v17 = v17 ∧ s.v18 = v18 ∧ s.v19 = v19 ∧ s.v20 = v20 ∧ s.v21 = v21 ∧ s.v22 = v22 ∧ s.v23 = v23 ∧
    s.v24 = v24 ∧ s.v25 = v25 ∧ s.v26 = v26 ∧ s.v27 = v27 ∧ s.v28 = v28 ∧ s.v29 = v29 ∧ s.v30 = v30 ∧ s.v31 = v31 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem eq_of_mregs_simd_proj {rb : MachineRegs} {s : SimdRegs}
    (f : SimdRegs → BitVec 128) {v : BitVec 128}
    (hs : rb.simd = s) (hp : f s = v) : v = f rb.simd := (hs ▸ hp).symm

section DecapsSpongeMeta
open Lean Meta Elab Tactic

private meta def findLeafIdxDecaps? (acc : Array Expr) (ec : Expr) : MetaM (Option Nat) := do
  if let some idx := acc.idxOf? ec then return some idx
  for i in [:acc.size] do
    if ec.getAppFn == acc[i]!.getAppFn && (← withReducible (isDefEq ec acc[i]!)) then
      return some i
  return none

private meta partial def collectDistinctLeavesDecaps (e : Expr) (acc : Array Expr) : MetaM (Array Expr) := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    let acc1 ← collectDistinctLeavesDecaps (ec.getArg! 0) acc
    collectDistinctLeavesDecaps (ec.getArg! 1) acc1
  else if ec.isConstOf ``AtomSep.emp then return acc
  else if (← findLeafIdxDecaps? acc ec).isSome then return acc
  else return acc.push ec

private meta partial def buildSEnvExpr (xs : Array Expr) : Expr :=
  if _ : xs.size ≤ 1 then
    let p := if h : 0 < xs.size then xs[0] else mkConst ``AtomSep.emp
    mkApp (mkConst ``SEnv.leaf) p
  else Id.run do
    let mut evens : Array Expr := #[]
    let mut odds : Array Expr := #[]
    for i in [:xs.size] do
      if i % 2 == 0 then evens := evens.push xs[i]! else odds := odds.push xs[i]!
    return mkApp2 (mkConst ``SEnv.node) (buildSEnvExpr evens) (buildSEnvExpr odds)

private meta partial def buildSTreeExpr (e : Expr) (leaves : Array Expr) : MetaM Expr := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    return mkApp2 (mkConst ``STree.node)
      (← buildSTreeExpr (ec.getArg! 0) leaves)
      (← buildSTreeExpr (ec.getArg! 1) leaves)
  else if ec.isConstOf ``AtomSep.emp then return mkConst ``STree.emp
  else match ← findLeafIdxDecaps? leaves ec with
    | some idx => return mkApp (mkConst ``STree.leaf) (mkNatLit idx)
    | none => throwError "buildSTreeExpr: leaf not found {ec}"

private meta def provePermAbstract (lhs rhs : Expr) : MetaM Expr := do
  let leaves1 ← collectDistinctLeavesDecaps lhs #[]
  let leaves ← collectDistinctLeavesDecaps rhs leaves1
  let envE := buildSEnvExpr leaves
  let t1 ← buildSTreeExpr lhs leaves
  let t2 ← buildSTreeExpr rhs leaves
  let hEq := mkApp4 (mkConst ``STree.eq_of_msort) envE t1 t2
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
  return mkApp3 (mkConst ``AtomSep.Entails.of_eq) lhs rhs hEq

private meta partial def findRegsOwnDecaps? (e : Expr) : Option Expr :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    (findRegsOwnDecaps? (ec.getArg! 0)).orElse fun _ => findRegsOwnDecaps? (ec.getArg! 1)
  else if ec.isAppOfArity ``AtomSep.regsOwn 1 then some (ec.getArg! 0) else none

private meta def parsePtsTo128Decaps? (e : Expr) : Option (Expr × Expr) :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.ptsTo 3 && (ec.getArg! 1).cleanupAnnotations.isConstOf ``AtomSep.Dfrac.full &&
     (ec.getArg! 2).cleanupAnnotations.isAppOfArity ``Arm64.leBytes128 1 then
    some (ec.getArg! 0, (ec.getArg! 2).cleanupAnnotations.getArg! 0)
  else none

private meta partial def rewriteTreeDecaps (sp e rbTarget : Expr)
    (scratchOffs : Array (Nat × Expr)) (laneOffs : Array (Nat × Expr × Expr)) :
    MetaM (Expr × Expr × Array MVarId) := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    let p := ec.getArg! 0; let q := ec.getArg! 1
    let (p', hp, gs1) ← rewriteTreeDecaps sp p rbTarget scratchOffs laneOffs
    let (q', hq, gs2) ← rewriteTreeDecaps sp q rbTarget scratchOffs laneOffs
    return (mkApp2 (mkConst ``AtomSep.sepConj) p' q',
      mkAppN (mkConst ``AtomSep.sepConj_mono) #[p, p', q, q', hp, hq], gs1 ++ gs2)
  else if ec.isAppOfArity ``AtomSep.regsOwn 1 then
    let rbAct := ec.getArg! 0; let rbActC := rbAct.cleanupAnnotations
    let rbTgtUnf := ((← unfoldDefinition? rbTarget).getD rbTarget).headBeta.cleanupAnnotations
    if rbActC.isAppOfArity ``AtomSep.MachineRegs.mk 35 && rbTgtUnf.isAppOfArity ``AtomSep.MachineRegs.mk 35 then
      let sAct := (rbActC.getArg! 34).cleanupAnnotations; let sTgt := (rbTgtUnf.getArg! 34).cleanupAnnotations
      if sAct.isAppOfArity ``AtomSep.SimdRegs.mk 32 && sTgt.isAppOfArity ``AtomSep.SimdRegs.mk 32 then
        let simdProjNames : Array Name := #[
          ``AtomSep.SimdRegs.v0, ``AtomSep.SimdRegs.v1, ``AtomSep.SimdRegs.v2, ``AtomSep.SimdRegs.v3,
          ``AtomSep.SimdRegs.v4, ``AtomSep.SimdRegs.v5, ``AtomSep.SimdRegs.v6, ``AtomSep.SimdRegs.v7,
          ``AtomSep.SimdRegs.v8, ``AtomSep.SimdRegs.v9, ``AtomSep.SimdRegs.v10, ``AtomSep.SimdRegs.v11,
          ``AtomSep.SimdRegs.v12, ``AtomSep.SimdRegs.v13, ``AtomSep.SimdRegs.v14, ``AtomSep.SimdRegs.v15,
          ``AtomSep.SimdRegs.v16, ``AtomSep.SimdRegs.v17, ``AtomSep.SimdRegs.v18, ``AtomSep.SimdRegs.v19,
          ``AtomSep.SimdRegs.v20, ``AtomSep.SimdRegs.v21, ``AtomSep.SimdRegs.v22, ``AtomSep.SimdRegs.v23,
          ``AtomSep.SimdRegs.v24, ``AtomSep.SimdRegs.v25, ``AtomSep.SimdRegs.v26, ``AtomSep.SimdRegs.v27,
          ``AtomSep.SimdRegs.v28, ``AtomSep.SimdRegs.v29, ``AtomSep.SimdRegs.v30, ``AtomSep.SimdRegs.v31
        ]
        let asArgs := sAct.getAppArgs; let bsArgs := sTgt.getAppArgs
        let mut hSimdAct? : Option Expr := none
        let mut projAll? : Option Expr := none
        let mut hPrfs : Array Expr := #[]; let mut sGoals : Array MVarId := #[]
        for k in [:32] do
          let ak := asArgs[k]!.cleanupAnnotations
          let bk := bsArgs[k]!.cleanupAnnotations
          if ak == bk then
            hPrfs := hPrfs.push (← mkEqRefl asArgs[k]!)
          else
            let mut handled := false
            if bk.isApp && bk.getAppNumArgs == 1 then
              let fProj := bk.getAppFn
              let inner := (bk.getArg! 0).cleanupAnnotations
              if fProj.constName? == some simdProjNames[k]! &&
                 inner.isAppOfArity ``AtomSep.MachineRegs.simd 1 &&
                 (inner.getArg! 0).cleanupAnnotations == rbActC then
                let hs := match hSimdAct? with
                  | some e => e
                  | none => mkAppN (mkConst ``mregs_simd_eq) rbActC.getAppArgs
                hSimdAct? := some hs
                let pAll := match projAll? with
                  | some e => e
                  | none => mkAppN (mkConst ``simd_mk_proj_all) asArgs
                projAll? := some pAll
                let mut pk := pAll
                for _ in [:k] do pk := Expr.proj ``And 1 pk
                if k < 31 then pk := Expr.proj ``And 0 pk
                let hk := mkAppN (mkConst ``eq_of_mregs_simd_proj) #[rbAct, sAct, fProj, asArgs[k]!, hs, pk]
                hPrfs := hPrfs.push hk
                handled := true
            if !handled then
              if (← withReducible (isDefEq asArgs[k]! bsArgs[k]!)) then
                hPrfs := hPrfs.push (← mkEqRefl asArgs[k]!)
              else
                let mSimd ← mkFreshExprSyntheticOpaqueMVar (← mkEq asArgs[k]! bsArgs[k]!)
                hPrfs := hPrfs.push mSimd; sGoals := sGoals.push mSimd.mvarId!
        let mut abArgs : Array Expr := #[]
        for k in [:32] do abArgs := (abArgs.push asArgs[k]!).push bsArgs[k]!
        let hFullEq := mkAppN (mkConst ``regs_eq_of_simd)
          #[rbAct, rbTarget, ← mkEqRefl rbTarget, mkAppN (mkConst ``simd_ext_eq) (abArgs ++ hPrfs)]
        return (mkApp (mkConst ``AtomSep.regsOwn) rbTarget,
          mkAppN (mkConst ``regsOwn_entails_of_eq) #[rbAct, rbTarget, hFullEq], sGoals)
    let mEq ← mkFreshExprSyntheticOpaqueMVar (← mkEq rbAct rbTarget)
    return (mkApp (mkConst ``AtomSep.regsOwn) rbTarget,
      mkAppN (mkConst ``regsOwn_entails_of_eq) #[rbAct, rbTarget, mEq], #[mEq.mvarId!])
  else if let some (addr, actVal) := parsePtsTo128Decaps? ec then
    if let some offNat ← parseSpAddOffExt? sp addr then
      for (sOff, sAddr) in scratchOffs do
        if offNat == sOff then
          return (mkApp (mkConst ``SampleNttLoopKeccakBase.scratchSlot) sAddr,
            mkAppN (mkConst ``ptsTo_addr_to_scratch) #[addr, sAddr, actVal, ← mkEqRefl sAddr], #[])
      for (lOff, lAddr, tgtVal) in laneOffs do
        if offNat == lOff then
          let ha ← mkEqRefl lAddr
          let outE := mkApp3 (mkConst ``AtomSep.ptsTo) lAddr (mkConst ``AtomSep.Dfrac.full) (mkApp (mkConst ``Arm64.leBytes128) tgtVal)
          if actVal == tgtVal then
            return (outE, mkAppN (mkConst ``ptsTo_addr_val_eq) #[addr, lAddr, actVal, tgtVal, ha, ← mkEqRefl tgtVal], #[])
          else
            let mEq ← mkFreshExprSyntheticOpaqueMVar (← mkEq actVal tgtVal)
            return (outE, mkAppN (mkConst ``ptsTo_addr_val_eq) #[addr, lAddr, actVal, tgtVal, ha, mEq], #[mEq.mvarId!])
    return (e, mkApp (mkConst ``AtomSep.Entails.refl) e, #[])
  else return (e, mkApp (mkConst ``AtomSep.Entails.refl) e, #[])

private meta def fastPermEntails (lhs rhs : Expr) : MetaM Expr :=
  provePermAbstract lhs rhs

private meta partial def splitStpsInTreeDecaps (sp : Expr) (e : Expr) : MetaM (Expr × Expr) := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    let p := ec.getArg! 0; let q := ec.getArg! 1
    let (p', hp) ← splitStpsInTreeDecaps sp p
    let (q', hq) ← splitStpsInTreeDecaps sp q
    return (mkApp2 (mkConst ``AtomSep.sepConj) p' q',
      mkAppN (mkConst ``AtomSep.sepConj_mono) #[p, p', q, q', hp, hq])
  else if ec.isAppOfArity ``AtomSep.ptsTo 3 then
    let addr := ec.getArg! 0
    let dq := (ec.getArg! 1).cleanupAnnotations
    let bs := (ec.getArg! 2).cleanupAnnotations
    if dq.isConstOf ``AtomSep.Dfrac.full && bs.isAppOfArity ``HAppend.hAppend 6 then
      let l1 := (bs.getArg! 4).cleanupAnnotations
      let l2 := (bs.getArg! 5).cleanupAnnotations
      if l1.isAppOfArity ``Arm64.leBytes128 1 && l2.isAppOfArity ``Arm64.leBytes128 1 then
        if let some offNat ← parseSpAddOffExt? sp addr then
          let a := l1.getArg! 0; let b := l2.getArg! 0
          let offE := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit offNat)
          let off16E := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit (offNat + 16))
          let addr16 ← mkAdd sp off16E
          let c16 := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 16)
          let hoffPrf := mkAppN (mkConst ``BitVec.add_assoc) #[mkNatLit 64, sp, offE, c16]
          let p1 := mkApp3 (mkConst ``AtomSep.ptsTo) addr dq l1
          let p2 := mkApp3 (mkConst ``AtomSep.ptsTo) addr16 dq l2
          return (mkApp2 (mkConst ``AtomSep.sepConj) p1 p2,
            mkAppN (mkConst ``Encaps1SampleBase.split_stp128) #[sp, offE, off16E, a, b, hoffPrf])
    return (e, mkApp (mkConst ``AtomSep.Entails.refl) e)
  else
    return (e, mkApp (mkConst ``AtomSep.Entails.refl) e)

private meta def mkAddrListExprDecaps (addrs : Array Expr) : Expr :=
  let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
  addrs.foldr (fun a acc => mkApp3 (mkConst ``List.cons [Level.zero]) bv64 a acc)
    (mkApp (mkConst ``List.nil [Level.zero]) bv64)

private meta def mkScratchListChainDecaps (addrs : Array Expr) : Expr :=
  mkSepChainI (addrs.map fun a => mkApp (mkConst ``SampleNttLoopKeccakBase.scratchSlot) a)

private meta def mkPtsTo128ChainDecaps (addrs : Array Expr) (fVar : Expr) : Expr :=
  Id.run do
    let mut xs : Array Expr := #[]
    for i in [:addrs.size] do
      xs := xs.push (mkApp3 (mkConst ``AtomSep.ptsTo) addrs[i]! (mkConst ``AtomSep.Dfrac.full)
        (mkApp (mkConst ``Arm64.leBytes128) (mkApp fVar (mkNatLit i))))
    return mkSepChainI xs

private meta def runSpongeOpenScratchesFast : TacticM Unit := withMainContext do
  let g ← getMainGoal
  g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1
    let pre := tgt.getArg! 2; let post := tgt.getArg! 3
    let atoms := collectAtomsI pre
    let mut scratchAddrs : Array Expr := #[]
    let mut otherAtoms : Array Expr := #[]
    for a in atoms do
      if a.isAppOfArity ``SampleNttLoopKeccakBase.scratchSlot 1 then
        scratchAddrs := scratchAddrs.push (a.getArg! 0)
      else
        otherAtoms := otherAtoms.push a
    if scratchAddrs.isEmpty then return
    let headAtom := otherAtoms[0]!
    let restChain := mkSepChainI (otherAtoms.extract 1 otherAtoms.size)
    let scratchChain := mkScratchListChainDecaps scratchAddrs
    let listExpr := mkAddrListExprDecaps scratchAddrs
    let targetDef := mkApp2 (mkConst ``AtomSep.sepConj) headAtom
      (mkApp2 (mkConst ``AtomSep.sepConj) (mkApp (mkConst ``scratchListF) listExpr) restChain)
    let targetExp := mkApp2 (mkConst ``AtomSep.sepConj) headAtom
      (mkApp2 (mkConst ``AtomSep.sepConj) scratchChain restChain)
    let hPerm ← provePermAbstract pre targetExp
    let fTy ← mkArrow (mkConst ``Nat) (mkApp (mkConst ``BitVec) (mkNatLit 128))
    let subTy ← withLocalDeclD `sf fTy fun fVar => do
      let opened := mkApp2 (mkConst ``AtomSep.sepConj) headAtom
        (mkApp2 (mkConst ``AtomSep.sepConj) (mkPtsTo128ChainDecaps scratchAddrs fVar) restChain)
      mkForallFVars #[fVar] (mkApp4 (mkConst ``AtomSep.Reaches) onExit pc opened post)
    let mSub ← mkFreshExprSyntheticOpaqueMVar subTy
    let hOpen := mkAppN (mkConst ``reaches_open_scratchListF) #[onExit, pc, listExpr, headAtom, restChain, post, mSub]
    g.assign (mkAppN (mkConst ``AtomSep.Reaches.mono_pre) #[onExit, pc, pre, targetDef, post, hPerm, hOpen])
    let (_, gNext) ← mSub.mvarId!.intro1P
    replaceMainGoal [gNext]

private meta def runSpongeSplitStpsFast (spStx : Term) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  g.withContext do
    let sp ← elabTerm spStx (some (mkApp (mkConst ``BitVec) (mkNatLit 64)))
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1
    let pre := tgt.getArg! 2; let post := tgt.getArg! 3
    let atoms := collectAtomsI pre
    let mut stpAtoms : Array Expr := #[]
    let mut otherAtoms : Array Expr := #[]
    for a in atoms do
      let mut isStp := false
      if a.isAppOfArity ``AtomSep.ptsTo 3 then
        let dq := (a.getArg! 1).cleanupAnnotations
        let bs := (a.getArg! 2).cleanupAnnotations
        if dq.isConstOf ``AtomSep.Dfrac.full && bs.isAppOfArity ``HAppend.hAppend 6 then
          let l1 := (bs.getArg! 4).cleanupAnnotations
          let l2 := (bs.getArg! 5).cleanupAnnotations
          if l1.isAppOfArity ``Arm64.leBytes128 1 && l2.isAppOfArity ``Arm64.leBytes128 1 then
            if (← parseSpAddOffExt? sp (a.getArg! 0)).isSome then isStp := true
      if isStp then stpAtoms := stpAtoms.push a else otherAtoms := otherAtoms.push a
    if stpAtoms.isEmpty then return
    let stpChain := mkSepChainI stpAtoms
    let otherChain := mkSepChainI otherAtoms
    let mid := mkApp2 (mkConst ``AtomSep.sepConj) stpChain otherChain
    let hPerm ← provePermAbstract pre mid
    let (stpSplit, hSplit) ← splitStpsInTreeDecaps sp stpChain
    let pre' := mkApp2 (mkConst ``AtomSep.sepConj) stpSplit otherChain
    let hMono := mkAppN (mkConst ``AtomSep.sepConj_mono_left) #[stpChain, stpSplit, otherChain, hSplit]
    let hFull := mkAppN (mkConst ``AtomSep.Entails.trans) #[pre, mid, pre', hPerm, hMono]
    let mCont ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``AtomSep.Reaches) onExit pc pre' post)
    g.assign (mkAppN (mkConst ``AtomSep.Reaches.mono_pre) #[onExit, pc, pre, pre', post, hFull, mCont])
    replaceMainGoal [mCont.mvarId!]

private meta partial def expandStackSpongeLocal (stackName : Name) (e : Expr) : MetaM Expr := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    return mkApp2 (mkConst ``AtomSep.sepConj)
      (← expandStackSpongeLocal stackName (ec.getArg! 0))
      (← expandStackSpongeLocal stackName (ec.getArg! 1))
  else if ec.getAppFn.isConstOf stackName then
    return (← unfoldDefinition? ec).getD ec
  else return ec

private meta def parseSpAddOffSimple? (sp addr : Expr) : MetaM (Option Nat) := do
  let c := addr.cleanupAnnotations
  if c.isAppOfArity ``HAdd.hAdd 6 then
    if c.getArg! 4 == sp then
      let o := (c.getArg! 5).cleanupAnnotations
      if o.isAppOfArity ``OfNat.ofNat 3 then return (o.getArg! 1).rawNatLit?
      if o.isAppOfArity ``BitVec.ofNat 2 then return (o.getArg! 1).rawNatLit?
  return none

private meta def runFastSpongeFocusOffs (spStx : Term) (offsStx : Array (TSyntax `num)) : TacticM Unit :=
  withMainContext do
    let g ← getMainGoal
    g.withContext do
      let sp ← elabTerm spStx (some (mkApp (mkConst ``BitVec) (mkNatLit 64)))
      let keepOffs : Array Nat := offsStx.map (·.getNat)
      let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
      let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1
      let preActual := tgt.getArg! 2; let post := tgt.getArg! 3
      let mut keepAtoms : Array Expr := #[]; let mut frameAtoms : Array Expr := #[]
      for a in collectAtomsI preActual do
        let ac := a.cleanupAnnotations
        let keep ←
          if (ac.isAppOfArity ``CodeAtomLoaded 2 &&
              !(ac.getArg! 0).cleanupAnnotations.isConstOf ``decapsulateNeonAtom) ||
             ac.isAppOfArity ``AtomSep.regsOwn 1 then pure true
          else if ac.isAppOfArity ``AtomSep.ptsTo 3 || ac.isAppOfArity ``AtomSep.ptsToUninit 2 then
            match ← parseSpAddOffSimple? sp (ac.getArg! 0) with
            | some offN => pure (keepOffs.contains offN)
            | none => pure true
          else pure false
        if keep then keepAtoms := keepAtoms.push a else frameAtoms := frameAtoms.push a
      let rChain := mkSepChainI frameAtoms
      let targetPre := mkSepChainI (keepAtoms.push rChain)
      let hPerm ← provePermAbstract preActual targetPre
      let subTy ← withLocalDeclD `R_bg (mkConst ``AtomSep.SepProp) fun rVar => do
        withLocalDeclD `hR_bg (← mkEq rVar rChain) fun hEqVar =>
          mkForallFVars #[rVar, hEqVar] (mkApp4 (mkConst ``AtomSep.Reaches) onExit pc (mkSepChainI (keepAtoms.push rVar)) post)
      let mSub ← mkFreshExprSyntheticOpaqueMVar subTy
      g.assign (mkAppN (mkConst ``AtomSep.Reaches.mono_pre)
        #[onExit, pc, preActual, targetPre, post, hPerm, mkApp2 mSub rChain (← mkEqRefl rChain)])
      replaceMainGoal [mSub.mvarId!]

private meta def runFastSpongeMatchExit (spStx : Term) (stackId : Ident) (targetFnStx : Term) : TacticM Unit :=
  withMainContext do
    let g ← getMainGoal
    g.withContext do
      let sp ← elabTerm spStx (some (mkApp (mkConst ``BitVec) (mkNatLit 64)))
      let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
      let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1
      let preActual := tgt.getArg! 2; let post := tgt.getArg! 3
      let some rbAct := findRegsOwnDecaps? preActual | throwError "fast_sponge_match_exit: no regsOwn"
      let fnTy ← mkArrow (mkConst ``AtomSep.MachineRegs) (mkConst ``AtomSep.SepProp)
      let targetFn ← elabTermEnsuringType targetFnStx (some fnTy)
      let targetPre := (mkApp targetFn rbAct).headBeta
      let stackName ← resolveGlobalConstNoOverload stackId
      let targetUnf ← expandStackSpongeLocal stackName targetPre
      let some rbTarget := findRegsOwnDecaps? targetUnf | throwError "fast_sponge_match_exit: no target regsOwn"
      let tgtAtoms := collectAtomsI targetUnf
      let mut scratchOffs : Array (Nat × Expr) := #[]; let mut laneOffs : Array (Nat × Expr × Expr) := #[]
      for a in tgtAtoms do
        if a.isAppOfArity ``SampleNttLoopKeccakBase.scratchSlot 1 then
          let sa := a.getArg! 0
          let some offN ← parseSpAddOffExt? sp sa | throwError m!"bad scratch addr {sa}"
          scratchOffs := scratchOffs.push (offN, sa)
        else if let some (la, tv) := parsePtsTo128Decaps? a then
          if let some offN ← parseSpAddOffExt? sp la then
            laneOffs := laneOffs.push (offN, la, tv)
      let mut touchedAtoms : Array Expr := #[]
      let mut untouchedAtoms : Array Expr := #[]
      for a in collectAtomsI preActual do
        let mut isTouched := false
        if a.isAppOfArity ``AtomSep.regsOwn 1 then
          isTouched := true
        else if let some (addr, actVal) := parsePtsTo128Decaps? a then
          if let some offN ← parseSpAddOffExt? sp addr then
            if scratchOffs.any (·.1 == offN) ||
               laneOffs.any (fun (o, lAddr, tv) => o == offN && !(addr == lAddr && actVal == tv)) then
              isTouched := true
        if isTouched then touchedAtoms := touchedAtoms.push a
        else untouchedAtoms := untouchedAtoms.push a
      let touchedChain := mkSepChainI touchedAtoms
      let untouchedChain := mkSepChainI untouchedAtoms
      let mid1 := mkApp2 (mkConst ``AtomSep.sepConj) touchedChain untouchedChain
      let hSplit ← provePermAbstract preActual mid1
      let (touchedNorm, hNormT, eqGoals) ← rewriteTreeDecaps sp touchedChain rbTarget scratchOffs laneOffs
      let mid2 := mkApp2 (mkConst ``AtomSep.sepConj) touchedNorm untouchedChain
      let hNorm := mkAppN (mkConst ``AtomSep.sepConj_mono_left) #[touchedChain, touchedNorm, untouchedChain, hNormT]
      let hPerm ← provePermAbstract mid2 targetUnf
      let hFull := mkAppN (mkConst ``AtomSep.Entails.trans)
        #[preActual, mid1, targetPre, hSplit,
          mkAppN (mkConst ``AtomSep.Entails.trans) #[mid1, mid2, targetPre, hNorm, hPerm]]
      let mCont ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``AtomSep.Reaches) onExit pc targetPre post)
      g.assign (mkAppN (mkConst ``AtomSep.Reaches.mono_pre) #[onExit, pc, preActual, targetPre, post, hFull, mCont])
      replaceMainGoal (mCont.mvarId! :: eqGoals.toList)

elab "decaps_sponge_step_loop" ppSpace loopId:ident ppSpace regsId:ident ppSpace stackId:ident
    ppSpace plStx:term:max ppSpace spStx:term:max ppSpace s0Stx:term:max ppSpace s1Stx:term:max ppSpace hspStx:term:max : tactic =>
  withMainContext do
    let g ← getMainGoal
    g.withContext do
      let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
      let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1; let preActual := tgt.getArg! 2; let post := tgt.getArg! 3
      let some rbAct := findRegsOwnDecaps? preActual | throwError "decaps_sponge_step_loop: no regsOwn"
      let pl ← elabTerm plStx (some (mkConst ``LinkPlacement))
      let sp ← elabTerm spStx (some (mkApp (mkConst ``BitVec) (mkNatLit 64)))
      let s0 ← elabTerm s0Stx (some (mkConst ``KeccakState)); let s1 ← elabTerm s1Stx (some (mkConst ``KeccakState))
      let hsp ← elabTerm hspStx none
      let regsName ← resolveGlobalConstNoOverload regsId; let stackName ← resolveGlobalConstNoOverload stackId
      let loopName ← resolveGlobalConstNoOverload loopId
      let rcAddr := mkApp2 (mkConst ``LinkPlacement.atomAddr) pl (mkApp (mkConst ``AtomSep.ObjLink.ObjDataAtom.id) (mkConst ``keccakRcAtom))
      let rbTarget := mkAppN (mkConst regsName) #[rbAct, rbAct, sp, rcAddr, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 0), s0, s1]
      let stackExpr := mkApp3 (mkConst stackName) sp s0 s1
      let stackUnf := (← unfoldDefinition? stackExpr).getD stackExpr
      let stackAtoms := collectAtomsI stackUnf
      let mut scratchOffs : Array (Nat × Expr) := #[]; let mut laneOffs : Array (Nat × Expr × Expr) := #[]
      for a in stackAtoms do
        if a.isAppOfArity ``SampleNttLoopKeccakBase.scratchSlot 1 then
          let some offN ← parseSpAddOffExt? sp (a.getArg! 0) | throwError m!"bad scratch {a}"
          scratchOffs := scratchOffs.push (offN, a.getArg! 0)
        else if let some (la, tv) := parsePtsTo128Decaps? a then
          let some offN ← parseSpAddOffExt? sp la | throwError m!"bad lane {la}"
          laneOffs := laneOffs.push (offN, la, tv)
      let calDec := mkApp2 (mkConst ``CodeAtomLoaded) (mkConst ``decapsulateNeonAtom) pl
      let roRc := mkApp2 (mkConst ``RODataAtomLoaded) (mkConst ``keccakRcAtom) pl
      let regsTargetAtom := mkApp (mkConst ``AtomSep.regsOwn) rbTarget
      let keepCandidates := #[calDec, roRc] ++ stackAtoms
      let mut usedKeep : Array Bool := Array.replicate keepCandidates.size false
      let mut touchedAtoms : Array Expr := #[]
      let mut keepMidAtoms : Array Expr := #[]
      let mut restAtoms : Array Expr := #[]
      for a in collectAtomsI preActual do
        let mut isTouched := false
        if a.isAppOfArity ``AtomSep.regsOwn 1 then
          isTouched := true
        else if let some (addr, _) := parsePtsTo128Decaps? a then
          if let some offN ← parseSpAddOffExt? sp addr then
            if scratchOffs.any (·.1 == offN) || laneOffs.any (·.1 == offN) then
              isTouched := true
        if isTouched then
          touchedAtoms := touchedAtoms.push a
        else
          let mut matched := false
          for ki in [:keepCandidates.size] do
            if !usedKeep[ki]! && (a == keepCandidates[ki]! ||
                (a.getAppFn == keepCandidates[ki]!.getAppFn && (← withReducible (isDefEq a keepCandidates[ki]!)))) then
              usedKeep := usedKeep.set! ki true
              matched := true
              break
          if matched then keepMidAtoms := keepMidAtoms.push a
          else restAtoms := restAtoms.push a
      let touchedChain := mkSepChainI touchedAtoms
      let keepMidChain := mkSepChainI keepMidAtoms
      let rChain := mkSepChainI restAtoms
      let frontAct := mkApp2 (mkConst ``AtomSep.sepConj) touchedChain keepMidChain
      let mid1 := mkApp2 (mkConst ``AtomSep.sepConj) frontAct rChain
      let hSplit ← provePermAbstract preActual mid1
      let (touchedNorm, hNormT, eqGoals) ← rewriteTreeDecaps sp touchedChain rbTarget scratchOffs laneOffs
      let frontNorm := mkApp2 (mkConst ``AtomSep.sepConj) touchedNorm keepMidChain
      let hNormF := mkAppN (mkConst ``AtomSep.sepConj_mono_left) #[touchedChain, touchedNorm, keepMidChain, hNormT]
      let targetFrontUnf := mkSepChainI #[calDec, roRc, regsTargetAtom, stackUnf]
      let hPermF ← provePermAbstract frontNorm targetFrontUnf
      let targetFrontDef := mkSepChainI #[calDec, roRc, regsTargetAtom, stackExpr]
      let hFront := mkAppN (mkConst ``AtomSep.Entails.trans) #[frontAct, frontNorm, targetFrontDef, hNormF, hPermF]
      let mid2 := mkApp2 (mkConst ``AtomSep.sepConj) targetFrontDef rChain
      let hStep := mkAppN (mkConst ``AtomSep.sepConj_mono_left) #[frontAct, targetFrontDef, rChain, hFront]
      let targetPre := mkSepChainI #[calDec, roRc, regsTargetAtom, stackExpr, rChain]
      let hAssoc := mkAppN (mkConst ``assoc4_r) #[calDec, roRc, regsTargetAtom, stackExpr, rChain]
      let hFull := mkAppN (mkConst ``AtomSep.Entails.trans)
        #[preActual, mid1, targetPre, hSplit,
          mkAppN (mkConst ``AtomSep.Entails.trans) #[mid1, mid2, targetPre, hStep, hAssoc]]
      let pPartial := mkAppN (mkConst loopName) #[onExit, pl, rbAct, rbAct, sp, s0, s1, rChain, post, hsp]
      let .forallE _ hNextTy _ _ ← inferType pPartial | throwError "decaps_sponge_step_loop: expected hNext"
      let mNext ← mkFreshExprSyntheticOpaqueMVar hNextTy
      g.assign (mkAppN (mkConst ``AtomSep.Reaches.mono_pre) #[onExit, pc, preActual, targetPre, post, hFull, mkApp pPartial mNext])
      replaceMainGoal (mNext.mvarId! :: eqGoals.toList)

elab "decaps_with_sub" ppSpace hCalStx:term:max : tactic => withMainContext do
  let g ← getMainGoal
  g.withContext do
    let hCal ← elabTerm hCalStx none; let calTy ← whnf (← inferType hCal)
    let ctxExpr := calTy.getArg! 0; let subLoaded := calTy.getArg! 1
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1; let preActual := tgt.getArg! 2; let post := tgt.getArg! 3
    let mut ctxAtom? : Option Expr := none; let mut others : Array Expr := #[]
    for a in collectAtomsI preActual do
      if ctxAtom?.isNone && a.cleanupAnnotations.isAppOfArity ``Decaps768LoadedCtx 1 then ctxAtom? := some a; continue
      others := others.push a
    let some cAtom := ctxAtom? | throwError "decaps_with_sub: missing Decaps768LoadedCtx"
    let restChain := mkSepChainI others; let pulled := mkApp2 (mkConst ``AtomSep.sepConj) cAtom restChain
    let hPerm ← provePermAbstract preActual pulled; let dupPair := mkApp2 (mkConst ``AtomSep.sepConj) cAtom subLoaded
    let hDup ← mkAppM ``dup_decaps_ctx #[hCal]; let midPre := mkApp2 (mkConst ``AtomSep.sepConj) dupPair restChain
    let hMono := mkAppN (mkConst ``AtomSep.sepConj_mono_left) #[ctxExpr, dupPair, restChain, hDup]
    let hFull := mkAppN (mkConst ``AtomSep.Entails.trans) #[preActual, pulled, midPre, hPerm, hMono]
    let mCont ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``AtomSep.Reaches) onExit pc midPre post)
    g.assign (mkAppN (mkConst ``AtomSep.Reaches.mono_pre) #[onExit, pc, preActual, midPre, post, hFull, mCont])
    replaceMainGoal [mCont.mvarId!]

private theorem fast_word32_eq {xs : List (BitVec 8)} {off : Nat} {w : BitVec 32}
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes off xs) = w) :
    AsmCore.word32OfBytesLE xs off = w := by
  rw [← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]; exact h

private theorem fast_len_eq {xs : List (BitVec 8)} {n : Nat}
    (h : AtomSep.Process.fastLenBytes xs = n) :
    xs.length = n := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; exact h

private theorem shift8_or_eq_add_sp2 (a b : Nat) (hb : b < 256) :
    a <<< 8 ||| b = a * 256 + b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, show a * 256 + b = 2 ^ 8 * a + b by omega,
      Nat.testBit_two_pow_mul_add a (show b < 2 ^ 8 by omega) i]
  by_cases hi : i < 8
  · simp [hi, show ¬(i ≥ 8) by omega]
  · have hb0 : b.testBit i = false := Nat.testBit_lt_two_pow (by
      have hpow : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega); omega)
    simp [hi, show i ≥ 8 by omega, hb0]

private theorem fastWordEq_sp2 (b0 b1 b2 b3 : BitVec 8) (w : BitVec 32) :
    Nat.beq
      (Nat.add b0.toFin.val (Nat.mul 256 (Nat.add b1.toFin.val
        (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val))))))
      w.toFin.val = ((b3 ++ b2 ++ b1 ++ b0) == w) := by
  have hval : (b3 ++ b2 ++ b1 ++ b0).toNat =
      b0.toFin.val + 256 * (b1.toFin.val + 256 * (b2.toFin.val + 256 * b3.toFin.val)) := by
    simp only [BitVec.toNat_append]
    rw [shift8_or_eq_add_sp2 _ _ b2.isLt, shift8_or_eq_add_sp2 _ _ b1.isLt, shift8_or_eq_add_sp2 _ _ b0.isLt]
    change _ = b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)); omega
  change Nat.beq _ w.toNat = ((b3 ++ b2 ++ b1 ++ b0) == w)
  have hbeq : ((b3 ++ b2 ++ b1 ++ b0) == w) = Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat := by
    cases h : ((b3 ++ b2 ++ b1 ++ b0) == w)
    · symm; cases hb : Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat
      · rfl
      · have heq := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true hb); subst heq; simp at h
    · symm; rw [beq_iff_eq] at h; subst h; exact Nat.beq_refl _
  rw [hbeq, hval]; rfl

private inductive FastBytePhaseSp where
  | s0 | s1 (b0 : Nat) | s2 (b0 b1 : Nat) | s3 (b0 b1 b2 : Nat)

private noncomputable def fastNttLookupSp :
    LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree → Nat → Nat :=
  @LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.rec (fun _ => Nat → Nat)
    (fun w _ => w.toFin.val)
    (fun _ _ ihE ihO idx =>
      @Bool.rec (fun _ => Nat) (ihO (Nat.div idx 2)) (ihE (Nat.div idx 2)) (Nat.beq (Nat.mod idx 2) 0))

private theorem fastNttLookupSp_eq :
    ∀ (t : LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree) (idx : Nat),
      fastNttLookupSp t idx = (t.lookup idx).toFin.val
  | .leaf _, _ => rfl
  | .node even odd, idx => by
    change @Bool.rec (fun _ => Nat) (fastNttLookupSp odd (Nat.div idx 2)) (fastNttLookupSp even (Nat.div idx 2))
      (Nat.beq (Nat.mod idx 2) 0) = _
    dsimp only [LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.lookup]
    cases h : Nat.beq (Nat.mod idx 2) 0
    · have h' : (idx % 2 == 0) = false := h; rw [h']; exact fastNttLookupSp_eq odd (idx / 2)
    · have h' : (idx % 2 == 0) = true := h; rw [h']; exact fastNttLookupSp_eq even (idx / 2)

private noncomputable def fastCheckNttWTreeSp
    (t : LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree) :
    List (BitVec 8) → FastBytePhaseSp → Nat → Bool :=
  @List.rec (BitVec 8) (fun _ => FastBytePhaseSp → Nat → Bool)
    (fun _ _ => true)
    (fun b _ ih phase base =>
      @FastBytePhaseSp.rec (fun _ => Bool)
        (ih (.s1 b.toFin.val) base)
        (fun b0 => ih (.s2 b0 b.toFin.val) base)
        (fun b0 b1 => ih (.s3 b0 b1 b.toFin.val) base)
        (fun b0 b1 b2 =>
          @Bool.rec (fun _ => Bool) false (ih .s0 (Nat.succ base))
            (Nat.beq (Nat.add b0 (Nat.mul 256 (Nat.add b1 (Nat.mul 256 (Nat.add b2 (Nat.mul 256 b.toFin.val))))))
              (fastNttLookupSp t base)))
        phase)

private theorem fastCheckNttWTreeSp_eq
    (t : LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree) :
    ∀ (bs : List (BitVec 8)) (base : Nat),
      fastCheckNttWTreeSp t bs .s0 base =
        LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.checkWordTree bs base t
  | b0 :: b1 :: b2 :: b3 :: rest, base => by
    change @Bool.rec (fun _ => Bool) false (fastCheckNttWTreeSp t rest .s0 (Nat.succ base))
      (Nat.beq (Nat.add b0.toFin.val (Nat.mul 256 (Nat.add b1.toFin.val
        (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val)))))) (fastNttLookupSp t base)) = _
    dsimp only [LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.checkWordTree]
    rw [fastNttLookupSp_eq, fastWordEq_sp2]
    cases ((b3 ++ b2 ++ b1 ++ b0) == t.lookup base)
    · rfl
    · simp only [Bool.true_and]; exact fastCheckNttWTreeSp_eq t rest (base + 1)
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ => rfl

private theorem fastCheckNttWTreeSp_sound
    {t : LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree} {bs : List (BitVec 8)}
    (h : fastCheckNttWTreeSp t bs .s0 0 = true) :
    LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.checkWordTree bs 0 t = true := by
  rw [← fastCheckNttWTreeSp_eq]; exact h

private meta partial def buildNttWTreeExprSp (words : Array Expr) : Expr :=
  if _ : words.size ≤ 1 then
    let w := if h0 : 0 < words.size then words[0] else
      mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit 0)
    mkApp (mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.leaf) w
  else Id.run do
    let mut evens : Array Expr := #[]
    let mut odds : Array Expr := #[]
    for i in [0 : words.size] do
      if i % 2 == 0 then evens := evens.push words[i]! else odds := odds.push words[i]!
    return mkApp2 (mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.node)
      (buildNttWTreeExprSp evens) (buildNttWTreeExprSp odds)

private meta partial def extractWordsFromNttTreeSp (t : Expr) : Array Expr :=
  let tc := t.cleanupAnnotations
  if tc.isAppOfArity ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.leaf 1 then #[tc.getArg! 0]
  else if tc.isAppOfArity ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.node 2 then
    let ev := extractWordsFromNttTreeSp (tc.getArg! 0)
    let od := extractWordsFromNttTreeSp (tc.getArg! 1)
    Id.run do
      let mut res : Array Expr := Array.mkEmpty (ev.size + od.size)
      for i in [0 : ev.size] do
        res := res.push ev[i]!
        if i < od.size then res := res.push od[i]!
      return res
  else #[]

private meta def regToExprSp : Arm64.Reg → Expr
  | .gpr r => mkApp (mkConst ``Arm64.Reg.gpr) (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 5) (mkNatLit r.toNat))
  | .sp => mkConst ``Arm64.Reg.sp
  | .xzr => mkConst ``Arm64.Reg.xzr

private meta def instrToExprSp? (inst : Arm64.Instr) : Option Expr :=
  let bE := fun (b : Bool) => if b then mkConst ``Bool.true else mkConst ``Bool.false
  let bv := fun (w n : Nat) => mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit n)
  let am := fun (base : Arm64.Reg) (imm : BitVec 64) => mkApp2 (mkConst ``Arm64.AddrMode.Offset) (regToExprSp base) (bv 64 imm.toNat)
  let qSz := mkConst ``Arm64.SimdMemSize.Q128
  match inst with
  | .simdThreeSame q u sz rm op rn rd =>
    some (mkAppN (mkConst ``Arm64.Instr.simdThreeSame) #[bE q, bE u, bv 2 sz.toNat, bv 5 rm.toNat, bv 5 op.toNat, bv 5 rn.toNat, bv 5 rd.toNat])
  | .simdImmShift q u immh immb opc rn rd =>
    some (mkAppN (mkConst ``Arm64.Instr.simdImmShift) #[bE q, bE u, bv 4 immh.toNat, bv 3 immb.toNat, bv 5 opc.toNat, bv 5 rn.toNat, bv 5 rd.toNat])
  | .simdInsDup q op imm5 imm4 rn rd =>
    some (mkAppN (mkConst ``Arm64.Instr.simdInsDup) #[bE q, bE op, bv 5 imm5.toNat, bv 4 imm4.toNat, bv 5 rn.toNat, bv 5 rd.toNat])
  | .ldrSimd .Q128 vt (.Offset base imm) => some (mkApp3 (mkConst ``Arm64.Instr.ldrSimd) qSz (bv 5 vt.toNat) (am base imm))
  | .strSimd .Q128 vt (.Offset base imm) => some (mkApp3 (mkConst ``Arm64.Instr.strSimd) qSz (bv 5 vt.toNat) (am base imm))
  | .ldpSimd .Q128 vt1 vt2 (.Offset base imm) => some (mkApp4 (mkConst ``Arm64.Instr.ldpSimd) qSz (bv 5 vt1.toNat) (bv 5 vt2.toNat) (am base imm))
  | .stpSimd .Q128 vt1 vt2 (.Offset base imm) => some (mkApp4 (mkConst ``Arm64.Instr.stpSimd) qSz (bv 5 vt1.toNat) (bv 5 vt2.toNat) (am base imm))
  | .moveWide .W32 .MOVZ rd imm16 hw =>
    some (mkAppN (mkConst ``Arm64.Instr.moveWide) #[mkConst ``Arm64.RegWidth.W32, mkConst ``Arm64.MoveWideOp.MOVZ, regToExprSp rd, bv 16 imm16.toNat, mkNatLit hw])
  | .logicalShift .W64 .ORR rd rn rm .LSL amt =>
    some (mkAppN (mkConst ``Arm64.Instr.logicalShift) #[mkConst ``Arm64.RegWidth.W64, mkConst ``Arm64.LogicalOp.ORR, regToExprSp rd, regToExprSp rn, regToExprSp rm, mkConst ``Arm64.ShiftType.LSL, mkNatLit amt])
  | .addSubImm .W64 .ADD rd rn imm12 sh =>
    some (mkAppN (mkConst ``Arm64.Instr.addSubImm) #[mkConst ``Arm64.RegWidth.W64, mkConst ``Arm64.AddSubOp.ADD, regToExprSp rd, regToExprSp rn, bv 12 imm12.toNat, bE sh])
  | .addSubImm .W64 .SUBS .xzr rn imm12 sh =>
    some (mkAppN (mkConst ``Arm64.Instr.addSubImm) #[mkConst ``Arm64.RegWidth.W64, mkConst ``Arm64.AddSubOp.SUBS, mkConst ``Arm64.Reg.xzr, regToExprSp rn, bv 12 imm12.toNat, bE sh])
  | .addSubShift .W64 .ADD rd rn rm .LSL amt =>
    some (mkAppN (mkConst ``Arm64.Instr.addSubShift) #[mkConst ``Arm64.RegWidth.W64, mkConst ``Arm64.AddSubOp.ADD, regToExprSp rd, regToExprSp rn, regToExprSp rm, mkConst ``Arm64.ShiftType.LSL, mkNatLit amt])
  | _ => none

private meta def buildCachedFastNttSp? (mvarId : MVarId) :
    MetaM (Option LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step.FastNttAtomFacts) :=
  mvarId.withContext do
    let gTy := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless gTy.isAppOfArity ``AtomSep.Reaches 4 do return none
    let pC := (gTy.getArg! 2).cleanupAnnotations
    unless pC.isAppOfArity ``AtomSep.sepConj 2 do return none
    let ctxC := (pC.getArg! 0).cleanupAnnotations
    unless ctxC.isAppOfArity ``AtomSep.ObjLink.CodeAtomLoaded 2 do return none
    let some atomDeclName := (ctxC.getArg! 0).cleanupAnnotations.constName? | return none
    let env ← getEnv; let curNs ← getCurrNamespace
    let userDeclName := (Lean.privateToUserName? atomDeclName).getD atomDeclName
    let baseFull := curNs ++ Name.mkSimple userDeclName.getString!
    let tNm := mkPrivateName env (baseFull.appendAfter "_fast_ntt_wtree")
    let cNm := mkPrivateName env (baseFull.appendAfter "_fast_ntt_wtree_ok")
    let lNm := mkPrivateName env (baseFull.appendAfter "_fast_ntt_len_symm")
    let aNm := mkPrivateName env (baseFull.appendAfter "_fast_ntt_align")
    let some (.defnInfo ti) := env.find? tNm | return none
    unless env.contains cNm && env.contains lNm && env.contains aNm do return none
    let atomExpr := mkConst atomDeclName
    let bytesExpr := mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.bytes) atomExpr
    let wordLits := extractWordsFromNttTreeSp ti.value
    let cb : LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.CachedAtomFacts := {
      atomExpr := atomExpr, bytesExpr := bytesExpr, atomLen := wordLits.size * 4,
      hAtomLenSymm := mkConst lNm, hAlignAtom := mkConst aNm,
      wordTree? := some (mkConst tNm, mkConst cNm, wordLits)
    }
    let mut decoded : Array (Option (Arm64.Instr × Expr × Expr)) := Array.mkEmpty wordLits.size
    for wLit in wordLits do
      let some wBv ← AtomSep.SymExecImpl.evalClosedBitVecNat? 32 wLit | return none
      match Arm64.decode wBv >>= fun i => (instrToExprSp? i).map (i, ·) with
      | some (inst, instExpr) =>
        let hDec ← match ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.mkFastDecodeProof wBv.toNat.toUInt32 wLit instExpr with
          | some h => Pure.pure h
          | none =>
            let optInstr := mkApp (mkConst ``Option [Level.zero]) (mkConst ``Arm64.Instr)
            let someInst := mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Arm64.Instr) instExpr
            mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) optInstr someInst)
              (← mkEq (mkApp (mkConst ``Arm64.decode) wLit) someInst)
        decoded := decoded.push (some (inst, instExpr, hDec))
      | none => decoded := decoded.push none
    return some ⟨cb, mkConst tNm, mkConst cNm, wordLits, decoded⟩

private meta def evalNatFast? (e : Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  match ec with
  | .lit (.natVal n) => some n
  | _ =>
    if ec.isAppOfArity ``OfNat.ofNat 3 then
      match (ec.getArg! 1).cleanupAnnotations with
      | .lit (.natVal n) => some n
      | _ => none
    else none

private meta def evalBv32Fast? (e : Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``BitVec.ofNat 2 then
    if evalNatFast? (ec.getArg! 0) == some 32 then evalNatFast? (ec.getArg! 1) else none
  else if ec.isAppOfArity ``OfNat.ofNat 3 then evalNatFast? (ec.getArg! 1)
  else none

private meta def rewriteDecodeFastCoreSp? (e : Expr) : MetaM (Option Expr) := do
  let fn := e.getAppFn
  let some nm := fn.constName? | return none
  if nm.toString.startsWith "LibsignalBinary.Proofs.Crypto.MlKem.SimdEval.decode_" && e.getAppNumArgs ≥ 2 then
    let wLit := (e.getArg! 0).cleanupAnnotations
    let instExpr := e.getArg! 1
    if wLit.isAppOfArity ``BitVec.ofNat 2 then
      if let some nVal := (wLit.getArg! 1).cleanupAnnotations.rawNatLit? then
        let nLit := mkRawNatLit nVal
        let optNat := mkApp (mkConst ``Option [Level.zero]) (mkConst ``Nat)
        let someN := mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Nat) nLit
        let encCall := mkApp (mkConst ``AtomSep.FastDecode.encodeFastNat) instExpr
        if ← isDefEq encCall someN then
          let hEnc ← mkExpectedTypeHint
            (mkApp2 (mkConst ``Eq.refl [Level.one]) optNat someN) (← mkEq encCall someN)
          return some (mkApp3 (mkConst ``AtomSep.FastDecode.decode_of_encodeFastNat) instExpr nLit hEnc)
  return none

private meta partial def rewriteFastStepProof (e : Expr) :
    MonadCacheT ExprStructEq Expr MetaM Expr :=
  checkCache (⟨e⟩ : ExprStructEq) fun _ => do
    if let some prf ← rewriteDecodeFastCoreSp? e then return prf
    if e.isAppOfArity ``of_decide_eq_true 3 then
      let p := (e.getArg! 0).cleanupAnnotations
      if p.isAppOfArity ``LE.le 4 && (p.getArg! 0).cleanupAnnotations.isConstOf ``Nat then
        let a := p.getArg! 2; let b := p.getArg! 3
        if !a.hasLooseBVars && !b.hasLooseBVars then
          return mkApp3 (mkConst ``Nat.le_of_ble_eq_true) a b
            (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
    if e.isAppOfArity ``id 2 then
      let ty := (e.getArg! 0).cleanupAnnotations
      if let some (eqTy, lhs, rhs) := ty.eq? then
        let lhsC := lhs.cleanupAnnotations
        if lhsC.isAppOfArity ``Arm64.decode 1 then
          let wArg := lhsC.getArg! 0
          if let some wNat := evalBv32Fast? wArg then
            let rhsC := rhs.cleanupAnnotations
            if rhsC.isAppOfArity ``Option.some 2 then
              let instExpr := rhsC.getArg! 1
              let nLit := mkRawNatLit wNat
              let optNat := mkApp (mkConst ``Option [Level.zero]) (mkConst ``Nat)
              let someN := mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Nat) nLit
              let encCall := mkApp (mkConst ``AtomSep.FastDecode.encodeFastNat) instExpr
              if ← isDefEq encCall someN then
                let hEnc ← mkExpectedTypeHint
                  (mkApp2 (mkConst ``Eq.refl [Level.one]) optNat someN) (← mkEq encCall someN)
                return mkApp3 (mkConst ``AtomSep.FastDecode.decode_of_encodeFastNat) instExpr nLit hEnc
              if let some prf ← LibsignalBinary.Proofs.Crypto.MlKem.SimdStep.mkFastDecodeProofCore?
                  wNat.toUInt32 wArg instExpr then
                return prf
        else if lhsC.isAppOfArity ``AsmCore.word32OfBytesLE 2 then
          let bsExpr := lhsC.getArg! 0; let offExpr := lhsC.getArg! 1
          if !bsExpr.hasLooseBVars && !bsExpr.hasFVar && !offExpr.hasLooseBVars && !rhs.hasLooseBVars &&
             (evalNatFast? offExpr).isSome then
            let bv32Ty := mkApp (mkConst ``BitVec) (mkNatLit 32)
            let hFast ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv32Ty rhs)
              (← mkEq (mkApp (mkConst ``AtomSep.ObjLink.headWord4)
                (mkApp2 (mkConst ``AtomSep.Process.fastDropBytes) offExpr bsExpr)) rhs)
            return mkAppN (mkConst ``fast_word32_eq) #[bsExpr, offExpr, rhs, hFast]
        else if eqTy.cleanupAnnotations.isConstOf ``Nat && lhsC.isAppOfArity ``List.length 2 then
          let elemTy := (lhsC.getArg! 0).cleanupAnnotations
          let bsExpr := lhsC.getArg! 1
          if elemTy.isAppOfArity ``BitVec 1 && evalNatFast? (elemTy.getArg! 0) == some 8 &&
             !bsExpr.hasLooseBVars && !bsExpr.hasFVar && !rhs.hasLooseBVars then
            if let some nVal := evalNatFast? rhs then
              if nVal > 16 then
                let hFast ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) rhs)
                  (← mkEq (mkApp (mkConst ``AtomSep.Process.fastLenBytes) bsExpr) rhs)
                return mkAppN (mkConst ``fast_len_eq) #[bsExpr, rhs, hFast]
    match e with
    | .app f a => return e.updateApp! (← rewriteFastStepProof f) (← rewriteFastStepProof a)
    | .lam _ t b _ => return e.updateLambdaE! t (← rewriteFastStepProof b)
    | .letE _ t v b _ => return e.updateLetE! t (← rewriteFastStepProof v) (← rewriteFastStepProof b)
    | .mdata _ b => return e.updateMData! (← rewriteFastStepProof b)
    | _ => return e

private meta def atStopOffSp (goal : MVarId) (stopOff : Nat) : MetaM Bool :=
  goal.withContext do
    let gTy := (← instantiateMVars (← goal.getType)).cleanupAnnotations
    if gTy.isAppOfArity ``AtomSep.Reaches 4 then
      if let some (_, _, curOff, _) ← AtomSep.SymExecImpl.parseAtomPc? (gTy.getArg! 1) then
        return curOff == stopOff
    return false

private meta def runFastNtt768NoLatch (stopStx : TSyntax `num) : TacticM Unit :=
  withMainContext do
    let stopOff := stopStx.getNat
    let g0 ← getMainGoal
    let gOut ← AtomSep.SymExecImpl.withStepperRecDepth <| AtomSep.SymExecImpl.withDeepSliceMode do
      let mut curGoal ← AtomSep.SymExecImpl.normGoalRegsInPlace g0 (etaBareFVar := false)
      let initBaseExpr ← curGoal.withContext do
        let gTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
        let some (initPl, initAtomId, _, _) ← AtomSep.SymExecImpl.parseAtomPc? (gTy.getArg! 1)
          | throwError "fast_ntt768_nolatch: bad PC"
        Pure.pure (mkApp2 (mkConst ``AtomSep.ObjLink.LinkPlacement.atomAddr) initPl initAtomId)
      let dCache ← IO.mkRef ({} : ExprMap Expr)
      let cOpt ← buildCachedFastNttSp? curGoal
      let some c := cOpt
        | do
            let mSeg ← curGoal.withContext do mkFreshExprSyntheticOpaqueMVar (← curGoal.getType) (← curGoal.getTag)
            let gRem ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.ntt768ChunkStepsCore
              mSeg.mvarId! (stopOff? := some stopOff) (latchMode := .never)
            curGoal.withContext do
              let prf ← instantiateMVars mSeg
              curGoal.assign (← (rewriteFastStepProof prf).run)
            return gRem
      let bv64Ty := AtomSep.SymExecImpl.bv64Type
      let (gPacked0, packedInit) ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.packBalGoalRest? curGoal
      curGoal := gPacked0
      let mut isPacked := packedInit
      for _ in [0 : 64] do
        if (← atStopOffSp curGoal stopOff) then break
        let (nextGoal, stepsDone, reachedStop, nowPacked) ← curGoal.withContext do
          let goalTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
          let (onExit, pc0, P0, post) := (goalTy.getArg! 0, goalTy.getArg! 1, goalTy.getArg! 2, goalTy.getArg! 3)
          let (mPcNext, mPNext) := (← mkFreshExprMVar bv64Ty, ← mkFreshExprMVar (mkConst ``AtomSep.SepProp))
          let midPost := Expr.lam `pc' bv64Ty (mkApp2 (mkConst ``AtomSep.sepConj)
            (mkApp (mkConst ``AtomSep.pure) (mkApp3 (mkConst ``Eq [Level.one]) bv64Ty (.bvar 0) mPcNext)) mPNext) .default
          let rawChunkTy := mkApp4 (mkConst ``AtomSep.Reaches) onExit pc0 P0 midPost
          let mChunk ← mkFreshExprSyntheticOpaqueMVar rawChunkTy
          let mut subGoal := mChunk.mvarId!; let mut steps := 0; let mut hit := false; let mut pk := isPacked
          while steps < 32 do
            if (← atStopOffSp subGoal stopOff) then hit := true; break
            let mut steppedFast := false
            if pk then
              let sv ← saveState
              try
                subGoal ← LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper.stepDirectFast dCache subGoal c
                steppedFast := true
              catch _ => restoreState sv
            else
              let sv ← saveState
              try
                let (gRe, didRe) ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.packBalGoalRest? subGoal
                if didRe then
                  subGoal ← LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper.stepDirectFast dCache gRe c
                  pk := true; steppedFast := true
                else
                  restoreState sv
              catch _ => restoreState sv
            if !steppedFast then
              if pk then
                subGoal ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.unpackBalGoalRest? subGoal
                pk := false
              subGoal ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.stepSingleNtt768Instr subGoal (some c.base)
            steps := steps + 1
          if (← atStopOffSp subGoal stopOff) then hit := true
          let (pcEnd, PEnd) ← subGoal.withContext do
            let endTy := (← instantiateMVars (← subGoal.getType)).cleanupAnnotations
            let (pcE, pE) := (endTy.getArg! 1, endTy.getArg! 2)
            unless (← isDefEq mPcNext pcE) && (← isDefEq mPNext pE) do
              throwError "fast_ntt768_nolatch: chunk unify failed"
            subGoal.assign (mkApp3 (mkConst ``AtomSep.Reaches.refl) onExit pcE pE)
            Pure.pure (← instantiateMVars pcE, ← instantiateMVars pE)
          let chunkPrfRaw ← instantiateMVars mChunk
          let chunkPrf ← (rewriteFastStepProof chunkPrfRaw).run
          let chunkTy ← instantiateMVars rawChunkTy
          let mNext ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``AtomSep.Reaches) onExit pcEnd PEnd post)
          let cutBody := mkAppN (mkConst ``AtomSep.Reaches.cut_at) #[onExit, pc0, pcEnd, P0, PEnd, post, .bvar 0, mNext]
          curGoal.assign (mkApp (Expr.lam `_hChunk chunkTy cutBody .default) chunkPrf)
          Pure.pure (mNext.mvarId!, steps, hit, pk)
        curGoal := nextGoal; isPacked := nowPacked
        if reachedStop || stepsDone == 0 then break
      if isPacked then
        curGoal ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.unpackBalGoalRest? curGoal
      curGoal ← AtomSep.SymExecImpl.normGoalRegsInPlace curGoal (etaBareFVar := false)
      curGoal ← curGoal.withContext do
        let gTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
        let targetPc ← mkAppM ``HAdd.hAdd #[initBaseExpr, AtomSep.SymExecImpl.mkBv64OfNat stopOff]
        let newTy := mkApp4 (mkConst ``AtomSep.Reaches) (gTy.getArg! 0) targetPc (gTy.getArg! 2) (gTy.getArg! 3)
        curGoal.replaceTargetDefEq newTy
      Pure.pure curGoal
    replaceMainGoal [gOut]

end DecapsSpongeMeta

local syntax (name := deriveNttCachedSpSyn) "#derive_ntt_cached_sp " ident : command

@[local command_elab deriveNttCachedSpSyn]
private meta def elabDeriveNttCachedSp : Lean.Elab.Command.CommandElab
  | `(#derive_ntt_cached_sp $id:ident) => do
    let atomDeclName ← Lean.Elab.Command.liftCoreM (Lean.Elab.realizeGlobalConstNoOverloadWithInfo id)
    let atomExpr := Lean.mkConst atomDeclName
    let bytesExpr := Lean.mkApp (Lean.mkConst ``AtomSep.ObjLink.CodeAtom.bytes) atomExpr
    let (n, treeE) ← Lean.Elab.Command.liftCoreM do
      Lean.withoutExporting do
        Lean.Meta.MetaM.run' do
          let mut cur ← Lean.Meta.whnf bytesExpr
          let mut byteVals : Array Nat := #[]
          while cur.isAppOfArity ``List.cons 3 do
            let some b ← AtomSep.SymExecImpl.evalClosedBitVecNat? 8 (cur.getArg! 1)
              | throwError "derive_ntt_cached_sp: non-literal byte"
            byteVals := byteVals.push b.toNat
            cur ← Lean.Meta.whnf (cur.getArg! 2)
          let n := byteVals.size; let nWords := n / 4
          let mut wLits : Array Lean.Expr := Array.mkEmpty nWords
          for k in [0 : nWords] do
            let wNat := byteVals[4 * k]! ||| (byteVals[4 * k + 1]! <<< 8) |||
              (byteVals[4 * k + 2]! <<< 16) ||| (byteVals[4 * k + 3]! <<< 24)
            wLits := wLits.push (Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 32) (Lean.mkNatLit wNat))
          return (n, buildNttWTreeExprSp wLits)
    let env ← Lean.getEnv; let curNs ← Lean.getCurrNamespace
    let userDeclName := (Lean.privateToUserName? atomDeclName).getD atomDeclName
    let baseFull := curNs ++ Lean.Name.mkSimple userDeclName.getString!
    let tNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_wtree")
    let cNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_wtree_ok")
    let lNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_len_symm")
    let aNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_align")
    Lean.Elab.Command.liftCoreM do
      Lean.withExporting (isExporting := false) do
        Lean.addDecl (.defnDecl (Lean.mkDefinitionValEx tNm []
          (Lean.mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree) treeE (.regular 0) .safe [tNm]))
        Lean.enableRealizationsForConst tNm
        let tConst := Lean.mkConst tNm
        let chkTy := Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one]) (Lean.mkConst ``Bool)
          (Lean.mkApp3 (Lean.mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.checkWordTree) bytesExpr (Lean.mkNatLit 0) tConst)
          (Lean.mkConst ``Bool.true)
        let chkPrf := Lean.mkAppN (Lean.mkConst ``fastCheckNttWTreeSp_sound)
          #[tConst, bytesExpr, Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)]
        Lean.addDecl (.thmDecl { name := cNm, levelParams := [], type := chkTy, value := chkPrf })
        Lean.enableRealizationsForConst cNm
        let lenExpr := Lean.mkApp2 (Lean.mkConst ``List.length [Lean.Level.zero])
          (Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 8)) bytesExpr
        let lenSymmTy := Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit n) lenExpr
        let hLenFwd := Lean.mkAppN (Lean.mkConst ``fast_len_eq)
          #[bytesExpr, Lean.mkNatLit n, Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit n)]
        let lenSymmPrf := Lean.mkAppN (Lean.mkConst ``Eq.symm [Lean.Level.one])
          #[Lean.mkConst ``Nat, lenExpr, Lean.mkNatLit n, hLenFwd]
        Lean.addDecl (.thmDecl { name := lNm, levelParams := [], type := lenSymmTy, value := lenSymmPrf })
        Lean.enableRealizationsForConst lNm
        let alignTy ← Lean.Meta.MetaM.run' do
          Lean.Meta.mkEq
            (← Lean.Meta.mkAppM ``HMod.hMod #[
              ← Lean.Meta.mkAppM ``Nat.max #[Lean.mkApp (Lean.mkConst ``AtomSep.ObjLink.CodeAtom.align) atomExpr, Lean.mkNatLit 4],
              Lean.mkNatLit 4])
            (Lean.mkNatLit 0)
        let alignPrf := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit 0)
        Lean.addDecl (.thmDecl { name := aNm, levelParams := [], type := alignTy, value := alignPrf })
        Lean.enableRealizationsForConst aNm
  | _ => Lean.Elab.throwUnsupportedSyntax

local elab "sponge_open_scratches_fast" : tactic =>
  runSpongeOpenScratchesFast

local elab "sponge_split_stps_fast" ppSpace spStx:term:max : tactic =>
  runSpongeSplitStpsFast spStx

local syntax (name := fastNtt768NoLatchSyn) "fast_ntt768_nolatch" " to " num : tactic

@[local tactic fastNtt768NoLatchSyn]
private meta def elabFastNtt768NoLatch : Lean.Elab.Tactic.Tactic
  | `(tactic| fast_ntt768_nolatch to $stopStx:num) => runFastNtt768NoLatch stopStx
  | _ => Lean.Elab.throwUnsupportedSyntax

local elab "fast_sponge_focus_offs" ppSpace spStx:term:max ppSpace "[" offsStx:num,* "]" : tactic =>
  runFastSpongeFocusOffs spStx offsStx.getElems

local elab "fast_sponge_match_exit" ppSpace spStx:term:max ppSpace stackId:ident ppSpace targetFnStx:term:max : tactic =>
  runFastSpongeMatchExit spStx stackId targetFnStx

/-! ## 2. Post-Sponge (`+0x59e8`) Register & Stack Invariant -/

/-- Register file at `+0x59e8` after all 6 sponge loops `DEC#0..DEC#5`. -/
@[expose] def sponge6ExitRegs (rb : MachineRegs) (pl : LinkPlacement) (sp : BitVec 64) (r : Nat)
    (_sA1 _sB1 _sC1 _sA2 _sB2 _sC2 _sA3 _sB3 sC3 : KeccakState) : MachineRegs :=
  { rb with
    sp := sp, x8 := 0xc0#64, x19 := 544#64, x20 := BitVec.ofNat 64 r,
    x21 := pl.atomAddr keccakRcAtom.id, x22 := pl.atomAddr zetasAtom.id,
    x23 := (sp + 0x5160#64) + 11#64, x24 := sp + 0x16b0#64, x25 := sp + 0x5268#64,
    x26 := 256#64, x27 := sp + 0x4b60#64, x28 := sp + 0x5160#64, x29 := sp + 0x6500#64,
    simd := SimdRegs.mk
      rb.simd.v0 rb.simd.v1 rb.simd.v2 rb.simd.v3
      rb.simd.v4 rb.simd.v5 (dualLane sC3 sC3 15) rb.simd.v7
      rb.simd.v8 (dualLane sC3 sC3 0) rb.simd.v10 (dualLane sC3 sC3 12)
      (dualLane sC3 sC3 24) (dualLane sC3 sC3 22) (dualLane sC3 sC3 13) (dualLane sC3 sC3 17)
      rb.simd.v16 (dualLane sC3 sC3 16) (dualLane sC3 sC3 18) (dualLane sC3 sC3 14)
      rb.simd.v20 (dualLane sC3 sC3 10) (dualLane sC3 sC3 3) (dualLane sC3 sC3 11)
      rb.simd.v24 (dualLane sC3 sC3 20) rb.simd.v26 rb.simd.v27
      rb.simd.v28 (dualLane sC3 sC3 21) (dualLane sC3 sC3 19) (dualLane sC3 sC3 23) }

private theorem sponge6ExitRegs_idem (rb : MachineRegs) (pl : LinkPlacement) (sp : BitVec 64) (r : Nat)
    (sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 : KeccakState) :
    sponge6ExitRegs (sponge6ExitRegs rb pl sp r sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3)
      pl sp r sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 =
    sponge6ExitRegs rb pl sp r sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 := rfl

/-- All `126 × 16`-byte stack slots in `[sp + 0x100 .. sp + 0x1f0) ∪ [sp + 0x260 .. sp + 0x950)` at `+0x59e8`. -/
@[expose] def sponge6ExitStack (sp : BitVec 64)
    (sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 : KeccakState) : SepProp :=
  ptsTo (sp + 0x100#64) .full (leBytes128 (dualLane sC2 sC2 20)) ∗ ptsTo (sp + 0x110#64) .full (leBytes128 (dualLane sC2 sC2 0)) ∗
  ptsTo (sp + 0x120#64) .full (leBytes128 (dualLane sC2 sC2 10)) ∗ ptsTo (sp + 0x130#64) .full (leBytes128 (dualLane sC2 sC2 15)) ∗
  ptsTo (sp + 0x140#64) .full (leBytes128 (dualLane sC2 sC2 5)) ∗ ptsTo (sp + 0x150#64) .full (leBytes128 (dualLane sC2 sC2 1)) ∗
  ptsTo (sp + 0x160#64) .full (leBytes128 (dualLane sC2 sC2 16)) ∗ ptsTo (sp + 0x170#64) .full (leBytes128 (dualLane sC2 sC2 6)) ∗
  ptsTo (sp + 0x180#64) .full (leBytes128 (dualLane sC2 sC2 11)) ∗ ptsTo (sp + 0x190#64) .full (leBytes128 (dualLane sC2 sC2 12)) ∗
  ptsTo (sp + 0x1a0#64) .full (leBytes128 (dualLane sC2 sC2 2)) ∗ ptsTo (sp + 0x1b0#64) .full (leBytes128 (dualLane sC2 sC2 7)) ∗
  ptsTo (sp + 0x1c0#64) .full (leBytes128 (dualLane sC2 sC2 18)) ∗ ptsTo (sp + 0x1d0#64) .full (leBytes128 (dualLane sC2 sC2 13)) ∗
  ptsTo (sp + 0x1e0#64) .full (leBytes128 (dualLane sA2 sB2 20)) ∗ ptsTo (sp + 0x260#64) .full (leBytes128 (dualLane sA2 sB2 0)) ∗
  ptsTo (sp + 0x270#64) .full (leBytes128 (dualLane sA2 sB2 10)) ∗ ptsTo (sp + 0x280#64) .full (leBytes128 (dualLane sA2 sB2 5)) ∗
  ptsTo (sp + 0x290#64) .full (leBytes128 (dualLane sA2 sB2 15)) ∗ ptsTo (sp + 0x2a0#64) .full (leBytes128 (dualLane sA2 sB2 6)) ∗
  ptsTo (sp + 0x2b0#64) .full (leBytes128 (dualLane sA2 sB2 16)) ∗ ptsTo (sp + 0x2c0#64) .full (leBytes128 (dualLane sA2 sB2 11)) ∗
  ptsTo (sp + 0x2d0#64) .full (leBytes128 (dualLane sA2 sB2 2)) ∗ ptsTo (sp + 0x2e0#64) .full (leBytes128 (dualLane sA2 sB2 12)) ∗
  ptsTo (sp + 0x2f0#64) .full (leBytes128 (dualLane sA2 sB2 18)) ∗ ptsTo (sp + 0x300#64) .full (leBytes128 (dualLane sA2 sB2 8)) ∗
  ptsTo (sp + 0x310#64) .full (leBytes128 (dualLane sA2 sB2 13)) ∗ ptsTo (sp + 0x320#64) .full (leBytes128 (dualLane sC1 sC1 20)) ∗
  ptsTo (sp + 0x330#64) .full (leBytes128 (dualLane sC1 sC1 0)) ∗ ptsTo (sp + 0x340#64) .full (leBytes128 (dualLane sC1 sC1 15)) ∗
  ptsTo (sp + 0x350#64) .full (leBytes128 (dualLane sC1 sC1 10)) ∗ ptsTo (sp + 0x360#64) .full (leBytes128 (dualLane sC1 sC1 16)) ∗
  ptsTo (sp + 0x370#64) .full (leBytes128 (dualLane sC1 sC1 17)) ∗ ptsTo (sp + 0x380#64) .full (leBytes128 (dualLane sC1 sC1 11)) ∗
  ptsTo (sp + 0x390#64) .full (leBytes128 (dualLane sC1 sC1 12)) ∗ ptsTo (sp + 0x3a0#64) .full (leBytes128 (dualLane sC1 sC1 6)) ∗
  ptsTo (sp + 0x3b0#64) .full (leBytes128 (dualLane sC1 sC1 7)) ∗ ptsTo (sp + 0x3c0#64) .full (leBytes128 (dualLane sC1 sC1 3)) ∗
  ptsTo (sp + 0x3d0#64) .full (leBytes128 (dualLane sC1 sC1 9)) ∗ ptsTo (sp + 0x3e0#64) .full (leBytes128 (dualLane sA1 sB1 0)) ∗
  ptsTo (sp + 0x3f0#64) .full (leBytes128 (dualLane sA1 sB1 15)) ∗ ptsTo (sp + 0x400#64) .full (leBytes128 (dualLane sA1 sB1 20)) ∗
  ptsTo (sp + 0x410#64) .full (leBytes128 (dualLane sA1 sB1 10)) ∗ ptsTo (sp + 0x420#64) .full (leBytes128 (dualLane sA1 sB1 16)) ∗
  ptsTo (sp + 0x430#64) .full (leBytes128 (dualLane sA1 sB1 17)) ∗ ptsTo (sp + 0x440#64) .full (leBytes128 (dualLane sA1 sB1 12)) ∗
  ptsTo (sp + 0x450#64) .full (leBytes128 (dualLane sA1 sB1 13)) ∗ ptsTo (sp + 0x460#64) .full (leBytes128 (dualLane sA1 sB1 1)) ∗
  ptsTo (sp + 0x470#64) .full (leBytes128 (dualLane sA1 sB1 5)) ∗ ptsTo (sp + 0x480#64) .full (leBytes128 (dualLane sA1 sB1 11)) ∗
  ptsTo (sp + 0x490#64) .full (leBytes128 (dualLane sA1 sB1 6)) ∗ ptsTo (sp + 0x4a0#64) .full (leBytes128 (dualLane sA1 sB1 2)) ∗
  ptsTo (sp + 0x4b0#64) .full (leBytes128 (dualLane sA1 sB1 18)) ∗ ptsTo (sp + 0x4c0#64) .full (leBytes128 (dualLane sA1 sB1 3)) ∗
  ptsTo (sp + 0x4d0#64) .full (leBytes128 (dualLane sA3 sB3 20)) ∗ ptsTo (sp + 0x4e0#64) .full (leBytes128 (dualLane sA3 sB3 0)) ∗
  ptsTo (sp + 0x4f0#64) .full (leBytes128 (dualLane sA3 sB3 10)) ∗ ptsTo (sp + 0x500#64) .full (leBytes128 (dualLane sA3 sB3 5)) ∗
  ptsTo (sp + 0x510#64) .full (leBytes128 (dualLane sA3 sB3 16)) ∗ ptsTo (sp + 0x520#64) .full (leBytes128 (dualLane sA3 sB3 17)) ∗
  ptsTo (sp + 0x530#64) .full (leBytes128 (dualLane sA3 sB3 11)) ∗ ptsTo (sp + 0x540#64) .full (leBytes128 (dualLane sA3 sB3 12)) ∗
  ptsTo (sp + 0x550#64) .full (leBytes128 (dualLane sA3 sB3 13)) ∗ ptsTo (sp + 0x560#64) .full (leBytes128 (dualLane sA3 sB3 15)) ∗
  ptsTo (sp + 0x570#64) .full (leBytes128 (dualLane sA3 sB3 6)) ∗ ptsTo (sp + 0x580#64) .full (leBytes128 (dualLane sA3 sB3 21)) ∗
  scratchSlot (sp + 0x590#64) ∗ scratchSlot (sp + 0x5a0#64) ∗
  ptsTo (sp + 0x5b0#64) .full (leBytes128 (dualLane sC2 sC2 17)) ∗ ptsTo (sp + 0x5c0#64) .full (leBytes128 (dualLane sC2 sC2 8)) ∗
  ptsTo (sp + 0x5d0#64) .full (leBytes128 (dualLane sC2 sC2 19)) ∗ ptsTo (sp + 0x5e0#64) .full (leBytes128 (dualLane sC2 sC2 9)) ∗
  ptsTo (sp + 0x5f0#64) .full (leBytes128 (dualLane sC2 sC2 14)) ∗ ptsTo (sp + 0x600#64) .full (leBytes128 (dualLane sA2 sB2 1)) ∗
  ptsTo (sp + 0x610#64) .full (leBytes128 (dualLane sC1 sC1 5)) ∗ ptsTo (sp + 0x620#64) .full (leBytes128 (dualLane sC1 sC1 1)) ∗
  ptsTo (sp + 0x630#64) .full (leBytes128 (dualLane sC1 sC1 2)) ∗ ptsTo (sp + 0x640#64) .full (leBytes128 (dualLane sC2 sC2 3)) ∗
  ptsTo (sp + 0x650#64) .full (leBytes128 (dualLane sA2 sB2 17)) ∗ ptsTo (sp + 0x660#64) .full (leBytes128 (dualLane sA2 sB2 19)) ∗
  ptsTo (sp + 0x670#64) .full (leBytes128 (dualLane sA2 sB2 9)) ∗ ptsTo (sp + 0x680#64) .full (leBytes128 (dualLane sA2 sB2 14)) ∗
  ptsTo (sp + 0x690#64) .full (leBytes128 (dualLane sC1 sC1 18)) ∗ ptsTo (sp + 0x6a0#64) .full (leBytes128 (dualLane sC1 sC1 19)) ∗
  ptsTo (sp + 0x6b0#64) .full (leBytes128 (dualLane sC1 sC1 13)) ∗ ptsTo (sp + 0x6c0#64) .full (leBytes128 (dualLane sC1 sC1 8)) ∗
  ptsTo (sp + 0x6d0#64) .full (leBytes128 (dualLane sC1 sC1 14)) ∗ ptsTo (sp + 0x6e0#64) .full (leBytes128 (dualLane sA1 sB1 8)) ∗
  ptsTo (sp + 0x6f0#64) .full (leBytes128 (dualLane sA1 sB1 14)) ∗ ptsTo (sp + 0x700#64) .full (leBytes128 (dualLane sA2 sB2 7)) ∗
  ptsTo (sp + 0x710#64) .full (leBytes128 (dualLane sA2 sB2 3)) ∗ ptsTo (sp + 0x720#64) .full (leBytes128 (dualLane sA1 sB1 7)) ∗
  ptsTo (sp + 0x730#64) .full (leBytes128 (dualLane sA1 sB1 19)) ∗ scratchSlot (sp + 0x740#64) ∗
  ptsTo (sp + 0x750#64) .full (leBytes128 (dualLane sC3 sC3 1)) ∗ ptsTo (sp + 0x760#64) .full (leBytes128 (dualLane sC3 sC3 6)) ∗
  scratchSlot (sp + 0x770#64) ∗ ptsTo (sp + 0x780#64) .full (leBytes128 (dualLane sC3 sC3 7)) ∗
  scratchSlot (sp + 0x790#64) ∗ ptsTo (sp + 0x7a0#64) .full (leBytes128 (dualLane sA3 sB3 1)) ∗
  scratchSlot (sp + 0x7b0#64) ∗ ptsTo (sp + 0x7c0#64) .full (leBytes128 (dualLane sA1 sB1 9)) ∗
  ptsTo (sp + 0x7d0#64) .full (leBytes128 (dualLane sA2 sB2 4)) ∗ ptsTo (sp + 0x7e0#64) .full (leBytes128 (dualLane sA3 sB3 22)) ∗
  ptsTo (sp + 0x7f0#64) .full (leBytes128 (dualLane sA3 sB3 7)) ∗ ptsTo (sp + 0x800#64) .full (leBytes128 (dualLane sA3 sB3 3)) ∗
  ptsTo (sp + 0x810#64) .full (leBytes128 (dualLane sC3 sC3 4)) ∗ ptsTo (sp + 0x820#64) .full (leBytes128 (dualLane sC2 sC2 4)) ∗
  ptsTo (sp + 0x830#64) .full (leBytes128 (dualLane sA3 sB3 8)) ∗ ptsTo (sp + 0x840#64) .full (leBytes128 (dualLane sA3 sB3 9)) ∗
  ptsTo (sp + 0x850#64) .full (leBytes128 (dualLane sC3 sC3 2)) ∗ ptsTo (sp + 0x860#64) .full (leBytes128 (dualLane sA3 sB3 2)) ∗
  ptsTo (sp + 0x870#64) .full (leBytes128 (dualLane sC3 sC3 5)) ∗ ptsTo (sp + 0x880#64) .full (leBytes128 (dualLane sC3 sC3 8)) ∗
  scratchSlot (sp + 0x890#64) ∗ ptsTo (sp + 0x8a0#64) .full (leBytes128 (dualLane sA3 sB3 18)) ∗
  ptsTo (sp + 0x8b0#64) .full (leBytes128 (dualLane sA3 sB3 19)) ∗ ptsTo (sp + 0x8c0#64) .full (leBytes128 (dualLane sA3 sB3 14)) ∗
  scratchSlot (sp + 0x8d0#64) ∗ ptsTo (sp + 0x8e0#64) .full (leBytes128 (dualLane sC3 sC3 9)) ∗
  scratchSlot (sp + 0x8f0#64) ∗ ptsTo (sp + 0x900#64) .full (leBytes128 (dualLane sA3 sB3 23)) ∗
  ptsTo (sp + 0x910#64) .full (leBytes128 (dualLane sA3 sB3 24)) ∗ ptsTo (sp + 0x920#64) .full (leBytes128 (dualLane sA1 sB1 4)) ∗
  ptsTo (sp + 0x930#64) .full (leBytes128 (dualLane sC1 sC1 4)) ∗ ptsTo (sp + 0x940#64) .full (leBytes128 (dualLane sA3 sB3 4))

/-! ## 3. Relocation-Free Straight-Line Sub-Atoms (`+0x42f4 .. +0x56a8`) -/

private theorem fast_slice_eq {xs sub : List (BitVec 8)} {start len : Nat}
    (hlen : AtomSep.Process.fastLenBytes sub = len := by rfl)
    (hm : (AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs)).isSome = true := by rfl) :
    sub = (xs.drop start).take len := by
  cases h : AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs) with
  | none => simp [h] at hm
  | some rem =>
    have hdrop := AtomSep.Process.fastMatchBytes_sound sub h
    rw [AtomSep.Process.fastDropBytes_eq_drop] at hdrop
    rw [AtomSep.Process.fastLenBytes_eq_length] at hlen
    rw [hdrop, ← hlen, List.take_left]

private theorem sponge_memset_hw :
    Arm64.word32OfBytesLE decapsulateNeonAtom.bytes 0x4314 &&& 0xfc000000#32 = 0x94000000#32 := by
  rw [← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]
  rfl

private theorem sponge_norel_win :
    decapsulateNeonAtom.relocs.all (fun r => decide (r.offset < 0x4318 ∨ 0x56a8 ≤ r.offset)) = true := by
  decide

private theorem sponge_norel {start len : Nat}
    (hge : 0x4318 ≤ start := by decide) (hle : start + len ≤ 0x56a8 := by decide) :
    decapsulateNeonAtom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true := by
  have hwin := List.all_eq_true.mp sponge_norel_win
  rw [List.all_eq_true]
  intro r hr
  have h := of_decide_eq_true (hwin r hr)
  exact decide_eq_true (by omega)

private def sheadBytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x42f4 0x20
private def b0Bytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x4318 0x8c
private def b1Bytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x46bc 0xc8
private def b2Bytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x4a9c 0xd0
private def b3Bytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x4e94 0x78
private def b4Bytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x5230 0xb0
private def b5Bytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x5608 0xa0

private noncomputable def checkSlicesSponge (xs : List (BitVec 8)) (pos : Nat) :
    List (Nat × List (BitVec 8)) → Bool
  | [] => true
  | (start, target) :: rest =>
    let xs' := AtomSep.Process.fastDropBytes (start - pos) xs
    (AtomSep.Process.fastMatchBytes target xs').isSome && checkSlicesSponge xs' start rest

private def SlicesMatchSponge (orig : List (BitVec 8)) : List (Nat × List (BitVec 8)) → Prop
  | [] => True
  | (start, target) :: rest =>
    target = (orig.drop start).take target.length ∧ SlicesMatchSponge orig rest

private def slicesSortedSponge (pos : Nat) : List (Nat × List (BitVec 8)) → Bool
  | [] => true
  | (start, _) :: rest => decide (pos ≤ start) && slicesSortedSponge start rest

private theorem checkSlicesSponge_sound :
    ∀ (orig : List (BitVec 8)) (pos : Nat) (slices : List (Nat × List (BitVec 8))),
      slicesSortedSponge pos slices = true →
      checkSlicesSponge (orig.drop pos) pos slices = true →
      SlicesMatchSponge orig slices
  | _, _, [], _, _ => trivial
  | orig, pos, (start, target) :: rest, hsort, hchk => by
    simp only [slicesSortedSponge, Bool.and_eq_true, decide_eq_true_eq] at hsort
    simp only [checkSlicesSponge, Bool.and_eq_true] at hchk
    have hdrop : AtomSep.Process.fastDropBytes (start - pos) (orig.drop pos) = orig.drop start := by
      rw [AtomSep.Process.fastDropBytes_eq_drop, List.drop_drop, Nat.add_sub_cancel' hsort.1]
    refine ⟨?_, ?_⟩
    · have h1 := hchk.1
      rw [hdrop] at h1
      cases hm : AtomSep.Process.fastMatchBytes target (orig.drop start) with
      | none => simp [hm] at h1
      | some rem =>
        have hs := AtomSep.Process.fastMatchBytes_sound target hm
        rw [hs, List.take_left]
    · exact checkSlicesSponge_sound orig start rest hsort.2 (hdrop ▸ hchk.2)

private theorem slice_eq_of_len_sp {orig target : List (BitVec 8)} {start len : Nat}
    (hm : target = (orig.drop start).take target.length)
    (hl : AtomSep.Process.fastLenBytes target = len := by rfl) :
    target = (orig.drop start).take len := by
  rw [AtomSep.Process.fastLenBytes_eq_length] at hl; exact hl ▸ hm

set_option maxRecDepth 8000 in
private theorem sponge_all_slices : SlicesMatchSponge decapsulateNeonAtom.bytes
    [(0x42f4, sheadBytes), (0x4318, b0Bytes), (0x46bc, b1Bytes), (0x4a9c, b2Bytes),
     (0x4e94, b3Bytes), (0x5230, b4Bytes), (0x5608, b5Bytes)] :=
  checkSlicesSponge_sound decapsulateNeonAtom.bytes 0 _ (by decide) rfl

private inductive VerifyBsSp where
  | err
  | ok (bs : List (BitVec 8))

private noncomputable def fastVerifyNoRelSp :
    AtomSep.ObjLink.CodeWordTree → Nat → List (BitVec 8) → VerifyBsSp :=
  @AtomSep.ObjLink.CodeWordTree.rec (fun _ => Nat → List (BitVec 8) → VerifyBsSp)
    (fun span bs => @Bool.rec (fun _ => VerifyBsSp) .err (.ok bs) (Nat.beq span 0))
    (fun w? span bs =>
      @Bool.rec (fun _ => VerifyBsSp) .err
        (@List.rec (BitVec 8) (fun _ => VerifyBsSp) .err
          (fun b0 bs1 _ => @List.rec (BitVec 8) (fun _ => VerifyBsSp) .err
            (fun b1 bs2 _ => @List.rec (BitVec 8) (fun _ => VerifyBsSp) .err
              (fun b2 bs3 _ => @List.rec (BitVec 8) (fun _ => VerifyBsSp) .err
                (fun b3 bs' _ =>
                  @Option.rec (BitVec 32) (fun _ => VerifyBsSp) .err
                    (fun w =>
                      @Bool.rec (fun _ => VerifyBsSp) .err (.ok bs')
                        (Nat.beq
                          (Nat.add b0.toFin.val
                            (Nat.mul 256 (Nat.add b1.toFin.val
                              (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val))))))
                          w.toFin.val))
                    w?) bs3) bs2) bs1) bs)
        (Nat.beq span 1))
    (fun w span bs =>
      @Bool.rec (fun _ => VerifyBsSp) .err
        (@List.rec (BitVec 8) (fun _ => VerifyBsSp) .err
          (fun b0 bs1 _ => @List.rec (BitVec 8) (fun _ => VerifyBsSp) .err
            (fun b1 bs2 _ => @List.rec (BitVec 8) (fun _ => VerifyBsSp) .err
              (fun b2 bs3 _ => @List.rec (BitVec 8) (fun _ => VerifyBsSp) .err
                (fun b3 bs' _ =>
                  @Bool.rec (fun _ => VerifyBsSp) .err (.ok bs')
                    (Nat.beq
                      (Nat.add b0.toFin.val
                        (Nat.mul 256 (Nat.add b1.toFin.val
                          (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val))))))
                      w.toFin.val)) bs3) bs2) bs1) bs)
        (Nat.beq span 1))
    (fun half _ _ ihl ihr span bs =>
      @Bool.rec (fun _ => VerifyBsSp) .err
        (@VerifyBsSp.rec (fun _ => VerifyBsSp) .err (fun bs1 => ihr (Nat.sub span half) bs1) (ihl half bs))
        (Nat.ble half span))

private theorem shift8_or_eq_add_sp (a b : Nat) (hb : b < 256) :
    a <<< 8 ||| b = a * 256 + b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, show a * 256 + b = 2 ^ 8 * a + b by omega,
      Nat.testBit_two_pow_mul_add a (show b < 2 ^ 8 by omega) i]
  by_cases hi : i < 8
  · simp [hi, show ¬(i ≥ 8) by omega]
  · have hb0 : b.testBit i = false := Nat.testBit_lt_two_pow (by
      have hpow : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      omega)
    simp [hi, show i ≥ 8 by omega, hb0]

private theorem fastWordEq_sp (b0 b1 b2 b3 : BitVec 8) (w : BitVec 32) :
    Nat.beq
      (Nat.add b0.toFin.val (Nat.mul 256 (Nat.add b1.toFin.val
        (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val))))))
      w.toFin.val = ((b3 ++ b2 ++ b1 ++ b0) == w) := by
  have hval : (b3 ++ b2 ++ b1 ++ b0).toNat =
      b0.toFin.val + 256 * (b1.toFin.val + 256 * (b2.toFin.val + 256 * b3.toFin.val)) := by
    simp only [BitVec.toNat_append]
    rw [shift8_or_eq_add_sp _ _ b2.isLt, shift8_or_eq_add_sp _ _ b1.isLt, shift8_or_eq_add_sp _ _ b0.isLt]
    change _ = b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)); omega
  change Nat.beq _ w.toNat = ((b3 ++ b2 ++ b1 ++ b0) == w)
  have hbeq : ((b3 ++ b2 ++ b1 ++ b0) == w) = Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat := by
    cases h : ((b3 ++ b2 ++ b1 ++ b0) == w)
    · symm; cases hb : Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat
      · rfl
      · have heq := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true hb); subst heq; simp at h
    · symm; rw [beq_iff_eq] at h; subst h; exact Nat.beq_refl _
  rw [hbeq, hval]; rfl

private theorem fastVerifyNoRelSp_sound :
    ∀ (t : AtomSep.ObjLink.CodeWordTree) (span off : Nat) (bs bs' : List (BitVec 8)),
      fastVerifyNoRelSp t span bs = .ok bs' →
      AtomSep.ObjLink.verifyCodeWordTreeFor AtomSep.ObjLink.arm64RelocArch t span off bs [] = some (bs', [])
  | .empty, 0, _, _, _, h => by cases h; rfl
  | .empty, _ + 1, _, _, _, h => by cases h
  | .leaf _, 0, _, _, _, h => by cases h
  | .leaf _, _ + 2, _, _, _, h => by cases h
  | .leaf w?, 1, off, bs, bs', h => by
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩ <;> try (cases h)
    cases w? with
    | none => cases h
    | some w =>
      change @Bool.rec (fun _ => VerifyBsSp) .err (.ok rest) (Nat.beq _ w.toFin.val) = .ok bs' at h
      rw [fastWordEq_sp] at h
      cases hq : ((b3 ++ b2 ++ b1 ++ b0) == w) <;> simp [hq] at h
      subst h
      unfold AtomSep.ObjLink.verifyCodeWordTreeFor AtomSep.ObjLink.dropRelocsLtFor AtomSep.ObjLink.noRelocAtHeadFor
      simp [hq]
  | .relocLeaf _, 0, _, _, _, h => by cases h
  | .relocLeaf _, _ + 2, _, _, _, h => by cases h
  | .relocLeaf w, 1, _, bs, bs', h => by
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩ <;> try (cases h)
    change @Bool.rec (fun _ => VerifyBsSp) .err (.ok rest) (Nat.beq _ w.toFin.val) = .ok bs' at h
    rw [fastWordEq_sp] at h
    cases hq : ((b3 ++ b2 ++ b1 ++ b0) == w) <;> simp [hq] at h
    subst h
    unfold AtomSep.ObjLink.verifyCodeWordTreeFor
    simp [hq]
  | .branch half l r, span, off, bs, bs', h => by
    change @Bool.rec (fun _ => VerifyBsSp) .err
      (@VerifyBsSp.rec (fun _ => VerifyBsSp) .err (fun bs1 => fastVerifyNoRelSp r (Nat.sub span half) bs1)
        (fastVerifyNoRelSp l half bs)) (Nat.ble half span) = .ok bs' at h
    cases hle : Nat.ble half span
    · rw [hle] at h; cases h
    · rw [hle] at h
      have hle' : half ≤ span := Nat.ble_eq.mp hle
      cases hl : fastVerifyNoRelSp l half bs with
      | err => rw [hl] at h; cases h
      | ok bs1 =>
        rw [hl] at h
        unfold AtomSep.ObjLink.verifyCodeWordTreeFor
        simp only [hle', ↓reduceIte, fastVerifyNoRelSp_sound l half off bs bs1 hl]
        exact fastVerifyNoRelSp_sound r (span - half) (off + 4 * half) bs1 bs' h

private theorem fastVerifyNoRelSpValid_sound
    (tree : AtomSep.ObjLink.CodeWordTree) (atom : AtomSep.ObjLink.CodeAtom) (nWords : Nat)
    (halign : (Nat.max atom.align 4 % 4 == 0) = true)
    (hnorel : atom.relocs = [])
    (h : (@VerifyBsSp.rec (fun _ => Bool) false (fun _ => true)
           (fastVerifyNoRelSp tree nWords atom.bytes)) = true) :
    tree.Valid atom nWords = true := by
  unfold AtomSep.ObjLink.CodeWordTree.Valid AtomSep.ObjLink.CodeWordTree.ValidFor
  change ((Nat.max atom.align 4 % 4 == 0 &&
      AtomSep.ObjLink.relocsSortedFromFor AtomSep.ObjLink.arm64RelocArch 0 atom.relocs &&
      (AtomSep.ObjLink.verifyCodeWordTreeFor AtomSep.ObjLink.arm64RelocArch tree nWords 0
        atom.bytes atom.relocs).isSome) = true)
  cases hv : fastVerifyNoRelSp tree nWords atom.bytes with
  | err => rw [hv] at h; cases h
  | ok bs' =>
    rw [hnorel, fastVerifyNoRelSp_sound tree nWords 0 atom.bytes bs' hv]
    simp_all [AtomSep.ObjLink.relocsSortedFromFor]

local elab "#derive_wtree_norel_sp" id:ident : command => do
  let atomDeclName ← Lean.Elab.Command.liftCoreM (Lean.Elab.realizeGlobalConstNoOverloadWithInfo id)
  let atomExpr := Lean.mkConst atomDeclName
  let (words, rawWords, tExpr, nWords) ← Lean.Elab.Command.liftCoreM do
    Lean.withoutExporting do
      Lean.Meta.MetaM.run' do
        let some res ← AtomSep.SymExecImpl.computeAtomWordTreeFromAtom? atomExpr (minWords := 1)
          | throwError "failed to compute CodeWordTree for `{atomDeclName}`"
        return res
  let env ← Lean.getEnv
  let curNs ← Lean.getCurrNamespace
  let userDeclName := (Lean.privateToUserName? atomDeclName).getD atomDeclName
  let baseFull := curNs ++ Lean.Name.mkSimple userDeclName.getString!
  let defName := Lean.mkPrivateName env (baseFull.appendAfter "_wtree")
  let okName := Lean.mkPrivateName env (baseFull.appendAfter "_wtree_ok")
  let validCall := Lean.mkApp3 (Lean.mkConst ``AtomSep.ObjLink.CodeWordTree.Valid)
    (Lean.mkConst defName) atomExpr (Lean.mkNatLit nWords)
  let okTy := Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one])
    (Lean.mkConst ``Bool) validCall (Lean.mkConst ``Bool.true)
  let okPrf := Lean.mkAppN (Lean.mkConst ``fastVerifyNoRelSpValid_sound)
    #[Lean.mkConst defName, atomExpr, Lean.mkNatLit nWords,
      Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true),
      Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one])
        (Lean.mkApp (Lean.mkConst ``List [Lean.Level.zero]) (Lean.mkConst ``AtomSep.ObjLink.RelocSite))
        (Lean.mkApp (Lean.mkConst ``List.nil [Lean.Level.zero]) (Lean.mkConst ``AtomSep.ObjLink.RelocSite)),
      Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)]
  Lean.Elab.Command.liftCoreM do
    Lean.withExporting (isExporting := false) do
      Lean.addDecl (.defnDecl (Lean.mkDefinitionValEx defName []
        (Lean.mkConst ``AtomSep.ObjLink.CodeWordTree) tExpr (.regular 0) .safe [defName]))
      Lean.enableRealizationsForConst defName
      Lean.Meta.MetaM.run' (Lean.Meta.check okTy)
      Lean.addDecl (.thmDecl { name := okName, levelParams := [], type := okTy, value := okPrf })
      Lean.enableRealizationsForConst okName
      AtomSep.registerCodeWordTreeDecl {
        atomName := atomDeclName
        treeDef := defName
        treeOk := okName
        nWords := nWords
        isPublic := false
      }
    AtomSep.atomWordTreeDataCache.modify fun m => m.insert atomDeclName (some (words, tExpr, nWords))
    AtomSep.SymExecImpl.atomRawWordsCache.modify fun m => m.insert atomDeclName (some rawWords)

private def sheadAtom : AtomSep.ObjLink.CodeAtom := subAtom 343 sheadBytes
private def b0Atom : AtomSep.ObjLink.CodeAtom := subAtom 344 b0Bytes
private def b1Atom : AtomSep.ObjLink.CodeAtom := subAtom 345 b1Bytes
private def b2Atom : AtomSep.ObjLink.CodeAtom := subAtom 346 b2Bytes
private def b3Atom : AtomSep.ObjLink.CodeAtom := subAtom 347 b3Bytes
private def b4Atom : AtomSep.ObjLink.CodeAtom := subAtom 348 b4Bytes
private def b5Atom : AtomSep.ObjLink.CodeAtom := subAtom 349 b5Bytes

#derive_wtree_norel_sp sheadAtom
#derive_wtree_norel_sp b0Atom
#derive_wtree_norel_sp b1Atom
#derive_wtree_norel_sp b2Atom
#derive_wtree_norel_sp b3Atom
#derive_wtree_norel_sp b4Atom
#derive_wtree_norel_sp b5Atom
#derive_ntt_cached_sp sheadAtom
#derive_ntt_cached_sp b0Atom
#derive_ntt_cached_sp b1Atom
#derive_ntt_cached_sp b2Atom
#derive_ntt_cached_sp b3Atom
#derive_ntt_cached_sp b4Atom
#derive_ntt_cached_sp b5Atom

private theorem cal_shead (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢
    CodeAtomLoaded sheadAtom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x42f4#64)) :=
  (decapsCtx_neonCode pl).trans
    (codeAtomLoaded_subslice_noRelocs (idx := 343) (start := 0x42f4) (len := 0x20)
      (slice_eq_of_len_sp sponge_all_slices.1) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide))
private theorem cal_b0 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢
    CodeAtomLoaded b0Atom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x4318#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 344) (start := 0x4318) (len := 0x8c)
    (slice_eq_of_len_sp sponge_all_slices.2.1) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) sponge_norel
private theorem cal_b1 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢
    CodeAtomLoaded b1Atom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x46bc#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 345) (start := 0x46bc) (len := 0xc8)
    (slice_eq_of_len_sp sponge_all_slices.2.2.1) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) sponge_norel
private theorem cal_b2 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢
    CodeAtomLoaded b2Atom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x4a9c#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 346) (start := 0x4a9c) (len := 0xd0)
    (slice_eq_of_len_sp sponge_all_slices.2.2.2.1) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) sponge_norel
private theorem cal_b3 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢
    CodeAtomLoaded b3Atom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x4e94#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 347) (start := 0x4e94) (len := 0x78)
    (slice_eq_of_len_sp sponge_all_slices.2.2.2.2.1) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) sponge_norel
private theorem cal_b4 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢
    CodeAtomLoaded b4Atom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x5230#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 348) (start := 0x5230) (len := 0xb0)
    (slice_eq_of_len_sp sponge_all_slices.2.2.2.2.2.1) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) sponge_norel
private theorem cal_b5 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢
    CodeAtomLoaded b5Atom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x5608#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 349) (start := 0x5608) (len := 0xa0)
    (slice_eq_of_len_sp sponge_all_slices.2.2.2.2.2.2.1) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) sponge_norel

private theorem cst450_bytes_eq : libcrux_ml_kem_cst16_off450Atom.bytes = leBytes128 cst20Vec := by decide
private theorem cst440_bytes_eq : libcrux_ml_kem_cst16_off440Atom.bytes = leBytes128 cst10Vec := by decide
private theorem cst430_bytes_eq : libcrux_ml_kem_cst16_off430Atom.bytes = leBytes128 cst0Vec := by decide

/-! ## 4. Stepping `DEC#0..DEC#5` (`+0x4318 -> +0x59e8`) and Row Header (`+0x42f4 -> +0x59e8`) -/

private theorem split_5d18 (sp : BitVec 64) :
    ptsToUninit (sp + 0x5d18#64) 0xd0 =
      (ptsToUninit (sp + 0x5d18#64) 16 ∗ ptsToUninit ((sp + 0x5d18#64) + 0x10#64) 32 ∗
       ptsToUninit ((sp + 0x5d18#64) + 0x30#64) 32 ∗ ptsToUninit ((sp + 0x5d18#64) + 0x50#64) 32 ∗
       ptsToUninit ((sp + 0x5d18#64) + 0x70#64) 32 ∗ ptsToUninit ((sp + 0x5d18#64) + 0x90#64) 32 ∗
       ptsToUninit ((sp + 0x5d18#64) + 0xb0#64) 32) := by
  let a := sp + 0x5d18#64
  have ao : ∀ (m k : Nat), (a + BitVec.ofNat 64 m) + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (m + k) := by
    intro m k; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  change ptsToUninit a 0xd0 = _
  rw [show (0xd0 : Nat) = 16 + 192 from rfl, ptsToUninit_add (by decide),
      show (192 : Nat) = 32 + 160 from rfl, ptsToUninit_add (by decide), ao 0x10 32,
      show (160 : Nat) = 32 + 128 from rfl, ptsToUninit_add (by decide), ao 0x30 32,
      show (128 : Nat) = 32 + 96 from rfl, ptsToUninit_add (by decide), ao 0x50 32,
      show (96 : Nat) = 32 + 64 from rfl, ptsToUninit_add (by decide), ao 0x70 32]
  conv => lhs; rhs; rhs; rhs; rhs; rhs; arg 2; rw [show (64 : Nat) = 32 + 32 from rfl]
  rw [ptsToUninit_add (by decide), ao 0x90 32]

private theorem reaches_5d18_zero_to_uninit {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ptsToUninit (sp + 0x5d18#64) 0xd0 ∗ R) post) :
    Reaches onExit pc
      ((ptsTo (sp + 0x5d18#64) .full (leBytes128 0#128) ∗
        ptsTo ((sp + 0x5d18#64) + 0x10#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
        ptsTo ((sp + 0x5d18#64) + 0x30#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
        ptsTo ((sp + 0x5d18#64) + 0x50#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
        ptsTo ((sp + 0x5d18#64) + 0x70#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
        ptsTo ((sp + 0x5d18#64) + 0x90#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
        ptsTo ((sp + 0x5d18#64) + 0xb0#64) .full (leBytes128 0#128 ++ leBytes128 0#128)) ∗ R) post := by
  have hz16 : (leBytes128 0#128).length = 16 := AtomSep.length_leBytes128 _
  have hz32 : (leBytes128 0#128 ++ leBytes128 0#128).length = 32 := by simp
  have h1 := AtomSep.stackFrame_ptsTo_to_uninit_len (addr := sp + 0x5d18#64) hz16
  have h2 := AtomSep.stackFrame_ptsTo_to_uninit_len (addr := (sp + 0x5d18#64) + 0x10#64) hz32
  have h3 := AtomSep.stackFrame_ptsTo_to_uninit_len (addr := (sp + 0x5d18#64) + 0x30#64) hz32
  have h4 := AtomSep.stackFrame_ptsTo_to_uninit_len (addr := (sp + 0x5d18#64) + 0x50#64) hz32
  have h5 := AtomSep.stackFrame_ptsTo_to_uninit_len (addr := (sp + 0x5d18#64) + 0x70#64) hz32
  have h6 := AtomSep.stackFrame_ptsTo_to_uninit_len (addr := (sp + 0x5d18#64) + 0x90#64) hz32
  have h7 := AtomSep.stackFrame_ptsTo_to_uninit_len (addr := (sp + 0x5d18#64) + 0xb0#64) hz32
  have hChain := AtomSep.Entails.trans (AtomSep.sepConj_mono h1 (AtomSep.Entails.trans (AtomSep.sepConj_mono h2
    (AtomSep.Entails.trans (AtomSep.sepConj_mono h3 (AtomSep.Entails.trans (AtomSep.sepConj_mono h4
      (AtomSep.Entails.trans (AtomSep.sepConj_mono h5 (AtomSep.Entails.trans (AtomSep.sepConj_mono h6 h7) (AtomSep.bupd_sepConj _ _)))
        (AtomSep.bupd_sepConj _ _))) (AtomSep.bupd_sepConj _ _))) (AtomSep.bupd_sepConj _ _))) (AtomSep.bupd_sepConj _ _)))
    (AtomSep.bupd_sepConj _ _)
  rw [← split_5d18 sp] at hChain
  exact AtomSep.Reaches.bupd_left
    (AtomSep.Entails.trans (AtomSep.sepConj_mono hChain (AtomSep.bupd_intro R)) (AtomSep.bupd_sepConj _ _))
    h

private theorem readReg64_20 (rb : MachineRegs) :
    rb.readReg64 (Arm64.Reg.fromZRBits 20#5) = rb.x20 := rfl

private theorem pad_b0_4 (rho : List (BitVec 8)) {r : Nat} (hr : r < 3) :
    Ntt768SimdBase.simdZip1_2d
      (((Ntt768SimdBase.simdIns8 0#128 0 (BitVec.truncate 8 (BitVec.ofNat 64 r)) ^^^
        160963658725094870944756432904323103#128) &&& cst0Vec) ^^^
        160963658725094870944756432904323103#128)
      (((Ntt768SimdBase.simdIns8 0#128 0 (BitVec.truncate 8 (BitVec.ofNat 64 r)) ^^^
        cst10Vec) &&& cst0Vec) ^^^ cst10Vec) =
      dualLane (colState0 rho r 0) (colState0 rho r 1) 4 := by
  apply ext_lane64 <;> (
    simp [lane64_dualLane, colState0, cst0Vec, cst10Vec,
      shake128InitState_getD rho _ _ (by decide : 4 < 25)]
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> decide)

private theorem pad_b1_4 (rho : List (BitVec 8)) {r : Nat} (hr : r < 3) :
    Ntt768SimdBase.dup2x64 (HookDischarge.CryptoMlKem.Poly.Lane16.lane64
      (((Ntt768SimdBase.simdIns8 0#128 0 (BitVec.truncate 8 (BitVec.ofNat 64 r)) ^^^
        cst20Vec) &&& cst0Vec) ^^^ cst20Vec) ⟨0, by decide⟩) =
      dualLane (colState0 rho r 2) (colState0 rho r 2) 4 := by
  apply ext_lane64 <;> (
    simp [lane64_dualLane, colState0, cst0Vec, cst20Vec,
      shake128InitState_getD rho _ _ (by decide : 4 < 25)]
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> decide)

private theorem pad_b1_5 (rho : List (BitVec 8)) {r : Nat} (hr : r < 3) :
    Ntt768SimdBase.dup2x64 (HookDischarge.CryptoMlKem.Poly.Lane16.lane64
      (((Ntt768SimdBase.simdIns8 0#128 0 (BitVec.truncate 8 (BitVec.ofNat 64 r)) ^^^
        cst20Vec) &&& cst0Vec) ^^^ cst20Vec) ⟨1, by decide⟩) =
      dualLane (colState0 rho r 2) (colState0 rho r 2) 5 := by
  apply ext_lane64 <;> (
    simp [lane64_dualLane, colState0, cst0Vec, cst20Vec,
      shake128InitState_getD rho _ _ (by decide : 5 < 25)]
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> decide)

attribute [local irreducible] seedDupVec dualLane Ntt768SimdBase.simdFneg2d Ntt768SimdBase.dup2x64

set_option maxHeartbeats 800000 in
private theorem step_sponge_body {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {r : Nat} {rho : List (BitVec 8)}
    (f0 f1 : Nat → BitVec 128) {Q : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hr : r < 3)
    (hrb : rb.sp = sp ∧ rb.x19 = 544#64 ∧ rb.x20 = BitVec.ofNat 64 r ∧
      rb.x21 = pl.atomAddr keccakRcAtom.id ∧ rb.x22 = pl.atomAddr zetasAtom.id ∧
      rb.x23 = (sp + 0x5160#64) + 11#64 ∧ rb.x24 = sp + 0x16b0#64 ∧
      rb.x25 = sp + 0x5268#64 ∧ rb.x26 = 256#64 ∧ rb.x27 = sp + 0x4b60#64 ∧
      rb.x28 = sp + 0x5160#64 ∧ rb.x29 = sp + 0x6500#64)
    (hcont : ∀ (rbEnd : MachineRegs),
      let sA1 := keccakF1600 (colState0 rho r 0)
      let sB1 := keccakF1600 (colState0 rho r 1)
      let sC1 := keccakF1600 (colState0 rho r 2)
      let sA2 := keccakF1600 sA1; let sB2 := keccakF1600 sB1; let sC2 := keccakF1600 sC1
      let sA3 := keccakF1600 sA2; let sB3 := keccakF1600 sB2; let sC3 := keccakF1600 sC2
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x59e8#64)
        (Decaps768LoadedCtx pl ∗ regsOwn (sponge6ExitRegs rbEnd pl sp r sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3) ∗
          decapsSampleConstKeep sp rho ∗ sponge6ExitStack sp sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 ∗
          ptsToUninit (sp + 0x5d18#64) 0xd0 ∗ Q) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x4318#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ decapsSampleConstKeep sp rho ∗
        rawSlots16 sp 16 f0 15 ∗ rawSlots16 sp 38 f1 111 ∗
        ptsToUninit (sp + 0x5d18#64) 0xd0 ∗ Q) post := by
  rcases hrb with ⟨hsp_r, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29⟩
  rw [show rb = { rb with
      sp := sp, x19 := 544#64, x20 := BitVec.ofNat 64 r, x21 := pl.atomAddr keccakRcAtom.id,
      x22 := pl.atomAddr zetasAtom.id, x23 := (sp + 0x5160#64) + 11#64, x24 := sp + 0x16b0#64,
      x25 := sp + 0x5268#64, x26 := 256#64, x27 := sp + 0x4b60#64, x28 := sp + 0x5160#64,
      x29 := sp + 0x6500#64 }
    by cases rb; simp_all]
  refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ (dup_decaps_ctx (decaps_ctx_rc pl))) ?_
  rw [AtomSep.sepConj_assoc]
  refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ (dup_decaps_ctx (decapsCtx_neonCode pl))) ?_
  rw [AtomSep.sepConj_comm (Decaps768LoadedCtx pl) (CodeAtomLoaded decapsulateNeonAtom pl), AtomSep.sepConj_assoc]
  unfold decapsSampleConstKeep rhoDupSlots
  rw [cst450_bytes_eq, cst440_bytes_eq, cst430_bytes_eq]
  dsimp only [rawSlots16, Nat.reduceMul, Nat.reduceAdd]; simp only [AtomSep.sepConj_emp]
  -- 1. B0 + DEC#0
  refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ (by
    conv => lhs; rw [AtomSep.pers_dup (CodeAtomLoaded decapsulateNeonAtom pl)]
    exact AtomSep.sepConj_mono_right _ (cal_b0 pl))) ?_
  rw [AtomSep.sepConj_assoc, show pl.atomAddr decapsulateNeonAtom.id + 0x4318#64 =
    (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x4318#64)).atomAddr b0Atom.id from rfl]
  fast_sponge_focus_offs sp [0xd0, 0x1f0, 0x200, 0x210, 0x220, 0x230, 0x720, 0x7c0, 0x8f0, 0x920]
  intro R_bg0 hR_bg0; fast_ntt768_nolatch to 0x8c
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; subst hR_bg0
  rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x4318#64)).atomAddr b0Atom.id + 0x8c#64 =
    pl.atomAddr decapsulateNeonAtom.id + 0x43a4#64 by
      change (pl.atomAddr decapsulateNeonAtom.id + 0x4318#64) + 0x8c#64 = _; rw [BitVec.add_assoc]; rfl]
  decaps_sponge_step_loop step_dec0_loop dec0Regs dec0EntryStack pl sp (colState0 rho r 0) (colState0 rho r 1) hsp
  · intro rbS0
    generalize hsA1 : keccakF1600 (colState0 rho r 0) = sA1
    generalize hsB1 : keccakF1600 (colState0 rho r 1) = sB1
    dsimp only [dec0Regs, dec0ExitStack]; sponge_open_scratches_fast
    -- 2. B1 + DEC#1
    refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ (by
      conv => lhs; rw [AtomSep.pers_dup (CodeAtomLoaded decapsulateNeonAtom pl)]
      exact AtomSep.sepConj_mono_right _ (cal_b1 pl))) ?_
    rw [AtomSep.sepConj_assoc, show pl.atomAddr decapsulateNeonAtom.id + 0x46bc#64 =
      (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x46bc#64)).atomAddr b1Atom.id from rfl]
    fast_sponge_focus_offs sp [0xc0, 0x1f0, 0x200, 0x210, 0x220, 0x230, 0x3e0, 0x3f0, 0x400, 0x410, 0x420, 0x430, 0x440, 0x450, 0x460, 0x470, 0x480, 0x490, 0x4a0, 0x4b0, 0x4c0, 0x580, 0x6e0, 0x6f0, 0x730, 0x7e0, 0x8f0, 0x900, 0x910, 0x930]
    intro R_bg1 hR_bg1; fast_ntt768_nolatch to 0xc8
    refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; subst hR_bg1
    rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x46bc#64)).atomAddr b1Atom.id + 0xc8#64 =
      pl.atomAddr decapsulateNeonAtom.id + 0x4784#64 by
        change (pl.atomAddr decapsulateNeonAtom.id + 0x46bc#64) + 0xc8#64 = _; rw [BitVec.add_assoc]; rfl]
    decaps_sponge_step_loop step_dec1_loop dec1Regs dec1EntryStack pl sp (colState0 rho r 2) (colState0 rho r 2) hsp
    · intro rbS1
      generalize hsC1 : keccakF1600 (colState0 rho r 2) = sC1
      dsimp only [dec1Regs, dec1ExitStack]; sponge_open_scratches_fast
      -- 3. B2 + DEC#2
      rw [split_5d18 sp]
      refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ (by
        conv => lhs; rw [AtomSep.pers_dup (CodeAtomLoaded decapsulateNeonAtom pl)]
        exact AtomSep.sepConj_mono_right _ (cal_b2 pl))) ?_
      rw [AtomSep.sepConj_assoc, show pl.atomAddr decapsulateNeonAtom.id + 0x4a9c#64 =
        (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x4a9c#64)).atomAddr b2Atom.id from rfl]
      fast_sponge_focus_offs sp [0xb8, 0x320, 0x330, 0x340, 0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x3f0, 0x400, 0x410, 0x420, 0x430, 0x440, 0x450, 0x460, 0x470, 0x480, 0x490, 0x4a0, 0x4b0, 0x4c0, 0x580, 0x590, 0x5a0, 0x690, 0x6a0, 0x6b0, 0x6c0, 0x6d0, 0x6e0, 0x6f0, 0x700, 0x710, 0x720, 0x730, 0x7c0, 0x7d0, 0x7e0, 0x8d0, 0x8f0, 0x900, 0x910, 0x920, 0x5d18]
      intro R_bg2 hR_bg2; fast_ntt768_nolatch to 0xd0
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
      rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x4a9c#64)).atomAddr b2Atom.id + 0xd0#64 =
        pl.atomAddr decapsulateNeonAtom.id + 0x4b6c#64 by
          change (pl.atomAddr decapsulateNeonAtom.id + 0x4a9c#64) + 0xd0#64 = _; rw [BitVec.add_assoc]; rfl]
      refine Reaches.mono_pre (by sep_perm) (reaches_5d18_zero_to_uninit (sp := sp) ?_)
      subst hR_bg2
      decaps_sponge_step_loop step_dec2_loop dec2Regs dec2EntryStack pl sp sA1 sB1 hsp
      intro rbS2
      generalize hsA2 : keccakF1600 sA1 = sA2; generalize hsB2 : keccakF1600 sB1 = sB2
      dsimp only [dec2Regs, dec2ExitStack]; sponge_open_scratches_fast
      -- 4. B3 + DEC#3
      refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ (by
        conv => lhs; rw [AtomSep.pers_dup (CodeAtomLoaded decapsulateNeonAtom pl)]
        exact AtomSep.sepConj_mono_right _ (cal_b3 pl))) ?_
      rw [AtomSep.sepConj_assoc, show pl.atomAddr decapsulateNeonAtom.id + 0x4e94#64 =
        (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x4e94#64)).atomAddr b3Atom.id from rfl]
      fast_sponge_focus_offs sp [0x1e0, 0x260, 0x270, 0x280, 0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x300, 0x310, 0x650, 0x660, 0x670, 0x680, 0x700, 0x710, 0x7a0, 0x7d0, 0x7f0, 0x860]
      intro R_bg3 hR_bg3; fast_ntt768_nolatch to 0x78
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; subst hR_bg3
      rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x4e94#64)).atomAddr b3Atom.id + 0x78#64 =
        pl.atomAddr decapsulateNeonAtom.id + 0x4f0c#64 by
          change (pl.atomAddr decapsulateNeonAtom.id + 0x4e94#64) + 0x78#64 = _; rw [BitVec.add_assoc]; rfl]
      decaps_sponge_step_loop step_dec3_loop dec3Regs dec3EntryStack pl sp sA2 sB2 hsp
      intro rbS3
      generalize hsA3 : keccakF1600 sA2 = sA3; generalize hsB3 : keccakF1600 sB2 = sB3
      dsimp only [dec3Regs, dec3ExitStack]; sponge_open_scratches_fast
      -- 5. B4 + DEC#4
      refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ (by
        conv => lhs; rw [AtomSep.pers_dup (CodeAtomLoaded decapsulateNeonAtom pl)]
        exact AtomSep.sepConj_mono_right _ (cal_b4 pl))) ?_
      rw [AtomSep.sepConj_assoc, show pl.atomAddr decapsulateNeonAtom.id + 0x5230#64 =
        (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x5230#64)).atomAddr b4Atom.id from rfl]
      fast_sponge_focus_offs sp [0x320, 0x330, 0x340, 0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x4d0, 0x4e0, 0x4f0, 0x500, 0x510, 0x520, 0x530, 0x540, 0x550, 0x560, 0x570, 0x580, 0x590, 0x5a0, 0x610, 0x620, 0x630, 0x640, 0x690, 0x6a0, 0x6b0, 0x6c0, 0x6d0, 0x7e0, 0x820, 0x830, 0x840, 0x8a0, 0x8b0, 0x8c0, 0x8d0, 0x8f0, 0x900, 0x910, 0x930, 0x940]
      intro R_bg4 hR_bg4; fast_ntt768_nolatch to 0xb0
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; subst hR_bg4
      rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x5230#64)).atomAddr b4Atom.id + 0xb0#64 =
        pl.atomAddr decapsulateNeonAtom.id + 0x52e0#64 by
          change (pl.atomAddr decapsulateNeonAtom.id + 0x5230#64) + 0xb0#64 = _; rw [BitVec.add_assoc]; rfl]
      decaps_sponge_step_loop step_dec4_loop dec4Regs dec4EntryStack pl sp sC1 sC1 hsp
      intro rbS4
      generalize hsC2 : keccakF1600 sC1 = sC2
      dsimp only [dec4Regs, dec4ExitStack]; sponge_open_scratches_fast
      -- 6. B5 + DEC#5
      refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ (by
        conv => lhs; rw [AtomSep.pers_dup (CodeAtomLoaded decapsulateNeonAtom pl)]
        exact AtomSep.sepConj_mono_right _ (cal_b5 pl))) ?_
      rw [AtomSep.sepConj_assoc, show pl.atomAddr decapsulateNeonAtom.id + 0x5608#64 =
        (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x5608#64)).atomAddr b5Atom.id from rfl]
      fast_sponge_focus_offs sp [0x100, 0x110, 0x120, 0x130, 0x140, 0x150, 0x160, 0x170, 0x180, 0x190, 0x1a0, 0x1b0, 0x1c0, 0x1d0, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x640, 0x750, 0x760, 0x780, 0x810, 0x820, 0x850, 0x870, 0x880, 0x8e0]
      intro R_bg5 hR_bg5; fast_ntt768_nolatch to 0xa0
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; subst hR_bg5
      rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x5608#64)).atomAddr b5Atom.id + 0xa0#64 =
        pl.atomAddr decapsulateNeonAtom.id + 0x56a8#64 by
          change (pl.atomAddr decapsulateNeonAtom.id + 0x5608#64) + 0xa0#64 = _; rw [BitVec.add_assoc]; rfl]
      decaps_sponge_step_loop step_dec5_loop dec5Regs dec5EntryStack pl sp sC2 sC2 hsp
      intro rbS5
      generalize hsC3 : keccakF1600 sC2 = sC3
      dsimp only [dec5Regs, dec5ExitStack]
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
      fast_sponge_match_exit sp sponge6ExitStack (fun rbAct =>
        Decaps768LoadedCtx pl ∗
        regsOwn (sponge6ExitRegs rbAct pl sp r sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3) ∗
        (ptsToUninit (sp + 0xb0#64) 8 ∗ ptsTo (sp + 0xb8#64) .full (leBytes64 (sp + 0x5d18#64)) ∗
         ptsTo (sp + 0xc0#64) .full (leBytes128 cst20Vec) ∗ ptsTo (sp + 0xd0#64) .full (leBytes128 cst10Vec) ∗
         ptsToUninit (sp + 0xe0#64) 8 ∗ ptsTo (sp + 0xe8#64) .full (leBytes64 ((sp + 0x5800#64) + 11#64)) ∗
         ptsTo (sp + 0xf0#64) .full (leBytes64 (sp + 0x34d0#64)) ∗ ptsTo (sp + 0xf8#64) .full (leBytes64 (sp + 0x5908#64)) ∗
         ptsTo (sp + 0x1f0#64) .full (leBytes128 cst0Vec) ∗
         (ptsTo (sp + 0x200#64) .full (leBytes128 (seedDupVec rho 3)) ∗ ptsTo (sp + 0x210#64) .full (leBytes128 (seedDupVec rho 2)) ∗
          ptsTo (sp + 0x220#64) .full (leBytes128 (seedDupVec rho 1)) ∗ ptsTo (sp + 0x230#64) .full (leBytes128 (seedDupVec rho 0)))) ∗
        sponge6ExitStack sp sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 ∗
        ptsToUninit (sp + 0x5d18#64) 0xd0 ∗ Q)
      grab_regs_own rbFinal
      have hfin := hcont rbFinal
      dsimp only at hfin
      rw [hsA1] at hfin; rw [hsB1] at hfin; rw [hsC1] at hfin
      rw [hsA2] at hfin; rw [hsB2] at hfin; rw [hsC2] at hfin
      rw [hsA3] at hfin; rw [hsB3] at hfin; rw [hsC3] at hfin
      unfold decapsSampleConstKeep rhoDupSlots at hfin
      rw [cst450_bytes_eq, cst440_bytes_eq, cst430_bytes_eq] at hfin
      refine Reaches.mono_pre (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_left _
        (regsOwn_entails_of_eq (sponge6ExitRegs_idem _ pl sp r sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3).symm))) hfin
    all_goals first
      | exact seedDupVec_eq_dualLane rho r 2 2 _ (by decide)
      | (try rw [show HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0#16 = 0#128 by decide]
         exact zero_eq_dualLane_colState0 rho r 2 2 _ (by decide) (by decide) (by decide))
      | (try rw [show HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0#16 = 0#128 by decide]
         exact fneg0_eq_dualLane_colState0 rho r 2 2)
      | (try rw [show HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0#16 = 0#128 by decide]
         repeat rw [readReg64_20]; dsimp only []
         first | exact pad_b1_4 rho hr | exact pad_b1_5 rho hr)
  all_goals first
    | exact seedDupVec_eq_dualLane rho r 0 1 _ (by decide)
    | (try rw [show HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0#16 = 0#128 by decide]
       exact zero_eq_dualLane_colState0 rho r 0 1 _ (by decide) (by decide) (by decide))
    | (try rw [show HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0#16 = 0#128 by decide]
       exact fneg0_eq_dualLane_colState0 rho r 0 1)
    | (try rw [show HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0#16 = 0#128 by decide]
       repeat rw [readReg64_20]; dsimp only []; exact pad_b0_4 rho hr)

private theorem packHalfwordsLE_replicate_zero :
    ∀ n : Nat, packHalfwordsLE (List.replicate n 0#16) = List.replicate (2 * n) 0#8
  | 0 => rfl
  | n + 1 => by
    simp only [List.replicate_succ, packHalfwordsLE, List.map_cons, List.flatten_cons,
      List.cons_append, List.nil_append, Nat.mul_add, Nat.mul_one]
    exact congrArg (0#8 :: 0#8 :: ·) (packHalfwordsLE_replicate_zero n)

private theorem zero1632_split (sp : BitVec 64) :
    ptsTo (sp + 0x16b0#64) .full (List.replicate 1632 ((0#64).truncate 8)) =
      (ptsTo (sp + 0x16b0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
       ptsTo (sp + 0x18d0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
       ptsTo (sp + 0x1af0#64) .full (packHalfwordsLE (List.replicate 272 0#16))) := by
  have hz544 : List.replicate 544 (0#8 : BitVec 8) = packHalfwordsLE (List.replicate 272 0#16) :=
    (packHalfwordsLE_replicate_zero 272).symm
  change ptsTo (sp + 0x16b0#64) .full (List.replicate 1632 0#8) = _
  rw [show List.replicate 1632 0#8 =
        List.replicate 544 0#8 ++ (List.replicate 544 0#8 ++ List.replicate 544 0#8) by
        rw [List.replicate_append_replicate, List.replicate_append_replicate],
      ptsTo_append (by simp), ptsTo_append (by simp)]
  simp only [List.length_replicate]; rw [hz544]
  rw [show (sp + 0x16b0#64) + BitVec.ofNat 64 544 = sp + 0x18d0#64 by rw [BitVec.add_assoc]; rfl,
      show (sp + 0x18d0#64) + BitVec.ofNat 64 544 = sp + 0x1af0#64 by rw [BitVec.add_assoc]; rfl]

/-- Full row-sponge theorem (`+0x42f4 -> +0x59e8`) for row `r < 3`. -/
theorem step_sample_sponge6 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (rbP : MachineRegs) {sp : BitVec 64} {r : Nat}
    {rho : List (BitVec 8)} {Q : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6560 ≤ 2 ^ 64)
    (hr : r < 3) (hrho : rho.length = 32)
    (hcont : ∀ (rbEnd : MachineRegs),
      let sA1 := sAbs rho r 0; let sB1 := sAbs rho r 1; let sC1 := sAbs rho r 2
      let sA2 := keccakF1600 sA1; let sB2 := keccakF1600 sB1; let sC2 := keccakF1600 sC1
      let sA3 := keccakF1600 sA2; let sB3 := keccakF1600 sB2; let sC3 := keccakF1600 sC2
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x59e8#64)
        (Decaps768LoadedCtx pl ∗ regsOwn (sponge6ExitRegs rbEnd pl sp r sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3) ∗
          decapsSampleConstKeep sp rho ∗ sponge6ExitStack sp sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 ∗
          ptsTo (sp + 0x16b0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
          ptsTo (sp + 0x18d0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
          ptsTo (sp + 0x1af0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
          ptsTo (sp + 0x4b60#64) .full (leBytes64 0#64) ∗
          ptsTo (sp + 0x4b68#64) .full (leBytes64 0#64) ∗
          ptsTo (sp + 0x4b70#64) .full (leBytes64 0#64) ∗
          ptsToUninit (sp + 0x5800#64) 0x5e8 ∗ Q) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x42f4#64)
      (Decaps768LoadedCtx pl ∗ regsOwn (decapsOuterRegs rbP pl sp (BitVec.ofNat 64 r)) ∗
        decapsSampleConstSlots sp rho ∗ ptsToUninit (sp + 0x260#64) 0x6f0 ∗
        ptsToUninit (sp + 0x16b0#64) 0x660 ∗ ptsToUninit (sp + 0x4b60#64) 0x18 ∗
        ptsToUninit (sp + 0x5800#64) 0x5e8 ∗ Q) post := by
  have hu_5800 : ptsToUninit (sp + 0x5800#64) 0x5e8 =
      (ptsToUninit (sp + 0x5800#64) 0x518 ∗ ptsToUninit (sp + 0x5d18#64) 0xd0) := by
    rw [show (0x5e8 : Nat) = 0x518 + 0xd0 from rfl, ptsToUninit_add (by decide),
        show (sp + 0x5800#64) + BitVec.ofNat 64 0x518 = sp + 0x5d18#64 by rw [BitVec.add_assoc]; rfl]
  have hu_4b60 : ptsToUninit (sp + 0x4b60#64) 0x18 =
      (ptsToUninit (sp + 0x4b60#64) 16 ∗ ptsToUninit (sp + 0x4b70#64) 8) := by
    rw [show (0x18 : Nat) = 16 + 8 from rfl, ptsToUninit_add (by decide),
        show (sp + 0x4b60#64) + BitVec.ofNat 64 16 = sp + 0x4b70#64 by rw [BitVec.add_assoc]; rfl]
  rw [hu_5800, hu_4b60]; dsimp only [decapsOuterRegs]
  refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ (dup_decaps_ctx (cal_shead pl))) ?_
  rw [AtomSep.sepConj_comm (Decaps768LoadedCtx pl) (CodeAtomLoaded _ _), AtomSep.sepConj_assoc,
      show pl.atomAddr decapsulateNeonAtom.id + 0x42f4#64 =
        (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x42f4#64)).atomAddr sheadAtom.id from rfl]
  fast_ntt768_nolatch to 0x20
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
  rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x42f4#64)).atomAddr sheadAtom.id + 0x20#64 =
    pl.atomAddr decapsulateNeonAtom.id + 0x4314#64 by
      change (pl.atomAddr decapsulateNeonAtom.id + 0x42f4#64) + 0x20#64 = _; rw [BitVec.add_assoc]; rfl]
  have hx0_16b0 : (sp + 4096#64) + 1712#64 = sp + 0x16b0#64 := by
    rw [BitVec.add_assoc]; rfl
  have hb_16b0 : (sp + 0x16b0#64).toNat + 1632 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (0x16b0#64 : BitVec 64).toNat = 5808 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  rw [hx0_16b0]
  grab_regs_own rbPreMs
  refine Reaches.mono_pre
    (P' := Decaps768LoadedCtx pl ∗ regsOwn rbPreMs ∗ StackBelow rbPreMs.sp 0 ∗
      ptsToUninit rbPreMs.x0 rbPreMs.x2.toNat ∗
      (decapsSampleConstSlots sp rho ∗ ptsToUninit (sp + 0x260#64) 0x6f0 ∗
       ptsTo (sp + 0x4b60#64) .full (leBytes128 0#128) ∗ ptsTo (sp + 0x4b70#64) .full (leBytes64 0#64) ∗
       ptsToUninit (sp + 0x5800#64) 0x518 ∗ ptsToUninit (sp + 0x5d18#64) 0xd0 ∗ Q))
    (by
      rw [AtomSep.stackBelow_zero]
      change _ ⊢ Decaps768LoadedCtx pl ∗ regsOwn rbPreMs ∗ AtomSep.emp ∗ ptsToUninit (sp + 0x16b0#64) 0x660 ∗ _
      sep_perm)
    (step_decaps_memset_uninit (off := 0x4314) (nextOff := 0x4318) (cap := 0) hpl
      (hw := sponge_memset_hw) (hrel := rfl)
      (hsp := hsp) (hdst_bnd := hb_16b0)
      (hcont := fun rbPostMs hcs _ => ?_))
  rw [AtomSep.stackBelow_zero, AtomSep.emp_sepConj]
  dsimp +zetaDelta only [] at hcs ⊢
  change Reaches onExit _ (Decaps768LoadedCtx pl ∗ regsOwn rbPostMs ∗
    ptsTo (sp + 0x16b0#64) .full (List.replicate 1632 ((0#64).truncate 8)) ∗ _) post
  have hz4b60 : ptsTo (sp + 0x4b60#64) .full (leBytes128 0#128) =
      (ptsTo (sp + 0x4b60#64) .full (leBytes64 0#64) ∗ ptsTo (sp + 0x4b68#64) .full (leBytes64 0#64)) := by
    rw [show leBytes128 0#128 = leBytes64 0#64 ++ leBytes64 0#64 by decide,
        ptsTo_append (by simp), AtomSep.Pure.leBytes64_length,
        show (sp + 0x4b60#64) + BitVec.ofNat 64 8 = sp + 0x4b68#64 by rw [BitVec.add_assoc]; rfl]
  sep_rw [zero1632_split sp, hz4b60]; unfold decapsSampleConstSlots
  refine Reaches.mono_pre ((by sep_perm) : _ ⊢
    ptsToUninit (sp + BitVec.ofNat 64 (16 * 16)) (16 * 15) ∗
      (ptsToUninit (sp + BitVec.ofNat 64 (16 * 38)) (16 * 111) ∗
       (Decaps768LoadedCtx pl ∗ regsOwn rbPostMs ∗ decapsSampleConstKeep sp rho ∗
        ptsToUninit (sp + 0x5d18#64) 0xd0 ∗
        (ptsTo (sp + 0x16b0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
         ptsTo (sp + 0x18d0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
         ptsTo (sp + 0x1af0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
         ptsTo (sp + 0x4b60#64) .full (leBytes64 0#64) ∗ ptsTo (sp + 0x4b68#64) .full (leBytes64 0#64) ∗
         ptsTo (sp + 0x4b70#64) .full (leBytes64 0#64) ∗ ptsToUninit (sp + 0x5800#64) 0x518 ∗ Q)))) ?_
  refine materialize_rawSlots16 sp 16 15 (by decide) fun f0 => ?_
  rw [← AtomSep.sepConj_assoc, AtomSep.sepConj_comm (rawSlots16 _ _ _ _) _, AtomSep.sepConj_assoc]
  refine materialize_rawSlots16 sp 38 111 (by decide) fun f1 => ?_
  refine Reaches.mono_pre (by sep_perm)
    (step_sponge_body (rho := rho)
      (Q := ptsTo (sp + 0x16b0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
        ptsTo (sp + 0x18d0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
        ptsTo (sp + 0x1af0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
        ptsTo (sp + 0x4b60#64) .full (leBytes64 0#64) ∗ ptsTo (sp + 0x4b68#64) .full (leBytes64 0#64) ∗
        ptsTo (sp + 0x4b70#64) .full (leBytes64 0#64) ∗ ptsToUninit (sp + 0x5800#64) 0x518 ∗ Q)
      rbPostMs f0 f1 hsp hr
      ⟨hcs.sp_eq, hcs.x19_eq, hcs.x20_eq, hcs.x21_eq, hcs.x22_eq,
       hcs.x23_eq, hcs.x24_eq, hcs.x25_eq, hcs.x26_eq, hcs.x27_eq,
       hcs.x28_eq, hcs.x29_eq⟩
      fun rbEnd => ?_)
  dsimp only
  have heqA : keccakF1600 (colState0 rho r 0) = sAbs rho r 0 := (keccakAbsorb_shake128_seed34 hrho (BitVec.ofNat 8 r) 0#8).symm
  have heqB : keccakF1600 (colState0 rho r 1) = sAbs rho r 1 := (keccakAbsorb_shake128_seed34 hrho (BitVec.ofNat 8 r) 1#8).symm
  have heqC : keccakF1600 (colState0 rho r 2) = sAbs rho r 2 := (keccakAbsorb_shake128_seed34 hrho (BitVec.ofNat 8 r) 2#8).symm
  rw [heqA, heqB, heqC]
  refine Reaches.mono_pre ?_ (hcont rbEnd)
  sep_rw [← hu_5800]; sep_perm

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttSponge
