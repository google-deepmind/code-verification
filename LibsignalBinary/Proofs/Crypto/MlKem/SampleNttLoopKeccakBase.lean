/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib.Arm64

/-!
# Shared 24-Round Dual-Lane `Keccak-f[1600]` Loop Driver & Spatial Matchers (`SampleNttLoopKeccakBase`)

Provides `scratchSlot`, the generic 24-round loop induction driver `step_keccak24_rounds`,
sub-atom parent lifting `step_keccak_parent_lift`, and `O(N)` leaf-level spatial tactics
(`keccak_open_scratches`, `keccak_match_state`) that never unfold `CodeAtomLoaded` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase

open Arm64 (leBytes64 leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp Entails MachineRegs Reaches regsOwn ptsTo)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakRoundConstants keccakF1600Round keccakF1600
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane64 lane64_pack2x64
)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (
  ext_lane64 lane64_xor lane64_and lane64_not
  lane64_simdAdd2d lane64_simdShl2d lane64_simdUsra2d
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom shiftPl)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  keccakRcAtom dualLane lane64_dualLane ld1r_2d_pack
)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs (
  keccakRoundFrom keccakRoundFrom_zero keccakRoundFrom_24 keccakRoundFrom_step roData_keccakRc_ptsTo
  bv64_xor_left_comm lane64_or
  rot64_1 rot64_2 rot64_3 rot64_6 rot64_8 rot64_10 rot64_14 rot64_15
  rot64_18 rot64_20 rot64_21 rot64_25 rot64_27 rot64_28 rot64_36 rot64_39
  rot64_41 rot64_43 rot64_44 rot64_45 rot64_55 rot64_56 rot64_61 rot64_62
  keccakF1600Round_getD_0 keccakF1600Round_getD_1 keccakF1600Round_getD_2
  keccakF1600Round_getD_3 keccakF1600Round_getD_4 keccakF1600Round_getD_5
  keccakF1600Round_getD_6 keccakF1600Round_getD_7 keccakF1600Round_getD_8
  keccakF1600Round_getD_9 keccakF1600Round_getD_10 keccakF1600Round_getD_11
  keccakF1600Round_getD_12 keccakF1600Round_getD_13 keccakF1600Round_getD_14
  keccakF1600Round_getD_15 keccakF1600Round_getD_16 keccakF1600Round_getD_17
  keccakF1600Round_getD_18 keccakF1600Round_getD_19 keccakF1600Round_getD_20
  keccakF1600Round_getD_21 keccakF1600Round_getD_22 keccakF1600Round_getD_23
  keccakF1600Round_getD_24
)

/-! ## 1. 16-Byte Scratch Stack Slot Predicate & Leaf Rewrites -/

/-- Existentially quantified 16-byte stack spill slot (`∃ₛ v : BitVec 128, ptsTo addr .full (leBytes128 v)`). -/
@[expose] def scratchSlot (addr : BitVec 64) : SepProp :=
  ∃ₛ v : BitVec 128, ptsTo addr .full (leBytes128 v)

theorem ptsTo_to_scratchSlot (addr : BitVec 64) (v : BitVec 128) :
    ptsTo addr .full (leBytes128 v) ⊢ scratchSlot addr :=
  AtomSep.sepExists_intro (fun y => ptsTo addr .full (leBytes128 y)) v

theorem ptsTo16_to_scratchSlot {addr : BitVec 64} {bs : List (BitVec 8)} (h : bs.length = 16) :
    ptsTo addr .full bs ⊢ scratchSlot addr := by
  have heq : bs = leBytes128 (word128OfBytesLE bs 0) := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
      List.take_of_length_le (by omega)]
  rw [heq]
  exact ptsTo_to_scratchSlot addr (word128OfBytesLE bs 0)

theorem scratchSlot_to_ptsTo16 (addr : BitVec 64) :
    scratchSlot addr ⊢ ∃ₛ bs : List (BitVec 8), ⌜bs.length = 16⌝ ∗ ptsTo addr .full bs := by
  unfold scratchSlot
  refine AtomSep.sepExists_elim fun v => ?_
  refine AtomSep.Entails.trans ?_
    (AtomSep.sepExists_intro
      (fun bs => ⌜bs.length = 16⌝ ∗ ptsTo addr .full bs) (leBytes128 v))
  exact AtomSep.pure_sepConj_intro_left (AtomSep.length_leBytes128 v) (Entails.refl _)

theorem regsOwn_entails_of_eq {r1 r2 : MachineRegs} (h : r1 = r2) :
    regsOwn r1 ⊢ regsOwn r2 := by
  subst h; exact Entails.refl _

theorem ptsTo_leBytes128_eq (addr : BitVec 64) {a b : BitVec 128} (h : a = b) :
    ptsTo addr .full (leBytes128 a) ⊢ ptsTo addr .full (leBytes128 b) := by
  subst h; exact Entails.refl _

theorem drop_discarded_ptsTo (addr : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo addr .discarded bs ⊢ AtomSep.emp := by
  sep_perm

theorem pull_exists_left {P Q : SepProp} {P' : BitVec 128 → SepProp}
    (h : P ⊢ ∃ₛ v : BitVec 128, P' v) :
    P ∗ Q ⊢ ∃ₛ v : BitVec 128, P' v ∗ Q := by
  refine Entails.trans (AtomSep.sepConj_mono h (Entails.refl Q)) ?_
  rw [AtomSep.sepExists_sepConj_left P' Q]
  exact Entails.refl _

theorem pull_exists_right {P Q : SepProp} {Q' : BitVec 128 → SepProp}
    (h : Q ⊢ ∃ₛ v : BitVec 128, Q' v) :
    P ∗ Q ⊢ ∃ₛ v : BitVec 128, P ∗ Q' v := by
  refine Entails.trans (AtomSep.sepConj_mono (Entails.refl P) h) ?_
  have heq : (P ∗ ∃ₛ v : BitVec 128, Q' v) = (∃ₛ v : BitVec 128, P ∗ Q' v) := by
    rw [AtomSep.sepConj_comm P, AtomSep.sepExists_sepConj_left Q' P]
    congr 1; funext v; exact AtomSep.sepConj_comm (Q' v) P
  rw [heq]
  exact Entails.refl _

theorem reaches_open_exists {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {P' : BitVec 128 → SepProp} {post : BitVec 64 → SepProp}
    (h : P ⊢ ∃ₛ v : BitVec 128, P' v)
    (hBody : ∀ v : BitVec 128, Reaches onExit pc (P' v) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre h (Reaches.exists_left hBody)

theorem step_with_keccakRc {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C Rest : SepProp} {pl0 : LinkPlacement} {r : Nat} {post : BitVec 64 → SepProp}
    (hr : r < 24)
    (h : Reaches onExit pc
      (C ∗ RODataAtomLoaded keccakRcAtom pl0 ∗
        ptsTo (pl0.atomAddr keccakRcAtom.id + BitVec.ofNat 64 (8 * r)) .discarded
          (leBytes64 (keccakRoundConstants.getD r 0#64)) ∗ Rest) post) :
    Reaches onExit pc (C ∗ RODataAtomLoaded keccakRcAtom pl0 ∗ Rest) post := by
  refine Reaches.mono_pre ?_ h
  refine Entails.trans
    (AtomSep.sepConj_mono (Entails.refl C)
      (AtomSep.sepConj_mono (roData_keccakRc_ptsTo pl0 hr) (Entails.refl Rest))) ?_
  sep_perm

/-! ## 2. Generic 24-Round Loop Induction & Sub-Atom Parent Lift -/

private theorem step_keccak24_rounds_aux
    {onExit : ProcessOutcome → Prop}
    {entryPc exitPc : BitVec 64}
    (loopInv : Nat → MachineRegs → KeccakState → KeccakState → SepProp)
    (exitPost : MachineRegs → KeccakState → KeccakState → SepProp)
    {post : BitVec 64 → SepProp}
    (hStep : ∀ (r : Nat), r < 23 → ∀ (rbS : MachineRegs) (s0 s1 : KeccakState),
      (∀ rbS' : MachineRegs,
        Reaches onExit entryPc
          (loopInv (r + 1) rbS'
            (keccakF1600Round s0 (keccakRoundConstants.getD r 0#64))
            (keccakF1600Round s1 (keccakRoundConstants.getD r 0#64))) post) →
      Reaches onExit entryPc (loopInv r rbS s0 s1) post)
    (hLast : ∀ (rbS : MachineRegs) (s0 s1 : KeccakState),
      (∀ rbS' : MachineRegs,
        Reaches onExit exitPc
          (exitPost rbS'
            (keccakF1600Round s0 (keccakRoundConstants.getD 23 0#64))
            (keccakF1600Round s1 (keccakRoundConstants.getD 23 0#64))) post) →
      Reaches onExit entryPc (loopInv 23 rbS s0 s1) post) :
    ∀ (k : Nat), k ≤ 23 → ∀ (rbS : MachineRegs) (s0 s1 : KeccakState),
      (∀ rbS' : MachineRegs,
        Reaches onExit exitPc
          (exitPost rbS' (keccakRoundFrom (23 - k) s0) (keccakRoundFrom (23 - k) s1)) post) →
      Reaches onExit entryPc (loopInv (23 - k) rbS s0 s1) post := by
  intro k
  induction k with
  | zero =>
    intro _ rbS s0 s1 hNext
    refine hLast rbS s0 s1 fun rbS' => ?_
    have h0 : keccakRoundFrom 23 s0 = keccakF1600Round s0 (keccakRoundConstants.getD 23 0#64) := by
      rw [keccakRoundFrom_step (by omega), keccakRoundFrom_24]
    have h1 : keccakRoundFrom 23 s1 = keccakF1600Round s1 (keccakRoundConstants.getD 23 0#64) := by
      rw [keccakRoundFrom_step (by omega), keccakRoundFrom_24]
    have hf := hNext rbS'
    dsimp only [Nat.sub_zero] at hf
    exact Reaches.mono_pre (by rw [← h0, ← h1]; exact Entails.refl _) hf
  | succ k' ih =>
    intro hk rbS s0 s1 hNext
    have hr : 23 - (k' + 1) < 23 := by omega
    have hsub : 23 - (k' + 1) + 1 = 23 - k' := by omega
    refine hStep (23 - (k' + 1)) hr rbS s0 s1 fun rbS1 => ?_
    refine Reaches.mono_pre (P' := loopInv (23 - k') rbS1
      (keccakF1600Round s0 (keccakRoundConstants.getD (23 - (k' + 1)) 0#64))
      (keccakF1600Round s1 (keccakRoundConstants.getD (23 - (k' + 1)) 0#64)))
      (by rw [hsub]; exact Entails.refl _) ?_
    refine ih (by omega) rbS1
      (keccakF1600Round s0 (keccakRoundConstants.getD (23 - (k' + 1)) 0#64))
      (keccakF1600Round s1 (keccakRoundConstants.getD (23 - (k' + 1)) 0#64)) fun rbS2 => ?_
    have h0 : keccakRoundFrom (23 - (k' + 1)) s0 =
        keccakRoundFrom (23 - k')
          (keccakF1600Round s0 (keccakRoundConstants.getD (23 - (k' + 1)) 0#64)) := by
      rw [keccakRoundFrom_step (by omega), hsub]
    have h1 : keccakRoundFrom (23 - (k' + 1)) s1 =
        keccakRoundFrom (23 - k')
          (keccakF1600Round s1 (keccakRoundConstants.getD (23 - (k' + 1)) 0#64)) := by
      rw [keccakRoundFrom_step (by omega), hsub]
    exact Reaches.mono_pre (by rw [← h0, ← h1]; exact Entails.refl _) (hNext rbS2)

theorem step_keccak24_rounds
    {onExit : ProcessOutcome → Prop}
    {entryPc exitPc : BitVec 64}
    (loopInv : Nat → MachineRegs → KeccakState → KeccakState → SepProp)
    (exitPost : MachineRegs → KeccakState → KeccakState → SepProp)
    {post : BitVec 64 → SepProp}
    (hStep : ∀ (r : Nat), r < 23 → ∀ (rbS : MachineRegs) (s0 s1 : KeccakState),
      (∀ rbS' : MachineRegs,
        Reaches onExit entryPc
          (loopInv (r + 1) rbS'
            (keccakF1600Round s0 (keccakRoundConstants.getD r 0#64))
            (keccakF1600Round s1 (keccakRoundConstants.getD r 0#64))) post) →
      Reaches onExit entryPc (loopInv r rbS s0 s1) post)
    (hLast : ∀ (rbS : MachineRegs) (s0 s1 : KeccakState),
      (∀ rbS' : MachineRegs,
        Reaches onExit exitPc
          (exitPost rbS'
            (keccakF1600Round s0 (keccakRoundConstants.getD 23 0#64))
            (keccakF1600Round s1 (keccakRoundConstants.getD 23 0#64))) post) →
      Reaches onExit entryPc (loopInv 23 rbS s0 s1) post)
    (rbS : MachineRegs) (s0 s1 : KeccakState)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit exitPc (exitPost rbS' (keccakF1600 s0) (keccakF1600 s1)) post) :
    Reaches onExit entryPc (loopInv 0 rbS s0 s1) post := by
  exact step_keccak24_rounds_aux loopInv exitPost hStep hLast 23 (by omega) rbS s0 s1
    fun rbS' =>
      Reaches.mono_pre (by rw [keccakRoundFrom_zero, keccakRoundFrom_zero]; exact Entails.refl _)
        (hNext rbS')

theorem step_keccak_parent_lift
    {onExit : ProcessOutcome → Prop}
    {parentAtom : CodeAtom} {pl0 : LinkPlacement}
    {idx start len : Nat} {bs : List (BitVec 8)}
    {PreRest : SepProp} {ExitBody : MachineRegs → SepProp}
    {post : BitVec 64 → SepProp}
    (hSub : CodeAtomLoaded parentAtom pl0 ⊢
      CodeAtomLoaded (subAtom idx bs) (shiftPl pl0 (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start)))
    (hExitPc : (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start) + BitVec.ofNat 64 len =
      pl0.atomAddr parentAtom.id + BitVec.ofNat 64 (start + len))
    (hLoop : ∀ (R' : SepProp),
      (∀ rbS' : MachineRegs,
        Reaches onExit
          ((shiftPl pl0 (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start)).atomAddr
            (subAtom idx bs).id + BitVec.ofNat 64 len)
          (CodeAtomLoaded (subAtom idx bs)
            (shiftPl pl0 (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start)) ∗
            ExitBody rbS' ∗ R') post) →
      Reaches onExit
        ((shiftPl pl0 (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start)).atomAddr
          (subAtom idx bs).id)
        (CodeAtomLoaded (subAtom idx bs)
          (shiftPl pl0 (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start)) ∗
          PreRest ∗ R') post)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 (start + len))
        (CodeAtomLoaded parentAtom pl0 ∗ ExitBody rbS') post) :
    Reaches onExit (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start)
      (CodeAtomLoaded parentAtom pl0 ∗ PreRest) post := by
  have hDup : (CodeAtomLoaded parentAtom pl0 ∗ PreRest) ⊢
      (CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl0 (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start)) ∗
        PreRest ∗ CodeAtomLoaded parentAtom pl0) := by
    conv => lhs; lhs; rw [AtomSep.pers_dup (CodeAtomLoaded parentAtom pl0)]
    refine Entails.trans
      (AtomSep.sepConj_mono (AtomSep.sepConj_mono hSub (Entails.refl _)) (Entails.refl _)) ?_
    sep_perm
  refine Reaches.mono_pre hDup ?_
  refine hLoop (CodeAtomLoaded parentAtom pl0) fun rbS' => ?_
  dsimp only [shiftPl]
  rw [hExitPc]
  refine Reaches.mono_pre ?_ (hNext rbS')
  sep_perm

theorem keccak_branch_back {C D R : SepProp} {r1 r2 : MachineRegs} {S1 S2 : SepProp}
    (hrg : r1 = r2) (hst : S1 ⊢ S2) :
    (C ∗ regsOwn r1 ∗ D ∗ S1 ∗ R) ⊢ (C ∗ D ∗ regsOwn r2 ∗ S2 ∗ R) := by
  subst hrg
  refine Entails.trans
    (AtomSep.sepConj_mono (Entails.refl _)
      (AtomSep.sepConj_mono (Entails.refl _)
        (AtomSep.sepConj_mono (Entails.refl _)
          (AtomSep.sepConj_mono hst (Entails.refl _))))) ?_
  sep_perm

theorem keccak_branch_exit {C D R : SepProp} {r1 r2 : MachineRegs} {S : SepProp}
    (hrg : r1 = r2) :
    (C ∗ regsOwn r1 ∗ D ∗ S ∗ R) ⊢ (C ∗ D ∗ regsOwn r2 ∗ S ∗ R) := by
  subst hrg; sep_perm

theorem step_keccak_parent_lift4
    {onExit : ProcessOutcome → Prop}
    {parentAtom : CodeAtom} {pl0 : LinkPlacement}
    {idx start len : Nat} {bs : List (BitVec 8)}
    {D Reg0 EntryS R : SepProp} {RegExit : MachineRegs → SepProp} {ExitS : SepProp}
    {post : BitVec 64 → SepProp}
    (hSub : CodeAtomLoaded parentAtom pl0 ⊢
      CodeAtomLoaded (subAtom idx bs) (shiftPl pl0 (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start)))
    (hExitPc : (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start) + BitVec.ofNat 64 len =
      pl0.atomAddr parentAtom.id + BitVec.ofNat 64 (start + len))
    (hSubLoop : ∀ (R' : SepProp),
      (∀ rbS' : MachineRegs,
        Reaches onExit
          ((shiftPl pl0 (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start)).atomAddr
            (subAtom idx bs).id + BitVec.ofNat 64 len)
          (CodeAtomLoaded (subAtom idx bs)
            (shiftPl pl0 (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start)) ∗
            D ∗ RegExit rbS' ∗ ExitS ∗ R') post) →
      Reaches onExit
        ((shiftPl pl0 (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start)).atomAddr
          (subAtom idx bs).id)
        (CodeAtomLoaded (subAtom idx bs)
          (shiftPl pl0 (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start)) ∗
          D ∗ Reg0 ∗ EntryS ∗ R') post)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 (start + len))
        (CodeAtomLoaded parentAtom pl0 ∗ D ∗ RegExit rbS' ∗ ExitS ∗ R) post) :
    Reaches onExit (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start)
      (CodeAtomLoaded parentAtom pl0 ∗ D ∗ Reg0 ∗ EntryS ∗ R) post := by
  refine step_keccak_parent_lift hSub hExitPc (fun R' hDone => ?_) hNext
  exact Reaches.mono_pre (by sep_perm)
    (hSubLoop (R ∗ R') fun rbS' => Reaches.mono_pre (by sep_perm) (hDone rbS'))

theorem bv64_rot0 (a : BitVec 64) : a.rotateLeft 0 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk]

def selKeccak (s0 s1 : KeccakState) (i : Fin 2) : KeccakState :=
  if i.val = 0 then s0 else s1

theorem lane64_dualLane_sel (s0 s1 : KeccakState) (k : Nat) (i : Fin 2) :
    lane64 (dualLane s0 s1 k) i = (selKeccak s0 s1 i).getD k 0#64 := by
  rcases i with ⟨_ | _ | n, hi⟩
  · simp [selKeccak, lane64_dualLane]
  · simp [selKeccak, lane64_dualLane]
  · omega

theorem selKeccak_round (s0 s1 : KeccakState) (rc : BitVec 64) (i : Fin 2) :
    selKeccak (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) i =
      keccakF1600Round (selKeccak s0 s1 i) rc := by
  unfold selKeccak; split <;> rfl

def kLane (s : KeccakState) (k : Nat) : BitVec 64 :=
  s.getD k 0#64

theorem getD_eq_kLane (s : KeccakState) (k : Nat) :
    s.getD k 0#64 = kLane s k := by unfold kLane; rfl

theorem ext_lane64_all {a b : BitVec 128} (h : ∀ i : Fin 2, lane64 a i = lane64 b i) : a = b :=
  ext_lane64 (h 0) (h 1)

theorem k_not_congr {a a' : BitVec 64} (h : a = a') : ~~~a = ~~~a' := h ▸ rfl
theorem k_rot_congr (n : Nat) {a a' : BitVec 64} (h : a = a') :
    a.rotateLeft n = a'.rotateLeft n := h ▸ rfl
theorem k_and_congr {a a' b b' : BitVec 64} (ha : a = a') (hb : b = b') :
    a &&& b = a' &&& b' := ha ▸ hb ▸ rfl
theorem k_and_comm_congr {a a' b b' : BitVec 64} (ha : a = a') (hb : b = b') :
    a &&& b = b' &&& a' := by subst ha hb; exact BitVec.and_comm a b
theorem k_xor_congr {a a' b b' : BitVec 64} (ha : a = a') (hb : b = b') :
    a ^^^ b = a' ^^^ b' := ha ▸ hb ▸ rfl
theorem k_xor_swap_head (a b : BitVec 64) : a ^^^ b = b ^^^ a := BitVec.xor_comm a b
theorem k_xor_swap_left {a b c tail : BitVec 64} (h : a ^^^ c = tail) :
    a ^^^ (b ^^^ c) = b ^^^ tail :=
  (bv64_xor_left_comm a b c).trans (congrArg (fun z => b ^^^ z) h)
theorem k_xor_merge_step {a b c mid out : BitVec 64}
    (h1 : b ^^^ c = mid) (h2 : a ^^^ mid = out) :
    (a ^^^ b) ^^^ c = out := by rw [BitVec.xor_assoc, h1, h2]

section KeccakAcMeta
open Lean Meta Elab Tactic

private meta partial def stripMDataRec (e : Expr) : Expr :=
  match e with
  | .mdata _ b => stripMDataRec b
  | .app f a =>
    let f' := stripMDataRec f
    let a' := stripMDataRec a
    if f' == f && a' == a then e else .app f' a'
  | _ => e

private meta partial def insertXor64 (xorFn bv64Ty x chain : Expr) : Expr × Expr :=
  if chain.isAppOfArity ``HXor.hXor 6 then
    let b := chain.getArg! 4
    let c := chain.getArg! 5
    if Expr.lt b x then
      let (tail, hTail) := insertXor64 xorFn bv64Ty x c
      let out := mkApp2 xorFn b tail
      (out, mkAppN (mkConst ``k_xor_swap_left) #[x, b, c, tail, hTail])
    else
      let out := mkApp2 xorFn x chain
      (out, mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Ty out)
  else if Expr.lt chain x then
    (mkApp2 xorFn chain x, mkApp2 (mkConst ``k_xor_swap_head) x chain)
  else
    let out := mkApp2 xorFn x chain
    (out, mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Ty out)

private meta partial def mergeXorChains64 (xorFn bv64Ty c1 c2 : Expr) : Expr × Expr :=
  if c1.isAppOfArity ``HXor.hXor 6 then
    let a := c1.getArg! 4
    let b := c1.getArg! 5
    let (mid, hMid) := mergeXorChains64 xorFn bv64Ty b c2
    let (out, hIns) := insertXor64 xorFn bv64Ty a mid
    (out, mkAppN (mkConst ``k_xor_merge_step) #[a, b, c2, mid, out, hMid, hIns])
  else
    insertXor64 xorFn bv64Ty c1 c2

private meta partial def normKeccak64 (xorFn bv64Ty e : Expr) : Expr × Expr :=
  if e.isAppOfArity ``HXor.hXor 6 then
    let a := e.getArg! 4
    let b := e.getArg! 5
    let (a', ha) := normKeccak64 xorFn bv64Ty a
    let (b', hb) := normKeccak64 xorFn bv64Ty b
    let hCongr := mkAppN (mkConst ``k_xor_congr) #[a, a', b, b', ha, hb]
    let (out, hMerge) := mergeXorChains64 xorFn bv64Ty a' b'
    let mid := mkApp2 xorFn a' b'
    (out, mkAppN (mkConst ``Eq.trans [Level.one]) #[bv64Ty, e, mid, out, hCongr, hMerge])
  else if e.isAppOfArity ``HAnd.hAnd 6 then
    let andFn := e.appFn!.appFn!
    let a := e.getArg! 4
    let b := e.getArg! 5
    let (a', ha) := normKeccak64 xorFn bv64Ty a
    let (b', hb) := normKeccak64 xorFn bv64Ty b
    if Expr.lt b' a' then
      (mkApp2 andFn b' a', mkAppN (mkConst ``k_and_comm_congr) #[a, a', b, b', ha, hb])
    else
      (mkApp2 andFn a' b', mkAppN (mkConst ``k_and_congr) #[a, a', b, b', ha, hb])
  else if e.isAppOfArity ``Complement.complement 3 then
    let notFn := e.appFn!
    let a := e.getArg! 2
    let (a', ha) := normKeccak64 xorFn bv64Ty a
    (mkApp notFn a', mkAppN (mkConst ``k_not_congr) #[a, a', ha])
  else if e.isAppOfArity ``BitVec.rotateLeft 3 then
    let w := e.getArg! 0
    let a := e.getArg! 1
    let n := e.getArg! 2
    let (a', ha) := normKeccak64 xorFn bv64Ty a
    (mkApp3 (mkConst ``BitVec.rotateLeft) w a' n, mkAppN (mkConst ``k_rot_congr) #[n, a, a', ha])
  else
    (e, mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Ty e)

elab "keccak_ac_close" : tactic => withMainContext do
  let g ← getMainGoal
  g.withContext do
    let tgt := stripMDataRec (← instantiateMVars (← g.getType))
    let some (_, lhs, rhs) := tgt.eq?
      | throwError "keccak_ac_close: expected equality goal"
    let bv64Ty := mkApp (mkConst ``BitVec) (mkNatLit 64)
    let z64 := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 0)
    let xorSample ← mkAppM ``HXor.hXor #[z64, z64]
    let xorFn := xorSample.appFn!.appFn!
    let (lhsN, hL) := normKeccak64 xorFn bv64Ty lhs
    let (rhsN, hR) := normKeccak64 xorFn bv64Ty rhs
    unless lhsN == rhsN || (← isDefEq lhsN rhsN) do
      throwError "keccak_ac_close: normalized polynomials differ:\n  {lhsN}\nvs\n  {rhsN}"
    let hRSym ← mkEqSymm hR
    g.assign (← mkEqTrans hL hRSym)
    replaceMainGoal []

end KeccakAcMeta

macro "close_keccak_lane_z" : tactic =>
  `(tactic| (
    apply ext_lane64_all; intro i
    simp +zetaDelta only [lane64_dualLane_sel, selKeccak_round,
      lane64_xor, lane64_and, lane64_not, lane64_or,
      lane64_simdAdd2d, lane64_simdShl2d, lane64_simdUsra2d,
      ld1r_2d_pack, lane64_pack2x64, BitVec.or_self, bv64_rot0,
      rot64_1, rot64_2, rot64_3, rot64_6, rot64_8, rot64_10, rot64_14, rot64_15,
      rot64_18, rot64_20, rot64_21, rot64_25, rot64_27, rot64_28, rot64_36, rot64_39,
      rot64_41, rot64_43, rot64_44, rot64_45, rot64_55, rot64_56, rot64_61, rot64_62,
      keccakF1600Round_getD_0, keccakF1600Round_getD_1, keccakF1600Round_getD_2,
      keccakF1600Round_getD_3, keccakF1600Round_getD_4, keccakF1600Round_getD_5,
      keccakF1600Round_getD_6, keccakF1600Round_getD_7, keccakF1600Round_getD_8,
      keccakF1600Round_getD_9, keccakF1600Round_getD_10, keccakF1600Round_getD_11,
      keccakF1600Round_getD_12, keccakF1600Round_getD_13, keccakF1600Round_getD_14,
      keccakF1600Round_getD_15, keccakF1600Round_getD_16, keccakF1600Round_getD_17,
      keccakF1600Round_getD_18, keccakF1600Round_getD_19, keccakF1600Round_getD_20,
      keccakF1600Round_getD_21, keccakF1600Round_getD_22, keccakF1600Round_getD_23,
      keccakF1600Round_getD_24]
    simp only [getD_eq_kLane]
    keccak_ac_close))

/-! ## 3. `O(N)` Leaf-Level `MetaM` Spatial Tactics (`keccak_open_scratches`, `keccak_match_state`) -/

section MetaTactics
open Lean Meta Elab Tactic

private meta partial def collectSepAtoms (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    collectSepAtoms (ec.getArg! 1) (collectSepAtoms (ec.getArg! 0) acc)
  else
    acc.push ec

private meta def mkSepChain (atoms : Array Expr) : Expr :=
  if h : atoms.size = 0 then
    mkConst ``AtomSep.emp
  else
    let last := atoms[atoms.size - 1]'(by omega)
    (List.range (atoms.size - 1)).foldr
      (fun i acc =>
        if hi : i < atoms.size then
          mkApp2 (mkConst ``AtomSep.sepConj) atoms[i] acc
        else acc)
      last

private meta partial def pullFirstScratch? (e : Expr) :
    Option (Expr × Expr) := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``scratchSlot 1 then
    let addr := ec.getArg! 0
    let bv128Ty := mkApp (mkConst ``BitVec) (mkNatLit 128)
    let pLam := Expr.lam `v bv128Ty
      (mkApp3 (mkConst ``AtomSep.ptsTo) addr (mkConst ``AtomSep.Dfrac.full)
        (mkApp (mkConst ``Arm64.leBytes128) (.bvar 0))) .default
    let h := mkApp (mkConst ``AtomSep.Entails.refl) e
    some (pLam, h)
  else if ec.isAppOfArity ``AtomSep.sepConj 2 then
    let p := ec.getArg! 0
    let q := ec.getArg! 1
    if let some (pLam, hp) := pullFirstScratch? p then
      let bv128Ty := mkApp (mkConst ``BitVec) (mkNatLit 128)
      let pqLam := Expr.lam `v bv128Ty
        (mkApp2 (mkConst ``AtomSep.sepConj) (pLam.beta #[.bvar 0]) q) .default
      let h := mkAppN (mkConst ``pull_exists_left) #[p, q, pLam, hp]
      some (pqLam, h)
    else if let some (qLam, hq) := pullFirstScratch? q then
      let bv128Ty := mkApp (mkConst ``BitVec) (mkNatLit 128)
      let pqLam := Expr.lam `v bv128Ty
        (mkApp2 (mkConst ``AtomSep.sepConj) p (qLam.beta #[.bvar 0])) .default
      let h := mkAppN (mkConst ``pull_exists_right) #[p, q, qLam, hq]
      some (pqLam, h)
    else none
  else none

/-- Open every `scratchSlot addr` leaf in-place in `O(N)` without `sepPermCore` or `CodeAtomLoaded` unfolding. -/
elab "keccak_open_scratches" : tactic => withMainContext do
  let mut curGoal ← getMainGoal
  let mut idx : Nat := 0
  while idx < 32 do
    let found? ← curGoal.withContext do
      let tgt := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
      unless tgt.isAppOfArity ``AtomSep.Reaches 4 do
        throwError "keccak_open_scratches: expected `Reaches` goal"
      let onExit := tgt.getArg! 0
      let pc := tgt.getArg! 1
      let pre := tgt.getArg! 2
      let post := tgt.getArg! 3
      let some (pLam, hPull) := pullFirstScratch? pre | return none
      let bv128Ty := mkApp (mkConst ``BitVec) (mkNatLit 128)
      let bodyTy ← withLocalDeclD (Name.mkSimple s!"st_{idx}") bv128Ty fun v => do
        let rTy := mkApp4 (mkConst ``AtomSep.Reaches) onExit pc (pLam.beta #[v]) post
        mkForallFVars #[v] rTy
      let mBody ← mkFreshExprSyntheticOpaqueMVar bodyTy
      let prf := mkAppN (mkConst ``reaches_open_exists)
        #[onExit, pc, pre, pLam, post, hPull, mBody]
      curGoal.assign prf
      let (_, nextGoal) ← mBody.mvarId!.intro1P
      return some nextGoal
    match found? with
    | some g' =>
      curGoal := g'
      idx := idx + 1
    | none => break
  replaceMainGoal [curGoal]

private meta partial def findRegsOwnRb? (e : Expr) : Option Expr :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    (findRegsOwnRb? (ec.getArg! 0)).orElse fun _ => findRegsOwnRb? (ec.getArg! 1)
  else if ec.isAppOfArity ``AtomSep.regsOwn 1 then
    some (ec.getArg! 0)
  else
    none

private meta def parsePtsToLeBytes128? (e : Expr) : Option (Expr × Expr) :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.ptsTo 3 then
    let dq := (ec.getArg! 1).cleanupAnnotations
    let bs := (ec.getArg! 2).cleanupAnnotations
    if dq.isConstOf ``AtomSep.Dfrac.full && bs.isAppOfArity ``Arm64.leBytes128 1 then
      some (ec.getArg! 0, bs.getArg! 0)
    else
      none
  else
    none

private meta partial def rewriteActualTree
    (e : Expr) (rbTarget : Expr)
    (scratchAddrs : Array Expr) (laneTargets : Array (Expr × Expr)) :
    MetaM (Expr × Expr × Array MVarId) := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    let p := ec.getArg! 0
    let q := ec.getArg! 1
    let (p', hp, gs1) ← rewriteActualTree p rbTarget scratchAddrs laneTargets
    let (q', hq, gs2) ← rewriteActualTree q rbTarget scratchAddrs laneTargets
    let outE := mkApp2 (mkConst ``AtomSep.sepConj) p' q'
    let outPrf := mkAppN (mkConst ``AtomSep.sepConj_mono) #[p, p', q, q', hp, hq]
    return (outE, outPrf, gs1 ++ gs2)
  else if ec.isAppOfArity ``AtomSep.regsOwn 1 then
    let rbAct := ec.getArg! 0
    let eqTy ← mkEq rbAct rbTarget
    let mEq ← mkFreshExprSyntheticOpaqueMVar eqTy
    let outE := mkApp (mkConst ``AtomSep.regsOwn) rbTarget
    let outPrf := mkAppN (mkConst ``regsOwn_entails_of_eq) #[rbAct, rbTarget, mEq]
    return (outE, outPrf, #[mEq.mvarId!])
  else if let some (addr, actVal) := parsePtsToLeBytes128? ec then
    for sAddr in scratchAddrs do
      if addr == sAddr || (← withReducible (isDefEq addr sAddr)) then
        let outE := mkApp (mkConst ``scratchSlot) sAddr
        let outPrf := mkApp2 (mkConst ``ptsTo_to_scratchSlot) addr actVal
        return (outE, outPrf, #[])
    for (lAddr, tgtVal) in laneTargets do
      if addr == lAddr || (← withReducible (isDefEq addr lAddr)) then
        let eqTy ← mkEq actVal tgtVal
        let mEq ← mkFreshExprSyntheticOpaqueMVar eqTy
        let outE := mkApp3 (mkConst ``AtomSep.ptsTo) lAddr
          (mkConst ``AtomSep.Dfrac.full) (mkApp (mkConst ``Arm64.leBytes128) tgtVal)
        let outPrf := mkAppN (mkConst ``ptsTo_leBytes128_eq) #[addr, actVal, tgtVal, mEq]
        return (outE, outPrf, #[mEq.mvarId!])
    return (e, mkApp (mkConst ``AtomSep.Entails.refl) e, #[])
  else if ec.isAppOfArity ``AtomSep.ptsTo 3 &&
          (ec.getArg! 1).cleanupAnnotations.isConstOf ``AtomSep.Dfrac.discarded then
    return (mkConst ``AtomSep.emp,
      mkApp2 (mkConst ``drop_discarded_ptsTo) (ec.getArg! 0) (ec.getArg! 2), #[])
  else
    return (e, mkApp (mkConst ``AtomSep.Entails.refl) e, #[])

private meta partial def collectDistinctSepLeaves (e : Expr) (acc : Array Expr) : Array Expr :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    collectDistinctSepLeaves (ec.getArg! 1) (collectDistinctSepLeaves (ec.getArg! 0) acc)
  else if ec.isConstOf ``AtomSep.emp then acc
  else if acc.any (fun x => x == ec) then acc
  else acc.push ec

private meta partial def substSepLeaves (e : Expr) (leaves fvars : Array Expr) : Expr :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    mkApp2 (mkConst ``AtomSep.sepConj)
      (substSepLeaves (ec.getArg! 0) leaves fvars)
      (substSepLeaves (ec.getArg! 1) leaves fvars)
  else if ec.isConstOf ``AtomSep.emp then ec
  else match leaves.idxOf? ec with
    | some idx => fvars[idx]!
    | none => e

private meta partial def expandStackInSep (stackDefName : Name) (s : Expr) : MetaM Expr := do
  let sc := s.cleanupAnnotations
  if sc.isAppOfArity ``AtomSep.sepConj 2 then
    return mkApp2 (mkConst ``AtomSep.sepConj)
      (← expandStackInSep stackDefName (sc.getArg! 0))
      (← expandStackInSep stackDefName (sc.getArg! 1))
  else if sc.getAppFn.isConstOf stackDefName then
    return (← unfoldDefinition? sc).getD s
  else return s

/-- Match a post-round `Reaches` precondition against `(targetFn rbActual)` (unfolding `stackDefId`
    only for spatial atom discovery) without touching `CodeAtomLoaded` or `BitVec` offsets. -/
elab "keccak_match_state" ppSpace stackDefId:ident ppSpace targetFnStx:term : tactic =>
  withMainContext do
    let g ← getMainGoal
    g.withContext do
      let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
      unless tgt.isAppOfArity ``AtomSep.Reaches 4 do
        throwError "keccak_match_state: expected `Reaches` goal"
      let onExit := tgt.getArg! 0
      let pc := tgt.getArg! 1
      let preActual := tgt.getArg! 2
      let post := tgt.getArg! 3
      let some rbActual := findRegsOwnRb? preActual
        | throwError "keccak_match_state: no `regsOwn` found in precondition"
      let fnTy ← mkArrow (mkConst ``AtomSep.MachineRegs) (mkConst ``AtomSep.SepProp)
      let targetFn ← elabTermEnsuringType targetFnStx (some fnTy)
      let targetPre := (mkApp targetFn rbActual).headBeta
      let stackDefName ← resolveGlobalConstNoOverload stackDefId
      let targetUnfolded ← expandStackInSep stackDefName targetPre
      let some rbTarget := findRegsOwnRb? targetUnfolded
        | throwError "keccak_match_state: no `regsOwn` found in target precondition"
      let tgtAtoms := collectSepAtoms targetUnfolded
      let mut scratchAddrs : Array Expr := #[]
      let mut laneTargets : Array (Expr × Expr) := #[]
      for a in tgtAtoms do
        if a.isAppOfArity ``scratchSlot 1 then
          scratchAddrs := scratchAddrs.push (a.getArg! 0)
        else if let some (lAddr, tgtVal) := parsePtsToLeBytes128? a then
          laneTargets := laneTargets.push (lAddr, tgtVal)
      let (preNorm, hNorm, eqGoals) ←
        rewriteActualTree preActual rbTarget scratchAddrs laneTargets
      let leaves := collectDistinctSepLeaves targetUnfolded (collectDistinctSepLeaves preNorm #[])
      let sepPropTy := mkConst ``AtomSep.SepProp
      let declInfos := (List.range leaves.size).toArray.map fun k =>
        (Name.mkSimple s!"_sa{k}", fun (_ : Array Expr) => Pure.pure sepPropTy)
      let hPerm ← withLocalDeclsD declInfos fun fvars => do
        let preAbs := substSepLeaves preNorm leaves fvars
        let tgtAbs := substSepLeaves targetUnfolded leaves fvars
        let permAbsTy := mkApp2 (mkConst ``AtomSep.Entails) preAbs tgtAbs
        let mPerm ← mkFreshExprSyntheticOpaqueMVar permAbsTy
        AtomSep.sepPermCore mPerm.mvarId!
        let prfAbs ← instantiateMVars mPerm
        let lam ← mkLambdaFVars fvars prfAbs
        return mkAppN lam leaves
      let hFull := mkAppN (mkConst ``AtomSep.Entails.trans)
        #[preActual, preNorm, targetPre, hNorm, hPerm]
      let contTy := mkApp4 (mkConst ``AtomSep.Reaches) onExit pc targetPre post
      let mCont ← mkFreshExprSyntheticOpaqueMVar contTy
      let prf := mkAppN (mkConst ``AtomSep.Reaches.mono_pre)
        #[onExit, pc, preActual, targetPre, post, hFull, mCont]
      g.assign prf
      replaceMainGoal (eqGoals.toList ++ [mCont.mvarId!])

end MetaTactics

end LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase
