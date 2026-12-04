/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticDhRatchetNoSendStep.RecvDagData
public import BugInjection.Proofs.Spec.RealPrims.CryptoEval -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.RealPrims.KyberEval -- proof-setup: allow-public-import

/-!
# Symbolic-SPQR Safe-Memo Combinators (`RecvMemoCombinators.lean`)

Defines `SafeEntryFor`, `SafeMemoFor`, and `TermAtFor` over the 181-node concrete DAG in
`RecvDagData` for both `dhRatchetI0` (`real = false`) and any `RealPrimsMatch interp`
(`real = true`), parametric over all `S : OpaqueSymbolSemantics`, and proves
`not_memoCollisionOn_of_safeMemoFor` refuting `MemoCollisionOn`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoCombinators

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost VisEntry
   gamma' gamma assumedInjective storedStates storedSecrets
   principalTerms plaintextTerms prefixTerms trWireBytes MemoCollisionOn)
open DY.Libsignal.Composed.Refinement.Cli (RealPrimsMatch)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag (suffix_drop_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt0 compKyberE0 compKyberPk compKyberSs0)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (hmacSha256Fast aesCbcEncryptFast x25519PubBytesFast x25519DhBytesFast)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.DefsI0
  (dhRatchetI0 dhAesPt0)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvDagDefs
  (DagOp ai_not_pt_and_not_anchor dagPairwiseOk dagPairwiseOk_eq_of_ai)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvDagData
  (dagSize opOf bytesOf shapeOf anchorSfx dagAllNodesOk dagPairwiseNoCollide
   zero32Id seed0Id wmkInfo1Id wmkInfo2Id wmkInfo3Id mi0Id
   zPrkId zCkeyId zWmki2Id zMkeyId zWmki3Id zIvId zFmacId zMacId)

/-! ## Real-Primitive Node Values & Kernel-Certified 181-Node DAG Checks -/

def realZPrk : HwBytes := hmacSha256Fast (bytesOf zero32Id) (bytesOf seed0Id)
def realZCkey : HwBytes := hmacSha256Fast realZPrk (bytesOf wmkInfo1Id)
def realZWmki2 : HwBytes := realZCkey ++ bytesOf wmkInfo2Id
def realZMkey : HwBytes := hmacSha256Fast realZPrk realZWmki2
def realZWmki3 : HwBytes := realZMkey ++ bytesOf wmkInfo3Id
def realZIv : HwBytes := hmacSha256Fast realZPrk realZWmki3
def realZFmac : HwBytes := hmacSha256Fast realZMkey (bytesOf mi0Id)
def realZMac : HwBytes := realZFmac.take 8

def bytesOfReal (id : Nat) : HwBytes :=
  if id == zPrkId then realZPrk
  else if id == zCkeyId then realZCkey
  else if id == zWmki2Id then realZWmki2
  else if id == zMkeyId then realZMkey
  else if id == zWmki3Id then realZWmki3
  else if id == zIvId then realZIv
  else if id == zFmacId then realZFmac
  else if id == zMacId then realZMac
  else bytesOf id

def bOfFor (real : Bool) : Nat → HwBytes :=
  if real then bytesOfReal else bytesOf

theorem bOfFor_eq_bytesOf (real : Bool) {id : Nat} (hid : id < zPrkId) :
    bOfFor real id = bytesOf id := by
  cases real
  · rfl
  · unfold bOfFor bytesOfReal
    have h1 : (id == zPrkId) = false := beq_false_of_ne (by unfold zPrkId at hid ⊢; omega)
    have h2 : (id == zCkeyId) = false := beq_false_of_ne (by unfold zPrkId at hid; unfold zCkeyId; omega)
    have h3 : (id == zWmki2Id) = false := beq_false_of_ne (by unfold zPrkId at hid; unfold zWmki2Id; omega)
    have h4 : (id == zMkeyId) = false := beq_false_of_ne (by unfold zPrkId at hid; unfold zMkeyId; omega)
    have h5 : (id == zWmki3Id) = false := beq_false_of_ne (by unfold zPrkId at hid; unfold zWmki3Id; omega)
    have h6 : (id == zIvId) = false := beq_false_of_ne (by unfold zPrkId at hid; unfold zIvId; omega)
    have h7 : (id == zFmacId) = false := beq_false_of_ne (by unfold zPrkId at hid; unfold zFmacId; omega)
    have h8 : (id == zMacId) = false := beq_false_of_ne (by unfold zPrkId at hid; unfold zMacId; omega)
    simp [h1, h2, h3, h4, h5, h6, h7, h8]

def InterpMode (real : Bool) (interp : ExternInterpretation) : Prop :=
  if real then RealPrimsMatch interp else interp = dhRatchetI0

def dagOpRealBytesOk (bOf : Nat → HwBytes) (id : Nat) (op : DagOp) (v : HwBytes) : Bool :=
  match op with
  | .lit bs => bs == v
  | .rand _ sz => decide (0 < sz)
  | .concat l r => decide (l < id) && decide (r < id) && (bOf l ++ bOf r == v)
  | .dhPk sk =>
    decide (sk < id) && Nat.beq (bOf sk).length 32 && (x25519PubBytesFast (bOf sk) == v)
  | .dh pk sk =>
    decide (pk < id) && decide (sk < id) &&
      Nat.beq (bOf sk).length 32 && Nat.beq (bOf pk).length 32 &&
      (x25519DhBytesFast (bOf sk) (bOf pk) == v)
  | .kdf salt ikm =>
    decide (salt < id) && decide (ikm < id) &&
      (hmacSha256Fast (bOf salt) (bOf ikm) == v)
  | .trunc8 inp => decide (inp < id) && ((bOf inp).take 8 == v)
  | .symEncPt key iv _ pt =>
    decide (key < id) && decide (iv < id) &&
      Nat.beq (bOf key).length 32 && decide (16 ≤ (bOf iv).length) &&
      (aesCbcEncryptFast (bOf key) (bOf iv) pt == v)
  | .trWire ver rk cnt prev ct pq addr =>
    decide (rk < id) && decide (ct < id) && decide (pq < id) &&
      (trWireBytes addr DY.TrWire.canonicalVariation
        { version := ver.toNat, ratchetKey := bOf rk, counter := cnt.toNat,
          previousCounter := prev.toNat, ciphertext := bOf ct } (bOf pq) == v)
  | .kemEncap pk ent =>
    decide (pk < id) && decide (ent < id) &&
      (bOf pk == compKyberPk) && (bOf ent == compKyberE0) && (compKyberCt0 == v)
  | .kemSS pk ent =>
    decide (pk < id) && decide (ent < id) &&
      (bOf pk == compKyberPk) && (bOf ent == compKyberE0) && (compKyberSs0 == v)

def dagRealNodeOkWith (bOf : Nat → HwBytes) (id : Nat) : Bool :=
  let op := opOf id
  let v := bOf id
  dagOpRealBytesOk bOf id op v &&
    (!op.isAI ||
      (!(v == dhAesPt0) &&
       !(decide (anchorSfx.length ≤ v.length) &&
         (v.drop (v.length - anchorSfx.length) == anchorSfx))))

abbrev dagRealNodeOk : Nat → Bool := dagRealNodeOkWith bytesOfReal

def withRealZ (f : (Nat → HwBytes) → Bool) : Bool :=
  forceListBV8 (hmacSha256Fast (bytesOf zero32Id) (bytesOf seed0Id)) fun zPrk =>
  forceListBV8 (hmacSha256Fast zPrk (bytesOf wmkInfo1Id)) fun zCkey =>
  forceListBV8 (zCkey ++ bytesOf wmkInfo2Id) fun zWmki2 =>
  forceListBV8 (hmacSha256Fast zPrk zWmki2) fun zMkey =>
  forceListBV8 (zMkey ++ bytesOf wmkInfo3Id) fun zWmki3 =>
  forceListBV8 (hmacSha256Fast zPrk zWmki3) fun zIv =>
  forceListBV8 (hmacSha256Fast zMkey (bytesOf mi0Id)) fun zFmac =>
  forceListBV8 (zFmac.take 8) fun zMac =>
    f (fun id =>
      if id == zPrkId then zPrk
      else if id == zCkeyId then zCkey
      else if id == zWmki2Id then zWmki2
      else if id == zMkeyId then zMkey
      else if id == zWmki3Id then zWmki3
      else if id == zIvId then zIv
      else if id == zFmacId then zFmac
      else if id == zMacId then zMac
      else bytesOf id)

theorem withRealZ_eq (f : (Nat → HwBytes) → Bool) :
    withRealZ f = f bytesOfReal := by
  unfold withRealZ bytesOfReal realZMac realZFmac realZIv realZWmki3 realZMkey realZWmki2
    realZCkey realZPrk
  simp only [forceListBV8_eq]

private theorem dagRealAllNodesOk_fast :
    withRealZ (fun bOf => (List.range dagSize).all (dagRealNodeOkWith bOf)) = true := by
  decide +kernel

theorem dagRealAllNodesOk : (List.range dagSize).all dagRealNodeOk = true := by
  have h := dagRealAllNodesOk_fast
  rwa [withRealZ_eq] at h

private theorem dagRealPairwiseNoCollide_fast :
    withRealZ (fun bOf => dagPairwiseOk dagSize opOf bOf) = true := by
  decide +kernel

theorem dagRealPairwiseNoCollide : dagPairwiseOk dagSize opOf bytesOfReal = true := by
  have h := dagRealPairwiseNoCollide_fast
  rwa [withRealZ_eq] at h

theorem dagRealNodeOk_of_id {id : Nat} (hid : id < dagSize) :
    dagRealNodeOk id = true :=
  List.all_eq_true.mp dagRealAllNodesOk id (List.mem_range.mpr hid)

theorem ai_not_pt_for (real : Bool) {id : Nat} (hid : id < dagSize) (hai : (opOf id).isAI = true) :
    bOfFor real id ≠ dhAesPt0 := by
  cases real
  · exact (ai_not_pt_and_not_anchor dagAllNodesOk hid hai).1
  · have hok := dagRealNodeOk_of_id hid
    unfold dagRealNodeOk dagRealNodeOkWith at hok
    simp only [Bool.and_eq_true, hai, Bool.not_true, Bool.false_or] at hok
    change bytesOfReal id ≠ dhAesPt0
    simpa using hok.2.1

theorem dagPairwiseOk_eq_of_ai_for (real : Bool)
    {i j : Nat} (hi : i < dagSize) (hj : j < dagSize)
    (hai : (opOf i).isAI = true ∨ (opOf j).isAI = true)
    (hbytes : bOfFor real i = bOfFor real j) : i = j := by
  cases real
  · exact dagPairwiseOk_eq_of_ai dagPairwiseNoCollide hi hj hai hbytes
  · exact dagPairwiseOk_eq_of_ai dagRealPairwiseNoCollide hi hj hai hbytes

/-! ## Mode-Parametric Suffix Checks, `SafeEntryFor`, `SafeMemoFor`, and `TermAtFor` -/

def notAnyAiNodeBytesFor (real : Bool) (bs : HwBytes) : Bool :=
  (List.range dagSize).all fun id => !(opOf id).isAI || !(bs == bOfFor real id)

def noAiSuffixFor (real : Bool) (sfx : HwBytes) : Bool :=
  (List.range dagSize).all fun id =>
    !(opOf id).isAI ||
      !(decide (sfx.length ≤ (bOfFor real id).length) &&
        ((bOfFor real id).drop ((bOfFor real id).length - sfx.length) == sfx))

def noStrictAiSuffixFor (real : Bool) (sfx : HwBytes) : Bool :=
  (List.range dagSize).all fun id =>
    !(opOf id).isAI ||
      !(decide (sfx.length < (bOfFor real id).length) &&
        ((bOfFor real id).drop ((bOfFor real id).length - sfx.length) == sfx))

abbrev notAnyAiNodeBytes : HwBytes → Bool := notAnyAiNodeBytesFor false
abbrev noAiSuffix : HwBytes → Bool := noAiSuffixFor false
abbrev noStrictAiSuffix : HwBytes → Bool := noStrictAiSuffixFor false

theorem notAnyAiNodeBytesFor_ne {real : Bool} {bs : HwBytes}
    (h : notAnyAiNodeBytesFor real bs = true)
    {id : Nat} (hid : id < dagSize) (hai : (opOf id).isAI = true) :
    bs ≠ bOfFor real id := by
  have hall := List.all_eq_true.mp h id (List.mem_range.mpr hid)
  simp only [hai, Bool.not_true, Bool.false_or, Bool.not_eq_true', beq_eq_false_iff_ne] at hall
  exact hall

theorem notAnyAiNodeBytes_ne {bs : HwBytes} (h : notAnyAiNodeBytes bs = true)
    {id : Nat} (hid : id < dagSize) (hai : (opOf id).isAI = true) :
    bs ≠ bytesOf id :=
  notAnyAiNodeBytesFor_ne (real := false) h hid hai

theorem notAnyAiNodeBytesFor_of_noAiSuffixFor {real : Bool} {sfx bs : HwBytes}
    (h : noAiSuffixFor real sfx = true) (hsfx : sfx <:+ bs) :
    notAnyAiNodeBytesFor real bs = true := by
  rw [notAnyAiNodeBytesFor, List.all_eq_true]
  intro id hid
  have hall := List.all_eq_true.mp h id hid
  cases hai : (opOf id).isAI
  · simp
  · simp only [hai, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at hall ⊢
    rw [beq_eq_false_iff_ne]
    rintro rfl
    obtain ⟨l, heq⟩ := hsfx
    have hle : sfx.length ≤ (bOfFor real id).length := by rw [← heq]; simp
    have hdrop : (bOfFor real id).drop ((bOfFor real id).length - sfx.length) = sfx := by
      rw [← heq, show (l ++ sfx).length - sfx.length = l.length by simp, List.drop_left]
    simp [hle, hdrop] at hall

theorem notAnyAiNodeBytes_of_noAiSuffix {sfx bs : HwBytes}
    (h : noAiSuffix sfx = true) (hsfx : sfx <:+ bs) :
    notAnyAiNodeBytes bs = true :=
  notAnyAiNodeBytesFor_of_noAiSuffixFor (real := false) h hsfx

theorem notAnyAiNodeBytesFor_of_noStrictAiSuffixFor {real : Bool} {sfx bs : HwBytes}
    (h : noStrictAiSuffixFor real sfx = true) (hlt : sfx.length < bs.length) (hsfx : sfx <:+ bs) :
    notAnyAiNodeBytesFor real bs = true := by
  rw [notAnyAiNodeBytesFor, List.all_eq_true]
  intro id hid
  have hall := List.all_eq_true.mp h id hid
  cases hai : (opOf id).isAI
  · simp
  · simp only [hai, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at hall ⊢
    rw [beq_eq_false_iff_ne]
    rintro rfl
    obtain ⟨l, heq⟩ := hsfx
    have hdrop : (bOfFor real id).drop ((bOfFor real id).length - sfx.length) = sfx := by
      rw [← heq, show (l ++ sfx).length - sfx.length = l.length by simp, List.drop_left]
    simp [hlt, hdrop] at hall

theorem notAnyAiNodeBytes_of_noStrictAiSuffix {sfx bs : HwBytes}
    (h : noStrictAiSuffix sfx = true) (hlt : sfx.length < bs.length) (hsfx : sfx <:+ bs) :
    notAnyAiNodeBytes bs = true :=
  notAnyAiNodeBytesFor_of_noStrictAiSuffixFor (real := false) h hlt hsfx

/-- Every non-opaque memo entry `(term, shape, bytes)` falls into one of three disjoint classes:
1. A plaintext atom in `pts` with bytes `dhAesPt0`.
2. A non-assumed-injective node whose bytes differ from every assumed-injective DAG node.
3. A certified DAG node `id < dagSize` with matching `shapeOf id` and `bOfFor real id`. -/
def SafeEntryFor (real : Bool) (pts : List DY.Bytes) (x : DY.Bytes × DY.Bytes × HwBytes) : Prop :=
  (x.1 ∈ pts ∧ x.2.2 = dhAesPt0) ∨
  (assumedInjective x.1 = false ∧ notAnyAiNodeBytesFor real x.2.2 = true) ∨
  (∃ id < dagSize, x.2.1 = shapeOf id ∧ x.2.2 = bOfFor real id ∧
    (assumedInjective x.1 = true → (opOf id).isAI = true))

def SafeMemoFor (real : Bool) (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (pts : List DY.Bytes) (t : DY.Bytes) : Prop :=
  ∀ x ∈ (gamma' interp S g t).memo, SafeEntryFor real pts x

def TermAtFor (real : Bool) (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (pts : List DY.Bytes)
    (t : DY.Bytes) (id : Nat) : Prop :=
  id < dagSize ∧
  (gamma' interp S g t).bytes = bOfFor real id ∧
  (gamma' interp S g t).shape = shapeOf id ∧
  SafeMemoFor real interp S g pts t

abbrev SafeEntry : List DY.Bytes → DY.Bytes × DY.Bytes × HwBytes → Prop := SafeEntryFor false
abbrev SafeMemo : OpaqueSymbolSemantics → Ghost → List DY.Bytes → DY.Bytes → Prop :=
  SafeMemoFor false dhRatchetI0
abbrev TermAt : OpaqueSymbolSemantics → Ghost → List DY.Bytes → DY.Bytes → Nat → Prop :=
  TermAtFor false dhRatchetI0

theorem safeMemo_of_termAtFor {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {t : DY.Bytes} {id : Nat} (h : TermAtFor real interp S g pts t id) :
    SafeMemoFor real interp S g pts t :=
  h.2.2.2

theorem safeMemo_of_termAt {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {t : DY.Bytes} {id : Nat} (h : TermAt S g pts t id) : SafeMemo S g pts t :=
  h.2.2.2

theorem gamma_of_termAtFor {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {t : DY.Bytes} {id : Nat} (h : TermAtFor real interp S g pts t id) :
    gamma interp S g t = bOfFor real id :=
  h.2.1

theorem gamma_of_termAt {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {t : DY.Bytes} {id : Nat} (h : TermAt S g pts t id) :
    gamma dhRatchetI0 S g t = bytesOf id :=
  h.2.1

theorem termAtFor_congr {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {t₁ t₂ : DY.Bytes} {id : Nat} (heq : t₁ = t₂)
    (h : TermAtFor real interp S g pts t₂ id) :
    TermAtFor real interp S g pts t₁ id :=
  heq ▸ h

theorem termAt_congr {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {t₁ t₂ : DY.Bytes} {id : Nat} (heq : t₁ = t₂) (h : TermAt S g pts t₂ id) :
    TermAt S g pts t₁ id :=
  heq ▸ h

private theorem safeEntryFor_pair_no_collision {real : Bool}
    {pts : List DY.Bytes} {known : DY.Bytes → Prop}
    {x₁ x₂ : DY.Bytes × DY.Bytes × HwBytes}
    (hs₁ : SafeEntryFor real pts x₁) (hs₂ : SafeEntryFor real pts x₂)
    (hsh : x₁.2.1 ≠ x₂.2.1)
    (hinj : assumedInjective x₁.1 = true ∨ assumedInjective x₂.1 = true)
    (hpt₁ : x₁.1 ∈ pts → x₂.1 ∉ pts ∧ assumedInjective x₂.1 = true ∧ ¬ known x₂.1)
    (hpt₂ : x₂.1 ∈ pts → x₁.1 ∉ pts ∧ assumedInjective x₁.1 = true ∧ ¬ known x₁.1)
    (hbytes : x₁.2.2 = x₂.2.2) : False := by
  rcases hs₁ with ⟨hm₁, hb₁⟩ | ⟨hn₁, hsfx₁⟩ | ⟨id₁, hid₁, hsh₁, hb₁, hai₁⟩
  · rcases hs₂ with ⟨hm₂, _⟩ | ⟨hn₂, _⟩ | ⟨id₂, hid₂, _, hb₂, hai₂⟩
    · exact (hpt₁ hm₁).1 hm₂
    · have ha₂ := (hpt₁ hm₁).2.1; rw [hn₂] at ha₂; cases ha₂
    · have hai := hai₂ (hpt₁ hm₁).2.1
      have hno := ai_not_pt_for real hid₂ hai
      exact hno (hb₂.symm.trans (hbytes.symm.trans hb₁))
  · have ha₂ : assumedInjective x₂.1 = true := by
      rcases hinj with h1 | h2
      · rw [hn₁] at h1; cases h1
      · exact h2
    rcases hs₂ with ⟨hm₂, _⟩ | ⟨hn₂, _⟩ | ⟨id₂, hid₂, _, hb₂, hai₂⟩
    · have ha₁ := (hpt₂ hm₂).2.1; rw [hn₁] at ha₁; cases ha₁
    · rw [hn₂] at ha₂; cases ha₂
    · exact notAnyAiNodeBytesFor_ne hsfx₁ hid₂ (hai₂ ha₂) (hbytes.trans hb₂)
  · rcases hs₂ with ⟨hm₂, hb₂⟩ | ⟨hn₂, hsfx₂⟩ | ⟨id₂, hid₂, hsh₂, hb₂, hai₂⟩
    · have hai := hai₁ (hpt₂ hm₂).2.1
      have hno := ai_not_pt_for real hid₁ hai
      exact hno (hb₁.symm.trans (hbytes.trans hb₂))
    · have ha₁ : assumedInjective x₁.1 = true := by
        rcases hinj with h1 | h2
        · exact h1
        · rw [hn₂] at h2; cases h2
      exact notAnyAiNodeBytesFor_ne hsfx₂ hid₁ (hai₁ ha₁) (hbytes.symm.trans hb₁)
    · have hai_or : (opOf id₁).isAI = true ∨ (opOf id₂).isAI = true := by
        rcases hinj with h1 | h2
        · exact Or.inl (hai₁ h1)
        · exact Or.inr (hai₂ h2)
      have hid_eq := dagPairwiseOk_eq_of_ai_for real hid₁ hid₂ hai_or
        (hb₁.symm.trans (hbytes.trans hb₂))
      exact hsh (hsh₁.trans (hid_eq ▸ hsh₂.symm))

theorem not_memoCollisionOn_of_safeMemoFor
    {real : Bool} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {known : DY.Bytes → Prop} {tr : ExecTrace} {vis : List VisEntry}
    {pts newTerms : List DY.Bytes}
    (hpts : plaintextTerms vis = pts)
    (hsend : ∀ t ∈ (vis.filter (·.kind == .send)).flatMap (·.terms),
      SafeMemoFor real interp S g pts t)
    (hsts : ∀ ls ∈ storedStates r tr,
      SafeMemoFor real interp S g pts (DY.Comparse.serialize ls))
    (hsec : ∀ t ∈ storedSecrets tr, SafeMemoFor real interp S g pts t)
    (hpt_safe : ∀ t ∈ pts, SafeMemoFor real interp S g pts t)
    (hnew : ∀ t ∈ newTerms, SafeMemoFor real interp S g pts t) :
    ¬ MemoCollisionOn interp r S g known tr vis newTerms [] := by
  rintro ⟨x₁, hx₁_raw, x₂, hx₂_raw, hsh, hinj, hpt₁, hpt₂, hbytes⟩
  rw [hpts, List.append_nil] at hpt₁ hpt₂
  obtain ⟨t₁, ht₁, hmx₁⟩ := List.mem_flatMap.mp hx₁_raw
  have hs₁ : SafeEntryFor real pts x₁ := hnew t₁ ht₁ x₁ hmx₁
  have hs₂ : SafeEntryFor real pts x₂ := by
    rcases List.mem_append.mp hx₂_raw with hx₂_pref | hx₂_new
    · obtain ⟨t₂, ht₂, hmx₂⟩ := List.mem_flatMap.mp hx₂_pref
      dsimp only [prefixTerms, principalTerms] at ht₂
      rw [hpts] at ht₂
      simp only [List.mem_append, List.mem_map] at ht₂
      rcases ht₂ with ((hsnd | ⟨ls, hls, rfl⟩) | hsc) | hpt
      · exact hsend t₂ hsnd x₂ hmx₂
      · exact hsts ls hls x₂ hmx₂
      · exact hsec t₂ hsc x₂ hmx₂
      · exact hpt_safe t₂ hpt x₂ hmx₂
    · obtain ⟨t₂, ht₂, hmx₂⟩ := List.mem_flatMap.mp hx₂_new
      exact hnew t₂ ht₂ x₂ hmx₂
  exact safeEntryFor_pair_no_collision hs₁ hs₂ hsh hinj hpt₁ hpt₂ hbytes

theorem not_memoCollisionOn_of_safeMemo
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {known : DY.Bytes → Prop} {tr : ExecTrace} {vis : List VisEntry}
    {pts newTerms : List DY.Bytes}
    (hpts : plaintextTerms vis = pts)
    (hsend : ∀ t ∈ (vis.filter (·.kind == .send)).flatMap (·.terms), SafeMemo S g pts t)
    (hsts : ∀ ls ∈ storedStates r tr, SafeMemo S g pts (DY.Comparse.serialize ls))
    (hsec : ∀ t ∈ storedSecrets tr, SafeMemo S g pts t)
    (hpt_safe : ∀ t ∈ pts, SafeMemo S g pts t)
    (hnew : ∀ t ∈ newTerms, SafeMemo S g pts t) :
    ¬ MemoCollisionOn dhRatchetI0 r S g known tr vis newTerms [] :=
  not_memoCollisionOn_of_safeMemoFor (real := false) hpts hsend hsts hsec hpt_safe hnew

end Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoCombinators
