/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.VDec.Lift.FnLift
public import ProofLib.Arm64.VDec.Lift.FnLiftFast
public import ProofLib.Arm64.BV.FastDecode

/-!
# Linear Byte-Chunk & Per-Block `decide +kernel` Certificate Composer (`VDec.Lift.FnCert`)

- **Layer / Role**: Untrusted proof infrastructure (`Role::Proof`, `0` TCB edits).
- **Purpose**:
  - Replaces `O(N^2)` global `word32OfBytesLE atom.bytes off` list-index scans in `checkFnMachAtom`
    with a single `O(N)` linear pass matching `atom.bytes` against per-block byte chunks plus
    independent `O(|block|)` per-block decode (`checkFnMachBlockBytes`) and lift
    (`liftFnBlockFast`) certificates composed via `List.Forall₂`.
  - Produces the exact same `checkFnDecompiled atom m hints fn = true` certificate consumed by
    `VDec.Lift.liftFnAtom_sound`, requiring zero changes to downstream proofs.
-/

public section

set_option autoImplicit false

namespace VDec.Lift

open Arm64 AtomSep AtomSep.ObjLink VDec.IR

/-- Pointwise relation over two equal-length lists (zero-overhead `List.Forall₂` replacement). -/
inductive ListForall2 {α β : Type _} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListForall2 R [] []
  | cons {a : α} {b : β} {xs : List α} {ys : List β} :
      R a b → ListForall2 R xs ys → ListForall2 R (a :: xs) (b :: ys)

theorem ListForall2.append {α β : Type _} {R : α → β → Prop}
    {xs1 xs2 : List α} {ys1 ys2 : List β}
    (h1 : ListForall2 R xs1 ys1) (h2 : ListForall2 R xs2 ys2) :
    ListForall2 R (xs1 ++ xs2) (ys1 ++ ys2) := by
  induction h1 with
  | nil => exact h2
  | cons ha _ ih => exact .cons ha ih

theorem ListForall2.append_zipIdx {α β : Type _} {R : α × Nat → β → Prop}
    {xs1 xs2 : List α} {ys1 ys2 : List β} {k : Nat} (k2 : Nat)
    (h1 : ListForall2 R (xs1.zipIdx k) ys1)
    (h2 : ListForall2 R (xs2.zipIdx k2) ys2)
    (hk : k + xs1.length = k2 := by decide +kernel) :
    ListForall2 R ((xs1 ++ xs2).zipIdx k) (ys1 ++ ys2) := by
  rw [List.zipIdx_append, hk]
  exact h1.append h2

/-! ## 1. Linear Byte-Chunk Matching & Fast Structural Equality Helpers -/

/-- Match `pre` as a prefix of `xs` in one linear pass, returning the remaining suffix.
    Uses 1-cons structural recursion (`List.rec`, zero `List.brecOn` overhead) and primitive
    `Nat.beq` on `BitVec.toNat`. -/
@[expose] def matchBytesPrefix : List (BitVec 8) → List (BitVec 8) → Option (List (BitVec 8))
  | rest, [] => some rest
  | b :: rest, c :: cs =>
      match Nat.beq b.toNat c.toNat with
      | true => matchBytesPrefix rest cs
      | false => none
  | [], _ :: _ => none

/-- Match `pre` as a prefix of `xs` while simultaneously accumulating `off + pre.length` in one
    linear pass (avoiding a second `List.length` pass in `chunksMatchStartOffs`). -/
@[expose] def matchBytesPrefixLen (off : Nat) :
    List (BitVec 8) → List (BitVec 8) → Option (Nat × List (BitVec 8))
  | rest, [] => some (off, rest)
  | b :: rest, c :: cs =>
      match Nat.beq b.toNat c.toNat with
      | true => matchBytesPrefixLen (off + 1) rest cs
      | false => none
  | [], _ :: _ => none

/-- Match `xs` in one linear pass against `(gap_i, blkBytes_i)` chunks followed by `tail`. -/
@[expose] def eqBytesGapped :
    List (BitVec 8) → List (List (BitVec 8) × List (BitVec 8)) → List (BitVec 8) → Bool
  | rest, [], tail =>
      match matchBytesPrefix rest tail with
      | some [] => true
      | _ => false
  | rest, (gap, bs) :: chs, tail =>
      match matchBytesPrefix rest gap with
      | some rest1 =>
          match matchBytesPrefix rest1 bs with
          | some rest2 => eqBytesGapped rest2 chs tail
          | none => false
      | none => false

/-- Check that cumulative byte offsets of `(gap_i, blkBytes_i)` chunks match every block's `startOff`. -/
@[expose] def chunksMatchStartOffs :
    Nat → List (List (BitVec 8) × List (BitVec 8)) → List FnMachBlock → Bool
  | _, [], [] => true
  | off, (gap, bs) :: chs, b :: blks =>
      let blkOff := off + gap.length
      Nat.beq b.startOff blkOff && chunksMatchStartOffs (blkOff + bs.length) chs blks
  | _, _, _ => false

/-- Fused single-pass check equivalent to `eqBytesGapped xs chunks tail && chunksMatchStartOffs off chunks blks`,
    eliminating the second `gap.length`/`bs.length` traversal over all atom bytes. -/
@[expose] def eqBytesGappedWithOffs (off : Nat) :
    List (BitVec 8) → List (List (BitVec 8) × List (BitVec 8)) → List (BitVec 8) →
    List FnMachBlock → Bool
  | rest, [], tail, [] =>
      match matchBytesPrefix rest tail with
      | some [] => true
      | _ => false
  | rest, (gap, bs) :: chs, tail, b :: blks =>
      match matchBytesPrefixLen off rest gap with
      | some (blkOff, rest1) =>
          match Nat.beq b.startOff blkOff with
          | false => false
          | true =>
              match matchBytesPrefixLen blkOff rest1 bs with
              | some (nextOff, rest2) => eqBytesGappedWithOffs nextOff rest2 chs tail blks
              | none => false
      | none => false
  | _, _, _, _ => false

private theorem byte_eq_of_nat_beq {b c : BitVec 8} (h : Nat.beq b.toNat c.toNat = true) : b = c :=
  BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h)

theorem matchBytesPrefix_eq : ∀ {xs pre rest : List (BitVec 8)},
    matchBytesPrefix xs pre = some rest → xs = pre ++ rest
  | rest, [], _, h => by simp [matchBytesPrefix] at h; subst h; rfl
  | [], _ :: _, _, h => by simp [matchBytesPrefix] at h
  | b :: xs, c :: cs, rest, h => by
      unfold matchBytesPrefix at h
      split at h
      · rename_i heq
        rw [byte_eq_of_nat_beq heq, matchBytesPrefix_eq h]; rfl
      · cases h

private theorem matchBytesPrefixLen_eq : ∀ {off off' : Nat} {xs pre rest : List (BitVec 8)},
    matchBytesPrefixLen off xs pre = some (off', rest) →
    xs = pre ++ rest ∧ off' = off + pre.length
  | _, _, rest, [], _, h => by simp [matchBytesPrefixLen] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | _, _, [], _ :: _, _, h => by simp [matchBytesPrefixLen] at h
  | off, off', b :: xs, c :: cs, rest, h => by
      unfold matchBytesPrefixLen at h
      split at h
      · rename_i heq
        have ⟨hxs, hoff⟩ := matchBytesPrefixLen_eq h
        refine ⟨?_, ?_⟩
        · rw [byte_eq_of_nat_beq heq, hxs]; rfl
        · simp [hoff]; omega
      · cases h

theorem eqBytesGapped_eq : ∀ {xs tail : List (BitVec 8)}
    {chunks : List (List (BitVec 8) × List (BitVec 8))},
    eqBytesGapped xs chunks tail = true →
    xs = (chunks.flatMap fun p => p.1 ++ p.2) ++ tail
  | xs, tail, [], h => by
      unfold eqBytesGapped at h
      cases hm : matchBytesPrefix xs tail with
      | none => simp [hm] at h
      | some r =>
          cases r with
          | nil => simpa using matchBytesPrefix_eq hm
          | cons _ _ => simp [hm] at h
  | xs, tail, (gap, bs) :: chs, h => by
      unfold eqBytesGapped at h
      cases h1 : matchBytesPrefix xs gap with
      | none => simp [h1] at h
      | some rest1 =>
          simp only [h1] at h
          cases h2 : matchBytesPrefix rest1 bs with
          | none => simp [h2] at h
          | some rest2 =>
              simp only [h2] at h
              rw [matchBytesPrefix_eq h1, matchBytesPrefix_eq h2, eqBytesGapped_eq h]
              simp [List.append_assoc]

theorem eqBytesGappedWithOffs_eq : ∀ {off : Nat} {xs tail : List (BitVec 8)}
    {chunks : List (List (BitVec 8) × List (BitVec 8))} {blks : List FnMachBlock},
    eqBytesGappedWithOffs off xs chunks tail blks = true →
    xs = (chunks.flatMap fun p => p.1 ++ p.2) ++ tail ∧ chunksMatchStartOffs off chunks blks = true
  | _, xs, tail, [], [], h => by
      unfold eqBytesGappedWithOffs at h
      cases hm : matchBytesPrefix xs tail with
      | none => simp [hm] at h
      | some r =>
          cases r with
          | nil => exact ⟨by simpa using matchBytesPrefix_eq hm, rfl⟩
          | cons _ _ => simp [hm] at h
  | _, _, _, [], _ :: _, h => by simp [eqBytesGappedWithOffs] at h
  | _, _, _, _ :: _, [], h => by simp [eqBytesGappedWithOffs] at h
  | off, xs, tail, (gap, bs) :: chs, b :: blks, h => by
      unfold eqBytesGappedWithOffs at h
      cases h1 : matchBytesPrefixLen off xs gap with
      | none => simp [h1] at h
      | some p1 =>
          rcases p1 with ⟨blkOff, rest1⟩
          simp only [h1] at h
          cases hoff : Nat.beq b.startOff blkOff with
          | false => simp [hoff] at h
          | true =>
              simp only [hoff] at h
              cases h2 : matchBytesPrefixLen blkOff rest1 bs with
              | none => simp [h2] at h
              | some p2 =>
                  rcases p2 with ⟨nextOff, rest2⟩
                  simp only [h2] at h
                  have ⟨hxs1, hlen1⟩ := matchBytesPrefixLen_eq h1
                  have ⟨hxs2, hlen2⟩ := matchBytesPrefixLen_eq h2
                  have ⟨hxs3, hchk⟩ := eqBytesGappedWithOffs_eq h
                  refine ⟨?_, ?_⟩
                  · rw [hxs1, hxs2, hxs3]; simp [List.append_assoc]
                  · unfold chunksMatchStartOffs
                    dsimp only []
                    rw [← hlen1, ← hlen2]
                    simp [hoff, hchk]

/-- Fast structural `List UInt8` equality (1-step `List.rec` + `Nat.beq`, zero `Decidable` proofs). -/
@[expose] def fastUInt8ListBeq : List UInt8 → List UInt8 → Bool
  | [], [] => true
  | x :: xs, y :: ys =>
      match Nat.beq x.toBitVec.toNat y.toBitVec.toNat with
      | true => fastUInt8ListBeq xs ys
      | false => false
  | _, _ => false

/-- Fast structural `String` equality (avoids `List.decEq` / `UInt8.decEq` proof allocation). -/
@[expose] def fastStrBeq (a b : String) : Bool :=
  fastUInt8ListBeq a.toByteArray.data.toList b.toByteArray.data.toList

@[expose] def fastBoolBeq : Bool → Bool → Bool
  | true, true => true
  | false, false => true
  | _, _ => false

@[expose] def fastIntBeq : Int → Int → Bool
  | .ofNat n, .ofNat m => Nat.beq n m
  | .negSucc n, .negSucc m => Nat.beq n m
  | _, _ => false

/-- Fast `AtomId` equality checking `idx` (`Nat.beq`) BEFORE `unit` (`String`). -/
@[expose] def fastAtomIdBeq (a b : AtomId) : Bool :=
  match Nat.beq a.idx b.idx with
  | false => false
  | true => fastStrBeq a.unit b.unit

/-- Fast `TargetRef` equality checking `Nat`/`Bool` discriminants BEFORE `String`. -/
@[expose] def fastTargetRefBeq : TargetRef → TargetRef → Bool
  | .atom id1 o1, .atom id2 o2 =>
      match Nat.beq o1 o2 with
      | false => false
      | true => fastAtomIdBeq id1 id2
  | .sym n1 w1, .sym n2 w2 =>
      match fastBoolBeq w1 w2 with
      | false => false
      | true => fastStrBeq n1 n2
  | _, _ => false

/-- Direct 1-step `List` indexing without `GetElem?` typeclass dispatch. -/
@[expose] def listGetFast {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGetFast xs n

private theorem fastUInt8ListBeq_eq : ∀ xs ys : List UInt8,
    fastUInt8ListBeq xs ys = decide (xs = ys)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
      unfold fastUInt8ListBeq
      cases h : Nat.beq x.toBitVec.toNat y.toBitVec.toNat with
      | true =>
          have hxy : x = y :=
            UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h))
          subst hxy
          rw [fastUInt8ListBeq_eq xs ys]
          by_cases hxs : xs = ys <;> simp [hxs]
      | false =>
          have hne : x ≠ y := fun hxy => by
            subst hxy; simp [Nat.beq_refl] at h
          simp [hne]

private theorem fastStrBeq_eq (a b : String) : fastStrBeq a b = (a == b) := by
  unfold fastStrBeq
  rw [fastUInt8ListBeq_eq]
  rcases a with ⟨⟨⟨as⟩⟩, ha⟩
  rcases b with ⟨⟨⟨bs⟩⟩, hb⟩
  by_cases h : as = bs
  · subst h; simp
  · have hne : (String.ofByteArray ⟨⟨as⟩⟩ ha) ≠ (String.ofByteArray ⟨⟨bs⟩⟩ hb) := fun heq =>
      h (congrArg (fun s => s.toByteArray.data.toList) heq)
    simp [h, beq_false_of_ne hne]

private theorem fastBoolBeq_eq : ∀ a b : Bool, fastBoolBeq a b = (a == b)
  | true, true => rfl
  | true, false => rfl
  | false, true => rfl
  | false, false => rfl

private theorem fastIntBeq_eq : ∀ a b : Int, fastIntBeq a b = (a == b)
  | .ofNat n, .ofNat m => by
      unfold fastIntBeq; dsimp only []
      cases h : Nat.beq n m with
      | true => rw [Nat.eq_of_beq_eq_true h]; simp
      | false =>
          have hne : Int.ofNat n ≠ Int.ofNat m := fun heq =>
            Nat.ne_of_beq_eq_false h (Int.ofNat.inj heq)
          exact (beq_false_of_ne hne).symm
  | .negSucc n, .negSucc m => by
      unfold fastIntBeq; dsimp only []
      cases h : Nat.beq n m with
      | true => rw [Nat.eq_of_beq_eq_true h]; simp
      | false =>
          have hne : Int.negSucc n ≠ Int.negSucc m := fun heq =>
            Nat.ne_of_beq_eq_false h (Int.negSucc.inj heq)
          exact (beq_false_of_ne hne).symm
  | .ofNat _, .negSucc _ => rfl
  | .negSucc _, .ofNat _ => rfl

private theorem fastAtomIdBeq_eq (a b : AtomId) : fastAtomIdBeq a b = (a == b) := by
  rcases a with ⟨u1, i1⟩; rcases b with ⟨u2, i2⟩
  unfold fastAtomIdBeq
  change (match Nat.beq i1 i2 with | false => false | true => fastStrBeq u1 u2) =
    (u1 == u2 && i1 == i2)
  rw [fastStrBeq_eq]
  cases hi : Nat.beq i1 i2 with
  | true =>
      have : i1 = i2 := Nat.eq_of_beq_eq_true hi
      subst this; simp
  | false =>
      have : (i1 == i2) = false := beq_false_of_ne (Nat.ne_of_beq_eq_false hi)
      simp [this]

private theorem fastTargetRefBeq_eq : ∀ a b : TargetRef, fastTargetRefBeq a b = (a == b)
  | .atom id1 o1, .atom id2 o2 => by
      unfold fastTargetRefBeq
      change (match Nat.beq o1 o2 with | false => false | true => fastAtomIdBeq id1 id2) =
        (id1 == id2 && o1 == o2)
      rw [fastAtomIdBeq_eq]
      cases ho : Nat.beq o1 o2 with
      | true =>
          have : o1 = o2 := Nat.eq_of_beq_eq_true ho
          subst this; simp
      | false =>
          have : (o1 == o2) = false := beq_false_of_ne (Nat.ne_of_beq_eq_false ho)
          simp [this]
  | .sym n1 w1, .sym n2 w2 => by
      unfold fastTargetRefBeq
      change (match fastBoolBeq w1 w2 with | false => false | true => fastStrBeq n1 n2) =
        (n1 == n2 && w1 == w2)
      rw [fastBoolBeq_eq, fastStrBeq_eq]
      cases w1 <;> cases w2 <;> simp
  | .atom _ _, .sym _ _ => rfl
  | .sym _ _, .atom _ _ => rfl

private theorem listGetFast_eq {α : Type} : ∀ (xs : List α) (n : Nat),
    listGetFast xs n = xs[n]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, n + 1 => listGetFast_eq xs n

/-! ## 2. Per-Block `O(1)`-Per-Instruction Byte-Slice Checker -/

/-- Assemble a 32-bit little-endian instruction word directly from 4 consecutive bytes. -/
@[expose] def word32Of4Bytes (b0 b1 b2 b3 : BitVec 8) : BitVec 32 :=
  b3 ++ b2 ++ b1 ++ b0

theorem word32OfBytesLE_append_cons4 (pre : List (BitVec 8)) (b0 b1 b2 b3 : BitVec 8)
    (post : List (BitVec 8)) :
    word32OfBytesLE (pre ++ b0 :: b1 :: b2 :: b3 :: post) pre.length = word32Of4Bytes b0 b1 b2 b3 := by
  simp only [word32OfBytesLE, word32Of4Bytes, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_refl _),
    List.getElem?_append_right (by omega : pre.length ≤ pre.length + 1),
    List.getElem?_append_right (by omega : pre.length ≤ pre.length + 2),
    List.getElem?_append_right (by omega : pre.length ≤ pre.length + 3)]
  have h0 : pre.length - pre.length = 0 := Nat.sub_self _
  have h1 : pre.length + 1 - pre.length = 1 := by omega
  have h2 : pre.length + 2 - pre.length = 2 := by omega
  have h3 : pre.length + 3 - pre.length = 3 := by omega
  rw [h0, h1, h2, h3]
  rfl

/-- Check one 4-byte `FnMachInst` against its pre-fetched 32-bit instruction word `w` at byte offset `off`. -/
@[expose] def checkFnMachInstWord (relocs : List RelocSite) (off : Nat) (w : BitVec 32)
    (mi : FnMachInst) : Bool :=
  if !(decide (off % 4 = 0)) then false
  else
    match mi.reloc with
    | .none =>
        (relocSiteAt relocs off).isNone && (Arm64.decode w == some mi.inst)
    | .call26 _ target argCount retCount _ addend vargCount vretCount
    | .call26Sret _ target argCount retCount _ addend vargCount vretCount =>
        match relocSiteAt relocs off with
        | some r =>
            (r.kind == .call26) &&
            (r.addend == addend) &&
            validCallAddend target addend &&
            (r.target == target) &&
            ((w &&& 0xfc000000#32) == 0x94000000#32) &&
            decide (argCount ≤ 8) &&
            decide (retCount ≤ 2) &&
            decide (vargCount ≤ 8) &&
            decide (vretCount ≤ 8)
        | none => false
    | .jump26 _ target argCount addend vargCount
    | .jump26Sret _ target argCount addend vargCount =>
        match relocSiteAt relocs off with
        | some r =>
            (r.kind == .jump26) &&
            (r.addend == addend) &&
            validCallAddend target addend &&
            (r.target == target) &&
            ((w &&& 0xfc000000#32) == 0x14000000#32) &&
            decide (argCount ≤ 8) &&
            decide (vargCount ≤ 8)
        | none => false
    | .adrpAdd _ _ _ _ | .gotPair _ _ _ | .stackProbeLoop _ _ _ => false
    | .adrpPage _ target addend rd =>
        match relocSiteAt relocs off with
        | some r =>
            (r.kind == .adrpHi21) &&
            (r.target == target) &&
            (r.addend == addend) &&
            notRelaxableAdrpAt relocs off r &&
            ((w &&& 0x9f000000#32) == 0x90000000#32) &&
            (Reg.fromZRBits (w.extractLsb' 0 5) == rd) &&
            (rd != .xzr) &&
            (w.extractLsb' 0 5 != 31#5)
        | none => false
    | .addLo12 _ target addend rd rn =>
        match relocSiteAt relocs off with
        | some r =>
            (r.kind == .addLo12) &&
            (r.target == target) &&
            (r.addend == addend) &&
            notRelaxableAddLo12At relocs off r &&
            ((w &&& 0xffc00000#32) == 0x91000000#32) &&
            (Reg.fromSPBits (w.extractLsb' 0 5) == rd) &&
            (Reg.fromSPBits (w.extractLsb' 5 5) == rn) &&
            (rd != .sp) &&
            (rn != .sp)
        | none => false
    | .adrGotPage _ target rd =>
        match relocSiteAt relocs off with
        | some r =>
            (r.kind == .adrGotPage) &&
            (r.target == target) &&
            (r.addend == 0) &&
            notRelaxableAdrGotAt relocs off r &&
            ((w &&& 0x9f000000#32) == 0x90000000#32) &&
            (Reg.fromZRBits (w.extractLsb' 0 5) == rd) &&
            (rd != .xzr) &&
            (w.extractLsb' 0 5 != 31#5)
        | none => false
    | .ld64GotLo12 _ target rt rn =>
        match relocSiteAt relocs off with
        | some r =>
            (r.kind == .ld64GotLo12Nc) &&
            (r.target == target) &&
            (r.addend == 0) &&
            notRelaxableGotLdrAt relocs off r &&
            ((w &&& 0xffc00000#32) == 0xf9400000#32) &&
            (Reg.fromZRBits (w.extractLsb' 0 5) == rt) &&
            (Reg.fromSPBits (w.extractLsb' 5 5) == rn) &&
            (rt != .xzr) &&
            (rn != .sp) &&
            (w.extractLsb' 0 5 != 31#5) &&
            (w.extractLsb' 5 5 != 31#5)
        | none => false
    | .ldstLo12 _ target addend kind =>
        match isLdstLo12Kind kind, AtomSep.lo12RelocScale? kind, relocSiteAt relocs off with
        | true, some scale, some r =>
            (r.kind == kind) &&
            (r.target == target) &&
            (r.addend == addend) &&
            (Arm64.decode w == some mi.inst) &&
            (AtomSep.decodeLo12MemWord? scale w 0#64 == some mi.inst)
        | _, _, _ => false
    | .blr argCount retCount _ _ vargCount vretCount =>
        (relocSiteAt relocs off).isNone &&
        (Arm64.decode w == some mi.inst) &&
        decide (argCount ≤ 8) &&
        decide (retCount ≤ 2) &&
        decide (vargCount ≤ 8) &&
        decide (vretCount ≤ 8)
    | .tailBr argCount vargCount =>
        (relocSiteAt relocs off).isNone &&
        (Arm64.decode w == some mi.inst) &&
        decide (argCount ≤ 8) &&
        decide (vargCount ≤ 8)
    | .adrAnchor anchorOff =>
        (relocSiteAt relocs off).isNone &&
        (Arm64.decode w == some mi.inst) &&
        match mi.inst with
        | .adr false rd imm =>
            (BitVec.ofNat 64 off + imm == BitVec.ofNat 64 anchorOff) &&
            (rd != .sp) &&
            (rd != .xzr)
        | _ => false
    | .jumpTable cases =>
        (relocSiteAt relocs off).isNone &&
        (Arm64.decode w == some mi.inst) &&
        (match mi.inst with
         | .br rn => (rn != .sp) && (rn != .xzr)
         | _ => false) &&
        !cases.isEmpty
    | .selfCall _ argCount retCount _ _ vargCount vretCount =>
        (relocSiteAt relocs off).isNone &&
        (Arm64.decode w == some mi.inst) &&
        decide (argCount ≤ 8) &&
        decide (retCount ≤ 2) &&
        decide (vargCount ≤ 8) &&
        decide (vretCount ≤ 8) &&
        match mi.inst with
        | .bl imm => BitVec.ofNat 64 off + imm == 0#64
        | _ => false
    | .selfTailCall _ argCount _ vargCount =>
        (relocSiteAt relocs off).isNone &&
        (Arm64.decode w == some mi.inst) &&
        decide (argCount ≤ 8) &&
        decide (vargCount ≤ 8) &&
        match mi.inst with
        | .b imm => BitVec.ofNat 64 off + imm == 0#64
        | _ => false

/-- Check one 8-byte `.adrpAdd` or `.gotPair` `FnMachInst` against its two pre-fetched 32-bit words `(w0, w1)` at `off`. -/
@[expose] def checkFnMachInstWords2 (relocs : List RelocSite) (off : Nat) (w0 w1 : BitVec 32)
    (mi : FnMachInst) : Bool :=
  if !(decide (off % 4 = 0)) then false
  else
    match mi.reloc with
    | .adrpAdd _ target addend rd =>
        match relaxableAdrpAddWords relocs off w0 w1 with
        | some (rdBits, r) =>
            (Reg.fromZRBits (rdBits.setWidth 5) == rd) &&
            (r.target == target) &&
            (r.addend == addend)
        | none => false
    | .gotPair _ target rd =>
        match relaxableGotPairWords relocs off w0 w1 with
        | some (rdBits, r) =>
            (Reg.fromZRBits (rdBits.setWidth 5) == rd) &&
            (r.target == target) &&
            (rd != .xzr)
        | none => false
    | _ => false

/-- Check one 16-byte `.stackProbeLoop` `FnMachInst` against its four pre-fetched 32-bit words
    `(w0, w1, w2, w3)` at `off`. -/
@[expose] def checkFnMachInstWords4 (relocs : List RelocSite) (off : Nat)
    (w0 w1 w2 w3 : BitVec 32) (mi : FnMachInst) : Bool :=
  if !(decide (off % 4 = 0)) then false
  else
    match mi.reloc with
    | .stackProbeLoop limReg stepPages strBeforeCmp =>
        (relocSiteAt relocs off).isNone &&
        (relocSiteAt relocs (off + 4)).isNone &&
        (relocSiteAt relocs (off + 8)).isNone &&
        (relocSiteAt relocs (off + 12)).isNone &&
        checkStackProbeWords limReg stepPages strBeforeCmp w0 w1 w2 w3
    | _ => false

/-- Linear single-pass checker of a byte slice against a list of `FnMachInst`s. -/
@[expose] def checkFnMachBytes (relocs : List RelocSite) :
    Nat → List (BitVec 8) → List FnMachInst → Bool
  | _, [], [] => true
  | off, bs, mi :: miRest =>
      match mi.reloc with
      | .adrpAdd _ _ _ _ | .gotPair _ _ _ =>
          match bs with
          | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: bsRest =>
              checkFnMachInstWords2 relocs off
                (word32Of4Bytes b0 b1 b2 b3) (word32Of4Bytes b4 b5 b6 b7) mi &&
              checkFnMachBytes relocs (off + 8) bsRest miRest
          | _ => false
      | .stackProbeLoop _ _ _ =>
          match bs with
          | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
            b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: bsRest =>
              checkFnMachInstWords4 relocs off
                (word32Of4Bytes b0 b1 b2 b3) (word32Of4Bytes b4 b5 b6 b7)
                (word32Of4Bytes b8 b9 b10 b11) (word32Of4Bytes b12 b13 b14 b15) mi &&
              checkFnMachBytes relocs (off + 16) bsRest miRest
          | _ => false
      | _ =>
          match bs with
          | b0 :: b1 :: b2 :: b3 :: bsRest =>
              checkFnMachInstWord relocs off (word32Of4Bytes b0 b1 b2 b3) mi &&
              checkFnMachBytes relocs (off + 4) bsRest miRest
          | _ => false
  | _, _, _ => false

/-! ## 2b. Linear `O(N + |relocs|)` Sorted Relocation Cursor -/

/-- Auxiliary strict-monotonicity check: every entry in `rs` has offset strictly greater than
    the preceding entry, starting above `prev`. -/
@[expose] def relocsStrictlySortedAux (prev : Nat) : List RelocSite → Bool
  | [] => true
  | r :: rest => Nat.blt prev r.offset && relocsStrictlySortedAux r.offset rest

/-- Check in a single `O(|rs|)` pass that relocation offsets in `rs` are strictly increasing. -/
@[expose] def relocsStrictlySorted : List RelocSite → Bool
  | [] => true
  | r :: rest => relocsStrictlySortedAux r.offset rest

/-- Drop all leading relocation entries with `r.offset < off`. -/
@[expose] def advanceRelocs (off : Nat) : List RelocSite → List RelocSite
  | [] => []
  | r :: rest =>
      match Nat.blt r.offset off with
      | true => advanceRelocs off rest
      | false => r :: rest

/-- Advance `rs` to `off` and inspect whether a relocation sits at `off`.
    Returns `(some r, rest)` when `r.offset == off`, or `(none, rs')` where `rs'` starts at the
    first relocation with offset `> off`. -/
@[expose] def peekRelocAt (off : Nat) (rs : List RelocSite) : Option RelocSite × List RelocSite :=
  match advanceRelocs off rs with
  | [] => (none, [])
  | r :: rest =>
      match Nat.beq r.offset off with
      | true => (some r, rest)
      | false => (none, r :: rest)

/-- Cursor invariant: `cur` is strictly sorted and agrees with `orig` on all `relocSiteAt`
    queries at offsets `≥ bound`. -/
def RelocCursorInv (orig cur : List RelocSite) (bound : Nat) : Prop :=
  relocsStrictlySorted cur = true ∧
  ∀ q, bound ≤ q → relocSiteAt cur q = relocSiteAt orig q

theorem relocsStrictlySortedAux_spec :
    ∀ {prev : Nat} {rs : List RelocSite},
      relocsStrictlySortedAux prev rs = true →
      relocsStrictlySorted rs = true ∧ ∀ r ∈ rs, prev < r.offset
  | _, [], _ => ⟨rfl, fun _ h => nomatch h⟩
  | prev, r :: rest, h => by
      simp only [relocsStrictlySortedAux, Bool.and_eq_true] at h
      obtain ⟨hltb, hrest⟩ := h
      have hlt : prev < r.offset := Nat.blt_eq.mp hltb
      have ⟨_, hall⟩ := relocsStrictlySortedAux_spec hrest
      refine ⟨hrest, fun r' hr' => ?_⟩
      cases hr' with
      | head => exact hlt
      | tail _ hmem => exact Nat.lt_trans hlt (hall r' hmem)

theorem relocsStrictlySorted_tail {r : RelocSite} {rest : List RelocSite}
    (h : relocsStrictlySorted (r :: rest) = true) :
    relocsStrictlySorted rest = true ∧ ∀ r' ∈ rest, r.offset < r'.offset :=
  relocsStrictlySortedAux_spec h

theorem relocSiteAt_eq_none_of_all_gt {rs : List RelocSite} {q : Nat}
    (hgt : ∀ r ∈ rs, q < r.offset) :
    relocSiteAt rs q = none := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
      have hlt : q < r.offset := hgt r (List.mem_cons_self ..)
      have hne : (r.offset == q) = false := beq_false_of_ne (Nat.ne_of_gt hlt)
      simp only [relocSiteAt, List.find?_cons, hne]
      exact ih (fun r' hr' => hgt r' (List.mem_cons_of_mem r hr'))

theorem relocsStrictlySorted_advanceRelocs (off : Nat) :
    ∀ {rs : List RelocSite},
      relocsStrictlySorted rs = true →
      relocsStrictlySorted (advanceRelocs off rs) = true
  | [], _ => rfl
  | r :: rest, h => by
      unfold advanceRelocs
      split
      · exact relocsStrictlySorted_advanceRelocs off (relocsStrictlySorted_tail h).1
      · exact h

theorem relocSiteAt_advanceRelocs (off q : Nat) (hq : off ≤ q) :
    ∀ (rs : List RelocSite),
      relocSiteAt (advanceRelocs off rs) q = relocSiteAt rs q
  | [] => rfl
  | r :: rest => by
      unfold advanceRelocs
      split
      · rename_i hltb
        have hlt : r.offset < off := Nat.blt_eq.mp hltb
        have hne : (r.offset == q) = false := beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt hq))
        rw [relocSiteAt_advanceRelocs off q hq rest]
        simp only [relocSiteAt, List.find?_cons, hne]
      · rfl

theorem advanceRelocs_head_ge (off : Nat) :
    ∀ {rs : List RelocSite} {r : RelocSite} {rest : List RelocSite},
      advanceRelocs off rs = r :: rest → off ≤ r.offset
  | [], _, _, h => by simp [advanceRelocs] at h
  | r0 :: rest0, r, rest, h => by
      unfold advanceRelocs at h
      split at h
      · exact advanceRelocs_head_ge off h
      · rename_i hgeb
        cases h
        have hnot : ¬r0.offset < off := fun hlt => by
          have : Nat.blt r0.offset off = true := Nat.blt_eq.mpr hlt
          rw [this] at hgeb; cases hgeb
        exact Nat.le_of_not_lt hnot

theorem RelocCursorInv.of_sorted {rs : List RelocSite}
    (h : relocsStrictlySorted rs = true) :
    RelocCursorInv rs rs 0 :=
  ⟨h, fun _ _ => rfl⟩

theorem RelocCursorInv.mono {orig cur : List RelocSite} {b1 b2 : Nat}
    (hinv : RelocCursorInv orig cur b1) (hle : b1 ≤ b2) :
    RelocCursorInv orig cur b2 :=
  ⟨hinv.1, fun q hq => hinv.2 q (Nat.le_trans hle hq)⟩

theorem RelocCursorInv.advance {orig cur : List RelocSite} {bound off : Nat}
    (hinv : RelocCursorInv orig cur bound) (hoff : bound ≤ off) :
    RelocCursorInv orig (advanceRelocs off cur) off :=
  ⟨relocsStrictlySorted_advanceRelocs off hinv.1, fun q hq => by
    rw [relocSiteAt_advanceRelocs off q hq cur]
    exact hinv.2 q (Nat.le_trans hoff hq)⟩

theorem advanceRelocs_cases_relocSiteAt {orig rs : List RelocSite} {bound off : Nat}
    (hinv : RelocCursorInv orig rs bound) (hoff : bound ≤ off) :
    match advanceRelocs off rs with
    | [] => relocSiteAt orig off = none
    | r :: rest =>
        if r.offset == off then
          relocSiteAt orig off = some r ∧ RelocCursorInv orig rest (off + 1)
        else
          relocSiteAt orig off = none := by
  have hadv := hinv.advance hoff
  cases h : advanceRelocs off rs with
  | nil =>
      have hq := hadv.2 off (Nat.le_refl _)
      rw [h] at hq
      exact hq.symm
  | cons r rest =>
      have hq := hadv.2 off (Nat.le_refl _)
      rw [h] at hq
      have hge : off ≤ r.offset := advanceRelocs_head_ge off h
      have hsorted : relocsStrictlySorted (r :: rest) = true := by rw [← h]; exact hadv.1
      by_cases heq : (r.offset == off) = true
      · simp only [heq, ↓reduceIte]
        have hfind : relocSiteAt (r :: rest) off = some r := by
          simp only [relocSiteAt, List.find?_cons, heq]
        have hr_off : r.offset = off := beq_iff_eq.mp heq
        refine ⟨by rw [← hq, hfind], ?_, ?_⟩
        · exact (relocsStrictlySorted_tail hsorted).1
        · intro q hq'
          have hne : (r.offset == q) = false := beq_false_of_ne (by omega)
          have hq_orig := hadv.2 q (by omega)
          rw [h] at hq_orig
          simp only [relocSiteAt, List.find?_cons, hne] at hq_orig
          exact hq_orig
      · have hfalse : (r.offset == off) = false := Bool.eq_false_iff.mpr heq
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        have hne : r.offset ≠ off := fun h' => heq (beq_iff_eq.mpr h')
        have hlt : off < r.offset := Nat.lt_of_le_of_ne hge hne.symm
        have hall : ∀ r' ∈ r :: rest, off < r'.offset := by
          intro r' hr'
          cases hr' with
          | head => exact hlt
          | tail _ hmem => exact Nat.lt_trans hlt ((relocsStrictlySorted_tail hsorted).2 r' hmem)
        have hnone : relocSiteAt (r :: rest) off = none := relocSiteAt_eq_none_of_all_gt hall
        rw [← hq, hnone]

/-- Exact equivalence: on a strictly sorted cursor satisfying `RelocCursorInv orig rs bound`,
    `(peekRelocAt off rs).1` equals `relocSiteAt orig off` for every `off ≥ bound`. -/
theorem peekRelocAt_fst_eq {orig rs : List RelocSite} {bound off : Nat}
    (hinv : RelocCursorInv orig rs bound) (hoff : bound ≤ off) :
    (peekRelocAt off rs).1 = relocSiteAt orig off := by
  have hcase := advanceRelocs_cases_relocSiteAt hinv hoff
  unfold peekRelocAt
  cases h : advanceRelocs off rs with
  | nil => simp only [h] at hcase; exact hcase.symm
  | cons r rest =>
      simp only [h] at hcase ⊢
      cases hbeq : Nat.beq r.offset off
      · have hfalse : (r.offset == off) = false := beq_false_of_ne (fun he => by rw [he, Nat.beq_refl] at hbeq; cases hbeq)
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hcase
        exact hcase.symm
      · have heq : (r.offset == off) = true := beq_iff_eq.mpr (Nat.eq_of_beq_eq_true hbeq)
        simp only [heq, ↓reduceIte] at hcase
        exact hcase.1.symm

/-- Advancing via `peekRelocAt off rs` preserves `RelocCursorInv` at `off + 1`. -/
theorem peekRelocAt_snd_inv {orig rs : List RelocSite} {bound off : Nat}
    (hinv : RelocCursorInv orig rs bound) (hoff : bound ≤ off) :
    RelocCursorInv orig (peekRelocAt off rs).2 (off + 1) := by
  have hcase := advanceRelocs_cases_relocSiteAt hinv hoff
  have hadv := hinv.advance hoff
  unfold peekRelocAt
  cases h : advanceRelocs off rs with
  | nil =>
      rw [h] at hadv
      exact hadv.mono (Nat.le_succ off)
  | cons r rest =>
      simp only [h] at hcase ⊢
      cases hbeq : Nat.beq r.offset off
      · rw [h] at hadv
        exact hadv.mono (Nat.le_succ off)
      · have heq : (r.offset == off) = true := beq_iff_eq.mpr (Nat.eq_of_beq_eq_true hbeq)
        simp only [heq, ↓reduceIte] at hcase
        exact hcase.2

/-- Direct sorted-list equivalence between `(peekRelocAt off rs).1` and `relocSiteAt rs off`. -/
theorem peekRelocAt_eq_relocSiteAt {rs : List RelocSite} {off : Nat}
    (hsorted : relocsStrictlySorted rs = true) :
    (peekRelocAt off rs).1 = relocSiteAt rs off :=
  peekRelocAt_fst_eq (RelocCursorInv.of_sorted hsorted) (Nat.zero_le off)

/-- Helper for `.adrpAdd` relaxation check given pre-fetched relocation sites `(r1?, r2?)`. -/
@[expose] def relaxableAdrpAddFromSites (r1? r2? : Option RelocSite) (w0 w1 : BitVec 32) :
    Option (BitVec 32 × RelocSite) :=
  match r1? with
  | none => none
  | some r1 =>
    if r1.kind != .adrpHi21 then none
    else
      match r2? with
      | none => none
      | some r2 =>
        let rd := w0 &&& 0x1f#32
        if r2.kind == .addLo12 &&
           r1.target == r2.target &&
           r1.addend == r2.addend &&
           isAdrpWord w0 &&
           isAdrpWord (0x90000000#32 ||| rd) &&
           isAddImm64Word w1 &&
           rd == (w1 &&& 0x1f#32) &&
           rd == ((w1 >>> 5) &&& 0x1f#32) &&
           rd != 0x1f#32 then
          some (rd, r1)
        else
          none

/-- Helper for `notRelaxableAdrpAt` given pre-fetched relocation site `r2?` at `off + 4`. -/
@[expose] def notRelaxableAdrpFromNext (r2? : Option RelocSite) (r : RelocSite) : Bool :=
  match r2? with
  | some r2 => !(r2.kind == .addLo12 && r2.target == r.target && r2.addend == r.addend)
  | none => true

/-- Helper for `notRelaxableAddLo12At` given pre-fetched relocation site `r1?` at `off - 4`. -/
@[expose] def notRelaxableAddLo12FromPrev (off : Nat) (r1? : Option RelocSite) (r : RelocSite) : Bool :=
  if decide (off < 4) then true
  else
    match r1? with
    | some r1 => !(r1.kind == .adrpHi21 && r1.target == r.target && r1.addend == r.addend)
    | none => true

/-- Helper for `.gotPair` relaxation check given pre-fetched relocation sites `(r1?, r2?)`. -/
@[expose] def relaxableGotPairFromSites (r1? r2? : Option RelocSite) (w0 w1 : BitVec 32) :
    Option (BitVec 32 × RelocSite) :=
  match r1? with
  | none => none
  | some r1 =>
    if r1.kind != .adrGotPage || r1.addend != 0 then none
    else
      match r2? with
      | none => none
      | some r2 =>
        let rd := w0 &&& 0x1f#32
        if r2.kind == .ld64GotLo12Nc &&
           r1.target == r2.target &&
           r2.addend == 0 &&
           isAdrpWord w0 &&
           Arm64.Obj.isLdr64UnsignedWord w1 &&
           rd == (w1 &&& 0x1f#32) &&
           rd == ((w1 >>> 5) &&& 0x1f#32) &&
           rd != 0x1f#32 then
          some (rd, r1)
        else
          none

/-- Helper for `notRelaxableAdrGotAt` given pre-fetched relocation site `r2?` at `off + 4`. -/
@[expose] def notRelaxableAdrGotFromNext (r2? : Option RelocSite) (r : RelocSite) : Bool :=
  if r.addend != 0 then true
  else
    match r2? with
    | some r2 => !(r2.kind == .ld64GotLo12Nc && r2.target == r.target && r2.addend == 0)
    | none => true

/-- Helper for `notRelaxableGotLdrAt` given pre-fetched relocation site `r1?` at `off - 4`. -/
@[expose] def notRelaxableGotLdrFromPrev (off : Nat) (r1? : Option RelocSite) (r : RelocSite) : Bool :=
  if r.addend != 0 || decide (off < 4) then true
  else
    match r1? with
    | some r1 => !(r1.kind == .adrGotPage && r1.target == r.target && r1.addend == 0)
    | none => true

/-- Check one 4-byte `FnMachInst` against its pre-fetched 32-bit word `w` at byte offset `off`
    using a sorted relocation cursor `rs` positioned at `≤ off - 4`.
    Pattern-matches `advanceRelocs` directly so kernel reduction never nests cursor thunks. -/
@[expose] def checkFnMachInstWordCursor (rs : List RelocSite) (off : Nat) (w : BitVec 32)
    (mi : FnMachInst) : Bool × List RelocSite :=
  if !(decide (off % 4 = 0)) then (false, rs)
  else
    match mi.reloc with
    | .none =>
        match advanceRelocs off rs with
        | [] => (Arm64.decode w == some mi.inst, [])
        | r :: rest =>
            if r.offset == off then (false, r :: rest)
            else (Arm64.decode w == some mi.inst, r :: rest)
    | .call26 _ target argCount retCount _ addend vargCount vretCount
    | .call26Sret _ target argCount retCount _ addend vargCount vretCount =>
        match advanceRelocs off rs with
        | [] => (false, [])
        | r :: rest =>
            if r.offset == off then
              ((r.kind == .call26) &&
               (r.addend == addend) &&
               validCallAddend target addend &&
               (r.target == target) &&
               ((w &&& 0xfc000000#32) == 0x94000000#32) &&
               decide (argCount ≤ 8) &&
               decide (retCount ≤ 2) &&
               decide (vargCount ≤ 8) &&
               decide (vretCount ≤ 8), r :: rest)
            else (false, r :: rest)
    | .jump26 _ target argCount addend vargCount
    | .jump26Sret _ target argCount addend vargCount =>
        match advanceRelocs off rs with
        | [] => (false, [])
        | r :: rest =>
            if r.offset == off then
              ((r.kind == .jump26) &&
               (r.addend == addend) &&
               validCallAddend target addend &&
               (r.target == target) &&
               ((w &&& 0xfc000000#32) == 0x14000000#32) &&
               decide (argCount ≤ 8) &&
               decide (vargCount ≤ 8), r :: rest)
            else (false, r :: rest)
    | .adrpAdd _ _ _ _ | .gotPair _ _ _ | .stackProbeLoop _ _ _ => (false, rs)
    | .adrpPage _ target addend rd =>
        match advanceRelocs off rs with
        | [] => (false, [])
        | r :: rest =>
            if r.offset == off then
              ((r.kind == .adrpHi21) &&
               (r.target == target) &&
               (r.addend == addend) &&
               notRelaxableAdrpFromNext (peekRelocAt (off + 4) rest).1 r &&
               ((w &&& 0x9f000000#32) == 0x90000000#32) &&
               (Reg.fromZRBits (w.extractLsb' 0 5) == rd) &&
               (rd != .xzr) &&
               (w.extractLsb' 0 5 != 31#5), r :: rest)
            else (false, r :: rest)
    | .addLo12 _ target addend rd rn =>
        match (if decide (off < 4) then (none, rs) else peekRelocAt (off - 4) rs) with
        | (rPrev?, rs1) =>
            match advanceRelocs off rs1 with
            | [] => (false, [])
            | r :: rest =>
                if r.offset == off then
                  ((r.kind == .addLo12) &&
                   (r.target == target) &&
                   (r.addend == addend) &&
                   notRelaxableAddLo12FromPrev off rPrev? r &&
                   ((w &&& 0xffc00000#32) == 0x91000000#32) &&
                   (Reg.fromSPBits (w.extractLsb' 0 5) == rd) &&
                   (Reg.fromSPBits (w.extractLsb' 5 5) == rn) &&
                   (rd != .sp) &&
                   (rn != .sp), r :: rest)
                else (false, r :: rest)
    | .adrGotPage _ target rd =>
        match advanceRelocs off rs with
        | [] => (false, [])
        | r :: rest =>
            if r.offset == off then
              ((r.kind == .adrGotPage) &&
               (r.target == target) &&
               (r.addend == 0) &&
               notRelaxableAdrGotFromNext (peekRelocAt (off + 4) rest).1 r &&
               ((w &&& 0x9f000000#32) == 0x90000000#32) &&
               (Reg.fromZRBits (w.extractLsb' 0 5) == rd) &&
               (rd != .xzr) &&
               (w.extractLsb' 0 5 != 31#5), r :: rest)
            else (false, r :: rest)
    | .ld64GotLo12 _ target rt rn =>
        match (if decide (off < 4) then (none, rs) else peekRelocAt (off - 4) rs) with
        | (rPrev?, rs1) =>
            match advanceRelocs off rs1 with
            | [] => (false, [])
            | r :: rest =>
                if r.offset == off then
                  ((r.kind == .ld64GotLo12Nc) &&
                   (r.target == target) &&
                   (r.addend == 0) &&
                   notRelaxableGotLdrFromPrev off rPrev? r &&
                   ((w &&& 0xffc00000#32) == 0xf9400000#32) &&
                   (Reg.fromZRBits (w.extractLsb' 0 5) == rt) &&
                   (Reg.fromSPBits (w.extractLsb' 5 5) == rn) &&
                   (rt != .xzr) &&
                   (rn != .sp) &&
                   (w.extractLsb' 0 5 != 31#5) &&
                   (w.extractLsb' 5 5 != 31#5), r :: rest)
                else (false, r :: rest)
    | .ldstLo12 _ target addend kind =>
        match advanceRelocs off rs with
        | [] => (false, [])
        | r :: rest =>
            if r.offset == off then
              match isLdstLo12Kind kind, AtomSep.lo12RelocScale? kind with
              | true, some scale =>
                  ((r.kind == kind) &&
                   (r.target == target) &&
                   (r.addend == addend) &&
                   (Arm64.decode w == some mi.inst) &&
                   (AtomSep.decodeLo12MemWord? scale w 0#64 == some mi.inst), r :: rest)
              | _, _ => (false, r :: rest)
            else (false, r :: rest)
    | .blr argCount retCount _ _ vargCount vretCount =>
        match advanceRelocs off rs with
        | [] =>
            ((Arm64.decode w == some mi.inst) &&
             decide (argCount ≤ 8) &&
             decide (retCount ≤ 2) &&
             decide (vargCount ≤ 8) &&
             decide (vretCount ≤ 8), [])
        | r :: rest =>
            if r.offset == off then (false, r :: rest)
            else
              ((Arm64.decode w == some mi.inst) &&
               decide (argCount ≤ 8) &&
               decide (retCount ≤ 2) &&
               decide (vargCount ≤ 8) &&
               decide (vretCount ≤ 8), r :: rest)
    | .tailBr argCount vargCount =>
        match advanceRelocs off rs with
        | [] =>
            ((Arm64.decode w == some mi.inst) &&
             decide (argCount ≤ 8) &&
             decide (vargCount ≤ 8), [])
        | r :: rest =>
            if r.offset == off then (false, r :: rest)
            else
              ((Arm64.decode w == some mi.inst) &&
               decide (argCount ≤ 8) &&
               decide (vargCount ≤ 8), r :: rest)
    | .adrAnchor anchorOff =>
        let ok :=
          (Arm64.decode w == some mi.inst) &&
          match mi.inst with
          | .adr false rd imm =>
              (BitVec.ofNat 64 off + imm == BitVec.ofNat 64 anchorOff) &&
              (rd != .sp) &&
              (rd != .xzr)
          | _ => false
        match advanceRelocs off rs with
        | [] => (ok, [])
        | r :: rest =>
            if r.offset == off then (false, r :: rest)
            else (ok, r :: rest)
    | .jumpTable cases =>
        let ok :=
          (Arm64.decode w == some mi.inst) &&
          (match mi.inst with
           | .br rn => (rn != .sp) && (rn != .xzr)
           | _ => false) &&
          !cases.isEmpty
        match advanceRelocs off rs with
        | [] => (ok, [])
        | r :: rest =>
            if r.offset == off then (false, r :: rest)
            else (ok, r :: rest)
    | .selfCall _ argCount retCount _ _ vargCount vretCount =>
        let ok :=
          (Arm64.decode w == some mi.inst) &&
          decide (argCount ≤ 8) &&
          decide (retCount ≤ 2) &&
          decide (vargCount ≤ 8) &&
          decide (vretCount ≤ 8) &&
          match mi.inst with
          | .bl imm => BitVec.ofNat 64 off + imm == 0#64
          | _ => false
        match advanceRelocs off rs with
        | [] => (ok, [])
        | r :: rest =>
            if r.offset == off then (false, r :: rest)
            else (ok, r :: rest)
    | .selfTailCall _ argCount _ vargCount =>
        let ok :=
          (Arm64.decode w == some mi.inst) &&
          decide (argCount ≤ 8) &&
          decide (vargCount ≤ 8) &&
          match mi.inst with
          | .b imm => BitVec.ofNat 64 off + imm == 0#64
          | _ => false
        match advanceRelocs off rs with
        | [] => (ok, [])
        | r :: rest =>
            if r.offset == off then (false, r :: rest)
            else (ok, r :: rest)

/-- Check one 8-byte `.adrpAdd` `FnMachInst` against `(w0, w1)` at `off` using a sorted
    relocation cursor `rs` positioned at `≤ off - 4`.
    Returns `(ok, rsAt4)` where `rsAt4` is advanced to `off + 4` (ready for `off + 8`). -/
@[expose] def checkFnMachInstWords2Cursor (rs : List RelocSite) (off : Nat) (w0 w1 : BitVec 32)
    (mi : FnMachInst) : Bool × List RelocSite :=
  if !(decide (off % 4 = 0)) then (false, rs)
  else
    match mi.reloc with
    | .adrpAdd _ target addend rd =>
        match peekRelocAt off rs with
        | (r1?, rs1) =>
            match advanceRelocs (off + 4) rs1 with
            | [] => (false, [])
            | r2 :: rest2 =>
                let r2? := if r2.offset == off + 4 then some r2 else none
                let ok :=
                  match relaxableAdrpAddFromSites r1? r2? w0 w1 with
                  | some (rdBits, r) =>
                      (Reg.fromZRBits (rdBits.setWidth 5) == rd) &&
                      (r.target == target) &&
                      (r.addend == addend)
                  | none => false
                (ok, r2 :: rest2)
    | .gotPair _ target rd =>
        match peekRelocAt off rs with
        | (r1?, rs1) =>
            match advanceRelocs (off + 4) rs1 with
            | [] => (false, [])
            | r2 :: rest2 =>
                let r2? := if r2.offset == off + 4 then some r2 else none
                let ok :=
                  match relaxableGotPairFromSites r1? r2? w0 w1 with
                  | some (rdBits, r) =>
                      (Reg.fromZRBits (rdBits.setWidth 5) == rd) &&
                      (r.target == target) &&
                      (rd != .xzr)
                  | none => false
                (ok, r2 :: rest2)
    | _ => (false, rs)

/-- Check one 16-byte `.stackProbeLoop` `FnMachInst` against `(w0, w1, w2, w3)` at `off` using a
    sorted relocation cursor `rs` positioned at `≤ off - 4`.
    Returns `(ok, rsAt12)` where `rsAt12` is advanced to `off + 12` (ready for `off + 16`). -/
@[expose] def checkFnMachInstWords4Cursor (rs : List RelocSite) (off : Nat)
    (w0 w1 w2 w3 : BitVec 32) (mi : FnMachInst) : Bool × List RelocSite :=
  if !(decide (off % 4 = 0)) then (false, rs)
  else
    match mi.reloc with
    | .stackProbeLoop limReg stepPages strBeforeCmp =>
        let (r0?, rs0) := peekRelocAt off rs
        let (r1?, rs1) := peekRelocAt (off + 4) rs0
        let (r2?, rs2) := peekRelocAt (off + 8) rs1
        match advanceRelocs (off + 12) rs2 with
        | [] =>
            let ok := r0?.isNone && r1?.isNone && r2?.isNone &&
              checkStackProbeWords limReg stepPages strBeforeCmp w0 w1 w2 w3
            (ok, [])
        | r3 :: rest3 =>
            let r3None := !(r3.offset == off + 12)
            let ok := r0?.isNone && r1?.isNone && r2?.isNone && r3None &&
              checkStackProbeWords limReg stepPages strBeforeCmp w0 w1 w2 w3
            (ok, r3 :: rest3)
    | _ => (false, rs)


/-! ## Fast Nat-level AArch64 decode checker (`FastDecode`, backed by `ProofLib.BV.FastDecode`) -/

namespace FastDecode

@[expose] def word32NatOf4Bytes (b0 b1 b2 b3 : BitVec 8) : Nat :=
  Nat.lor b0.toFin.val
    (Nat.lor (Nat.shiftLeft b1.toFin.val 8)
      (Nat.lor (Nat.shiftLeft b2.toFin.val 16) (Nat.shiftLeft b3.toFin.val 24)))

@[expose] def checkDecodeBytes4Fast (b0 b1 b2 b3 : BitVec 8) (inst : Instr) : Bool :=
  let wNat := word32NatOf4Bytes b0 b1 b2 b3
  match inst with
  | .logicalImm width op rd rn mask =>
      match AtomSep.FastDecode.checkLogicalImmFast wNat width op rd rn mask with
      | true => true
      | false => Arm64.decode (word32Of4Bytes b0 b1 b2 b3) == some inst
  | _ =>
      match AtomSep.FastDecode.encodeFastNat inst with
      | some expected =>
          match Nat.beq wNat expected with
          | true => true
          | false => Arm64.decode (word32Of4Bytes b0 b1 b2 b3) == some inst
      | none => Arm64.decode (word32Of4Bytes b0 b1 b2 b3) == some inst

private theorem word32Of4Bytes_eq_ofNat (b0 b1 b2 b3 : BitVec 8) :
    word32Of4Bytes b0 b1 b2 b3 = BitVec.ofNat 32 (word32NatOf4Bytes b0 b1 b2 b3) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold word32Of4Bytes word32NatOf4Bytes
  change ((b3 ++ b2 ++ b1 ++ b0).getLsbD i) =
    (BitVec.ofNat 32 (b0.toNat ||| ((b1.toNat <<< 8) ||| ((b2.toNat <<< 16) ||| (b3.toNat <<< 24))))).getLsbD i
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
    Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h8 : i < 8
  · have h0 : ¬(8 ≤ i) := by omega
    have h1 : ¬(16 ≤ i) := by omega
    have h2 : ¬(24 ≤ i) := by omega
    simp only [h8, ↓reduceIte, h0, h1, h2, decide_false, Bool.false_and, Bool.or_false]; rfl
  · by_cases h16 : i < 16
    · have h0 : 8 ≤ i := by omega
      have h1 : ¬(16 ≤ i) := by omega
      have h2 : ¬(24 ≤ i) := by omega
      have hb0 : b0.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b0.isLt (Nat.pow_le_pow_right (by decide) h0))
      have hi8 : i - 8 < 8 := by omega
      simp only [h8, hi8, ↓reduceIte, h0, h1, h2, decide_true, decide_false, Bool.true_and,
        Bool.false_and, Bool.or_false, hb0, Bool.false_or]; rfl
    · by_cases h24 : i < 24
      · have h0 : 8 ≤ i := by omega
        have h1 : 16 ≤ i := by omega
        have h2 : ¬(24 ≤ i) := by omega
        have hb0 : b0.toNat.testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b0.isLt (Nat.pow_le_pow_right (by decide) h0))
        have hb1 : b1.toNat.testBit (i - 8) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b1.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
        have h16' : ¬(i - 8 < 8) := by omega
        have hi16 : i - 16 < 8 := by omega
        have heq : i - 8 - 8 = i - 16 := by omega
        simp only [h8, h16', heq, hi16, ↓reduceIte, h0, h1, h2, decide_true, decide_false,
          Bool.true_and, Bool.false_and, Bool.or_false, hb0, hb1, Bool.false_or]; rfl
      · have h0 : 8 ≤ i := by omega
        have h1 : 16 ≤ i := by omega
        have h2 : 24 ≤ i := by omega
        have hb0 : b0.toNat.testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b0.isLt (Nat.pow_le_pow_right (by decide) h0))
        have hb1 : b1.toNat.testBit (i - 8) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b1.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
        have hb2 : b2.toNat.testBit (i - 16) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b2.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
        have h16' : ¬(i - 8 < 8) := by omega
        have h24' : ¬(i - 8 - 8 < 8) := by omega
        have heq : i - 8 - 8 - 8 = i - 24 := by omega
        simp only [h8, h16', h24', heq, ↓reduceIte, h0, h1, h2, decide_true,
          Bool.true_and, hb0, hb1, hb2, Bool.false_or]; rfl

private theorem checkDecodeBytes4Fast_eq (b0 b1 b2 b3 : BitVec 8) (inst : Instr) :
    checkDecodeBytes4Fast b0 b1 b2 b3 inst =
      (Arm64.decode (word32Of4Bytes b0 b1 b2 b3) == some inst) := by
  unfold checkDecodeBytes4Fast; dsimp only []
  split
  · rename_i width op rd rn mask
    cases h : AtomSep.FastDecode.checkLogicalImmFast (word32NatOf4Bytes b0 b1 b2 b3) width op rd rn mask with
    | false => rfl
    | true => rw [word32Of4Bytes_eq_ofNat, AtomSep.FastDecode.decode_of_checkLogicalImmFast _ _ _ _ _ _ h, beq_self_eq_true]
  · cases henc : AtomSep.FastDecode.encodeFastNat inst with
    | none => rfl
    | some expected =>
        dsimp only []
        cases heq : Nat.beq (word32NatOf4Bytes b0 b1 b2 b3) expected with
        | false => rfl
        | true =>
            have hw := Nat.eq_of_beq_eq_true heq
            rw [word32Of4Bytes_eq_ofNat, hw, AtomSep.FastDecode.decode_of_encodeFastNat _ _ henc, beq_self_eq_true]

end FastDecode

@[expose] def effectiveCallTargetFast (target : TargetRef) (addend : Int) : TargetRef :=
  match target with
  | .atom id secOff =>
      match addend with
      | .ofNat n => .atom id (secOff + n)
      | .negSucc _ => .atom id secOff
  | .sym name weak => .sym name weak

@[expose] def validCallAddendFast (target : TargetRef) (addend : Int) : Bool :=
  match target, addend with
  | .atom _ _, .ofNat _ => true
  | .sym _ _, .ofNat 0 => true
  | _, _ => false

private theorem effectiveCallTargetFast_eq (target : TargetRef) (addend : Int) :
    effectiveCallTargetFast target addend = effectiveCallTarget target addend := by
  cases target with
  | sym _ _ => rfl
  | atom id secOff =>
      cases addend with
      | ofNat n => simp [effectiveCallTargetFast, effectiveCallTarget]
      | negSucc n =>
          have hneg : ¬ (0 ≤ Int.negSucc n) := by omega
          simp [effectiveCallTargetFast, effectiveCallTarget, hneg]

private theorem validCallAddendFast_eq (target : TargetRef) (addend : Int) :
    validCallAddendFast target addend = validCallAddend target addend := by
  cases target with
  | atom _ _ =>
      cases addend with
      | ofNat _ => simp [validCallAddendFast, validCallAddend]
      | negSucc n =>
          have hneg : ¬ (0 ≤ Int.negSucc n) := by omega
          simp [validCallAddendFast, validCallAddend, hneg]
  | sym _ _ =>
      cases addend with
      | ofNat n =>
          cases n with
          | zero => rfl
          | succ k =>
              have hne : Int.ofNat (k + 1) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero k)
              have hb : (Int.ofNat (k + 1) == 0) = false := beq_false_of_ne hne
              change false = (Int.ofNat (k + 1) == 0)
              exact hb.symm
      | negSucc n =>
          have hne : Int.negSucc n ≠ 0 := by intro h; cases h
          have hb : (Int.negSucc n == 0) = false := beq_false_of_ne hne
          change false = (Int.negSucc n == 0)
          exact hb.symm

private theorem word32Of4Bytes_getLsbD (b0 b1 b2 b3 : BitVec 8) (i : Nat) :
    (word32Of4Bytes b0 b1 b2 b3).getLsbD i =
      if i < 8 then b0.getLsbD i
      else if i < 16 then b1.getLsbD (i - 8)
      else if i < 24 then b2.getLsbD (i - 16)
      else b3.getLsbD (i - 24) := by
  unfold word32Of4Bytes
  simp only [BitVec.getLsbD_append]
  by_cases h8 : i < 8
  · simp [h8]
  · by_cases h16 : i < 16
    · have : i - 8 < 8 := by omega
      simp [h8, h16, this]
    · by_cases h24 : i < 24
      · have h1 : ¬(i - 8 < 8) := by omega
        have h2 : i - 16 < 8 := by omega
        have h3 : i - 8 - 8 = i - 16 := by omega
        simp [h8, h16, h24, h1, h3, h2]
      · have h1 : ¬(i - 8 < 8) := by omega
        have h2 : ¬(i - 8 - 8 < 8) := by omega
        have h3 : i - 8 - 8 - 8 = i - 24 := by omega
        simp [h8, h16, h24, h1, h2, h3]

private theorem word32_mask_hi8_eq (b0 b1 b2 b3 : BitVec 8) (m p : BitVec 8) :
    ((word32Of4Bytes b0 b1 b2 b3 &&& (m ++ 0#24)) == (p ++ 0#24)) =
      Nat.beq (Nat.land b3.toNat m.toNat) p.toNat := by
  have heq : ((word32Of4Bytes b0 b1 b2 b3 &&& (m ++ 0#24)) = (p ++ 0#24)) ↔
      (b3 &&& m = p) := by
    constructor
    · intro h
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h' := congrArg (fun v : BitVec 32 => v.getLsbD (i + 24)) h
      simp only [BitVec.getLsbD_and, word32Of4Bytes_getLsbD, BitVec.getLsbD_append,
        show ¬(i + 24 < 8) by omega, show ¬(i + 24 < 16) by omega, show ¬(i + 24 < 24) by omega,
        ↓reduceIte, Nat.add_sub_cancel] at h'
      simpa [BitVec.getLsbD_and] using h'
    · intro h
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, word32Of4Bytes_getLsbD, BitVec.getLsbD_append]
      by_cases h24 : i < 24
      · simp [h24]
      · have h8 : ¬(i < 8) := by omega
        have h16 : ¬(i < 16) := by omega
        have hb := congrArg (fun v : BitVec 8 => v.getLsbD (i - 24)) h
        simp only [BitVec.getLsbD_and] at hb
        simp [h8, h16, h24, hb]
  cases h : Nat.beq (Nat.land b3.toNat m.toNat) p.toNat with
  | true =>
      have hv : b3 &&& m = p := BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_and]; exact Nat.eq_of_beq_eq_true h)
      simp [heq.mpr hv]
  | false =>
      have hne : (word32Of4Bytes b0 b1 b2 b3 &&& (m ++ 0#24)) ≠ (p ++ 0#24) := by
        intro hw
        have hv := heq.mp hw
        have := congrArg BitVec.toNat hv
        rw [BitVec.toNat_and] at this
        exact Nat.ne_of_beq_eq_false h this
      exact beq_false_of_ne hne

private theorem call26_mask_bytes (b0 b1 b2 b3 : BitVec 8) :
    Nat.beq (Nat.land b3.toNat 0xfc) 0x94 =
      ((word32Of4Bytes b0 b1 b2 b3 &&& 0xfc000000#32) == 0x94000000#32) :=
  (word32_mask_hi8_eq b0 b1 b2 b3 0xfc#8 0x94#8).symm

private theorem jump26_mask_bytes (b0 b1 b2 b3 : BitVec 8) :
    Nat.beq (Nat.land b3.toNat 0xfc) 0x14 =
      ((word32Of4Bytes b0 b1 b2 b3 &&& 0xfc000000#32) == 0x14000000#32) :=
  (word32_mask_hi8_eq b0 b1 b2 b3 0xfc#8 0x14#8).symm

private theorem adrp_mask_bytes (b0 b1 b2 b3 : BitVec 8) :
    Nat.beq (Nat.land b3.toNat 0x9f) 0x90 =
      isAdrpWord (word32Of4Bytes b0 b1 b2 b3) :=
  (word32_mask_hi8_eq b0 b1 b2 b3 0x9f#8 0x90#8).symm

private theorem word32_mask_hi16_eq (b4 b5 b6 b7 : BitVec 8) (m6 p6 p7 : BitVec 8) :
    ((word32Of4Bytes b4 b5 b6 b7 &&& (0xff#8 ++ m6 ++ 0#16)) == (p7 ++ p6 ++ 0#16)) =
      (Nat.beq b7.toNat p7.toNat && Nat.beq (Nat.land b6.toNat m6.toNat) p6.toNat) := by
  have hhi : ∀ (hi lo : BitVec 8) (k : Nat),
      (hi ++ lo ++ 0#16).getLsbD k =
        if k < 16 then false else if k < 24 then lo.getLsbD (k - 16) else hi.getLsbD (k - 24) := by
    intro hi lo k
    simp only [BitVec.getLsbD_append]
    by_cases h16 : k < 16
    · simp [h16]
    · by_cases h24 : k < 24
      · have h1 : k - 16 < 8 := by omega
        simp [h16, h24, h1]
      · have h1 : ¬(k - 16 < 8) := by omega
        have h2 : k - 16 - 8 = k - 24 := by omega
        simp [h16, h24, h1, h2]
  have heq : ((word32Of4Bytes b4 b5 b6 b7 &&& (0xff#8 ++ m6 ++ 0#16)) = (p7 ++ p6 ++ 0#16)) ↔
      (b7 = p7 ∧ b6 &&& m6 = p6) := by
    constructor
    · intro h
      refine ⟨BitVec.eq_of_getLsbD_eq (fun i hi => ?_), BitVec.eq_of_getLsbD_eq (fun i hi => ?_)⟩
      · have h' := congrArg (fun v : BitVec 32 => v.getLsbD (i + 24)) h
        have hff : (0xff#8).getLsbD i = true := by
          match i with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
          | _ + 8 => omega
        simp only [BitVec.getLsbD_and, word32Of4Bytes_getLsbD, hhi,
          show ¬(i + 24 < 8) by omega, show ¬(i + 24 < 16) by omega, show ¬(i + 24 < 24) by omega,
          ↓reduceIte, Nat.add_sub_cancel, hff, Bool.and_true] at h'
        exact h'
      · have h' := congrArg (fun v : BitVec 32 => v.getLsbD (i + 16)) h
        simp only [BitVec.getLsbD_and, word32Of4Bytes_getLsbD, hhi,
          show ¬(i + 16 < 8) by omega, show ¬(i + 16 < 16) by omega, show i + 16 < 24 by omega,
          ↓reduceIte, Nat.add_sub_cancel] at h'
        simpa [BitVec.getLsbD_and] using h'
    · rintro ⟨h7, h6⟩
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, word32Of4Bytes_getLsbD, hhi]
      by_cases h16 : i < 16
      · simp [h16]
      · by_cases h24 : i < 24
        · have h8 : ¬(i < 8) := by omega
          have hb6 := congrArg (fun v : BitVec 8 => v.getLsbD (i - 16)) h6
          simp only [BitVec.getLsbD_and] at hb6
          simp [h8, h16, h24, hb6]
        · have h8 : ¬(i < 8) := by omega
          have hi24 : i - 24 < 8 := by omega
          have hff : (0xff#8).getLsbD (i - 24) = true := by
            generalize i - 24 = k at hi24
            match k with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
            | _ + 8 => omega
          have hb7 := congrArg (fun v : BitVec 8 => v.getLsbD (i - 24)) h7
          simp [h8, h16, h24, hff, hb7]
  cases h7 : Nat.beq b7.toNat p7.toNat with
  | false =>
      have hne : (word32Of4Bytes b4 b5 b6 b7 &&& (0xff#8 ++ m6 ++ 0#16)) ≠ (p7 ++ p6 ++ 0#16) := by
        intro hw; exact Nat.ne_of_beq_eq_false h7 (congrArg BitVec.toNat (heq.mp hw).1)
      simp [beq_false_of_ne hne]
  | true =>
      cases h6 : Nat.beq (Nat.land b6.toNat m6.toNat) p6.toNat with
      | false =>
          have hne : (word32Of4Bytes b4 b5 b6 b7 &&& (0xff#8 ++ m6 ++ 0#16)) ≠ (p7 ++ p6 ++ 0#16) := by
            intro hw
            have hv := congrArg BitVec.toNat (heq.mp hw).2
            rw [BitVec.toNat_and] at hv
            exact Nat.ne_of_beq_eq_false h6 hv
          simp [beq_false_of_ne hne]
      | true =>
          have hv7 : b7 = p7 := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h7)
          have hv6 : b6 &&& m6 = p6 := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_and]; exact Nat.eq_of_beq_eq_true h6)
          simp [heq.mpr ⟨hv7, hv6⟩]

private theorem addImm64_mask_bytes (b4 b5 b6 b7 : BitVec 8) :
    (Nat.beq b7.toNat 0x91 && Nat.beq (Nat.land b6.toNat 0xc0) 0) =
      isAddImm64Word (word32Of4Bytes b4 b5 b6 b7) :=
  (word32_mask_hi16_eq b4 b5 b6 b7 0xc0#8 0x00#8 0x91#8).symm

private theorem ldr64Unsigned_mask_bytes (b4 b5 b6 b7 : BitVec 8) :
    (Nat.beq b7.toNat 0xf9 && Nat.beq (Nat.land b6.toNat 0xc0) 0x40) =
      Arm64.Obj.isLdr64UnsignedWord (word32Of4Bytes b4 b5 b6 b7) :=
  (word32_mask_hi16_eq b4 b5 b6 b7 0xc0#8 0x40#8 0xf9#8).symm

private theorem word32_rd_toNat (b0 b1 b2 b3 : BitVec 8) :
    (word32Of4Bytes b0 b1 b2 b3 &&& 0x1f#32).toNat = Nat.land b0.toNat 0x1f := by
  have heq : (word32Of4Bytes b0 b1 b2 b3 &&& 0x1f#32) = BitVec.ofNat 32 (Nat.land b0.toNat 0x1f) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, word32Of4Bytes_getLsbD, BitVec.getLsbD_ofNat, hi,
      decide_true, Bool.true_and]
    have htest : (b0.toNat.land 0x1f).testBit i = (b0.toNat.testBit i && (0x1f : Nat).testBit i) :=
      Nat.testBit_and b0.toNat 0x1f i
    rw [htest]
    by_cases h5 : i < 5
    · have h8 : i < 8 := by omega
      simp [h8, BitVec.getLsbD]
    · have ht : (0x1f : Nat).testBit i = false := Nat.testBit_lt_two_pow (by
        have : 32 ≤ 2 ^ i := Nat.le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by omega) (by omega))
        omega)
      simp [ht]
  rw [heq, BitVec.toNat_ofNat]
  have hlt : b0.toNat &&& 0x1f < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  exact Nat.mod_eq_of_lt hlt

private theorem word32_rn_toNat (b4 b5 b6 b7 : BitVec 8) :
    ((word32Of4Bytes b4 b5 b6 b7 >>> 5) &&& 0x1f#32).toNat =
      Nat.lor (Nat.shiftRight b4.toNat 5) (Nat.shiftLeft (Nat.land b5.toNat 0x3) 3) := by
  have heq : ((word32Of4Bytes b4 b5 b6 b7 >>> 5) &&& 0x1f#32) =
      BitVec.ofNat 32 (Nat.lor (Nat.shiftRight b4.toNat 5) (Nat.shiftLeft (Nat.land b5.toNat 0x3) 3)) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, word32Of4Bytes_getLsbD,
      BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    change ((if 5 + i < 8 then b4.getLsbD (5 + i) else if 5 + i < 16 then b5.getLsbD (5 + i - 8) else _) &&
      (0x1f : Nat).testBit i) = ((b4.toNat >>> 5) ||| ((b5.toNat &&& 3) <<< 3)).testBit i
    have h4 := b4.isLt
    by_cases h3 : i < 3
    · have h5i : 5 + i < 8 := by omega
      have h1f : (0x1f : Nat).testBit i = true := by
        match i with | 0 | 1 | 2 => decide | _ + 3 => omega
      have hsh : ¬(3 ≤ i) := by omega
      simp [h5i, h1f, hsh, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
        BitVec.getLsbD]
    · by_cases h5 : i < 5
      · have h5i8 : ¬(5 + i < 8) := by omega
        have h5i16 : 5 + i < 16 := by omega
        have h1f : (0x1f : Nat).testBit i = true := by
          match i with | 0 | 1 | 2 | 3 | 4 => decide | _ + 5 => omega
        have hb4zero : (b4.toNat >>> 5).testBit i = false := by
          rw [Nat.testBit_shiftRight]
          exact Nat.testBit_lt_two_pow (by
            have : 256 ≤ 2 ^ (5 + i) := Nat.le_trans (by decide : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by omega) (by omega))
            omega)
        have h3le : 3 ≤ i := by omega
        have h3t : (3 : Nat).testBit (i - 3) = true := by
          match i with | 3 | 4 => decide | 0 | 1 | 2 | _ + 5 => omega
        have hidx : 5 + i - 8 = i - 3 := by omega
        simp [h5i8, h5i16, h1f, hb4zero, h3le, h3t, hidx, Nat.testBit_or, Nat.testBit_shiftLeft,
          Nat.testBit_and, BitVec.getLsbD]
      · have h1f : (0x1f : Nat).testBit i = false := Nat.testBit_lt_two_pow (by
          have : 32 ≤ 2 ^ i := Nat.le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by omega) (by omega))
          omega)
        have hb4zero : (b4.toNat >>> 5).testBit i = false := by
          rw [Nat.testBit_shiftRight]
          exact Nat.testBit_lt_two_pow (by
            have : 256 ≤ 2 ^ (5 + i) := Nat.le_trans (by decide : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by omega) (by omega))
            omega)
        have h3zero : (3 : Nat).testBit (i - 3) = false := Nat.testBit_lt_two_pow (by
          have : 4 ≤ 2 ^ (i - 3) := Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
          omega)
        simp [h1f, hb4zero, h3zero, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and]
  rw [heq, BitVec.toNat_ofNat]
  have hlt1 : b4.toNat >>> 5 < 32 := by have := b4.isLt; simp [Nat.shiftRight_eq_div_pow]; omega
  have hlt2 : (b5.toNat &&& 3) <<< 3 < 32 := by
    have : b5.toNat &&& 3 ≤ 3 := Nat.and_le_right
    simp [Nat.shiftLeft_eq]; omega
  have hlt : (b4.toNat >>> 5) ||| ((b5.toNat &&& 3) <<< 3) < 2 ^ 32 := by
    have : (b4.toNat >>> 5) ||| ((b5.toNat &&& 3) <<< 3) < 2 ^ 5 :=
      Nat.or_lt_two_pow (by omega) (by omega)
    omega
  exact Nat.mod_eq_of_lt hlt

/-- Byte-level fast checker for `.adrpAdd` (no `word32Of4Bytes`, no `BitVec` ops, no `DecidableEq RelocKind`). -/
@[expose] def checkAdrpAddBytes8Fast (rs : List RelocSite) (off : Nat)
    (b0 _b1 _b2 b3 b4 b5 b6 b7 : BitVec 8) (target : TargetRef) (addend : Int) (rd : Reg) :
    Bool × List RelocSite :=
  match Nat.beq (off % 4) 0 with
  | false => (false, rs)
  | true =>
      match peekRelocAt off rs with
      | (r1?, rs1) =>
          match advanceRelocs (off + 4) rs1 with
          | [] => (false, [])
          | r2 :: rest2 =>
              match r1? with
              | none => (false, r2 :: rest2)
              | some r1 =>
                  match Nat.beq r2.offset (off + 4), r1.kind, r2.kind with
                  | true, .adrpHi21, .addLo12 =>
                      let rdNat := Nat.land b0.toNat 0x1f
                      let ok :=
                        match rd with
                        | .gpr r =>
                            Nat.blt rdNat 31 &&
                            Nat.beq r.toNat rdNat &&
                            Nat.beq (Nat.land b3.toNat 0x9f) 0x90 &&
                            Nat.beq b7.toNat 0x91 &&
                            Nat.beq (Nat.land b6.toNat 0xc0) 0 &&
                            Nat.beq rdNat (Nat.land b4.toNat 0x1f) &&
                            Nat.beq rdNat (Nat.lor (Nat.shiftRight b4.toNat 5) (Nat.shiftLeft (Nat.land b5.toNat 0x3) 3)) &&
                            fastIntBeq r1.addend addend &&
                            fastIntBeq r2.addend addend &&
                            fastTargetRefBeq r1.target target &&
                            fastTargetRefBeq r2.target target
                        | _ => false
                      (ok, r2 :: rest2)
                  | _, _, _ => (false, r2 :: rest2)

/-- Byte-level fast checker for `.gotPair` (no `word32Of4Bytes`, no `BitVec` ops, no `DecidableEq RelocKind`). -/
@[expose] def checkGotPairBytes8Fast (rs : List RelocSite) (off : Nat)
    (b0 _b1 _b2 b3 b4 b5 b6 b7 : BitVec 8) (target : TargetRef) (rd : Reg) :
    Bool × List RelocSite :=
  match Nat.beq (off % 4) 0 with
  | false => (false, rs)
  | true =>
      match peekRelocAt off rs with
      | (r1?, rs1) =>
          match advanceRelocs (off + 4) rs1 with
          | [] => (false, [])
          | r2 :: rest2 =>
              match r1? with
              | none => (false, r2 :: rest2)
              | some r1 =>
                  match Nat.beq r2.offset (off + 4), r1.kind, r2.kind with
                  | true, .adrGotPage, .ld64GotLo12Nc =>
                      let rdNat := Nat.land b0.toNat 0x1f
                      let ok :=
                        match rd with
                        | .gpr r =>
                            Nat.blt rdNat 31 &&
                            Nat.beq r.toNat rdNat &&
                            Nat.beq (Nat.land b3.toNat 0x9f) 0x90 &&
                            Nat.beq b7.toNat 0xf9 &&
                            Nat.beq (Nat.land b6.toNat 0xc0) 0x40 &&
                            Nat.beq rdNat (Nat.land b4.toNat 0x1f) &&
                            Nat.beq rdNat (Nat.lor (Nat.shiftRight b4.toNat 5) (Nat.shiftLeft (Nat.land b5.toNat 0x3) 3)) &&
                            fastIntBeq r1.addend 0 &&
                            fastIntBeq r2.addend 0 &&
                            fastTargetRefBeq r1.target target &&
                            fastTargetRefBeq r2.target target
                        | _ => false
                      (ok, r2 :: rest2)
                  | _, _, _ => (false, r2 :: rest2)

/-- Byte-level fast checker for `.call26` / `.call26Sret`. -/
@[expose] def checkCall26Bytes4Fast (rs : List RelocSite) (off : Nat) (b3 : BitVec 8)
    (target : TargetRef) (argCount retCount : Nat) (addend : Int) (vargCount vretCount : Nat) :
    Bool × List RelocSite :=
  match Nat.beq (off % 4) 0 with
  | false => (false, rs)
  | true =>
      match advanceRelocs off rs with
      | [] => (false, [])
      | r :: rest =>
          match Nat.beq r.offset off, r.kind with
          | true, .call26 =>
              let ok :=
                Nat.beq (Nat.land b3.toNat 0xfc) 0x94 &&
                Nat.ble argCount 8 &&
                Nat.ble retCount 2 &&
                Nat.ble vargCount 8 &&
                Nat.ble vretCount 8 &&
                fastIntBeq r.addend addend &&
                validCallAddendFast target addend &&
                fastTargetRefBeq r.target target
              (ok, r :: rest)
          | _, _ => (false, r :: rest)

/-- Byte-level fast checker for `.jump26` / `.jump26Sret`. -/
@[expose] def checkJump26Bytes4Fast (rs : List RelocSite) (off : Nat) (b3 : BitVec 8)
    (target : TargetRef) (argCount : Nat) (addend : Int) (vargCount : Nat) :
    Bool × List RelocSite :=
  match Nat.beq (off % 4) 0 with
  | false => (false, rs)
  | true =>
      match advanceRelocs off rs with
      | [] => (false, [])
      | r :: rest =>
          match Nat.beq r.offset off, r.kind with
          | true, .jump26 =>
              let ok :=
                Nat.beq (Nat.land b3.toNat 0xfc) 0x14 &&
                Nat.ble argCount 8 &&
                Nat.ble vargCount 8 &&
                fastIntBeq r.addend addend &&
                validCallAddendFast target addend &&
                fastTargetRefBeq r.target target
              (ok, r :: rest)
          | _, _ => (false, r :: rest)

private theorem nat_ble_eq_decide (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  cases h : Nat.ble a b with
  | true => simp [Nat.le_of_ble_eq_true h]
  | false =>
      have hgt : b < a := Nat.lt_of_not_le (fun hle => by rw [Nat.ble_eq_true_of_le hle] at h; cases h)
      simp [Nat.not_le.mpr hgt]

private theorem checkCall26Bytes4Fast_eq (rs : List RelocSite) (off : Nat) (b0 b1 b2 b3 : BitVec 8)
    (inst : Instr) (symId : SymId) (target : TargetRef) (argCount retCount : Nat) (cs : BitVec 8)
    (addend : Int) (vargCount vretCount : Nat) :
    checkCall26Bytes4Fast rs off b3 target argCount retCount addend vargCount vretCount =
      checkFnMachInstWordCursor rs off (word32Of4Bytes b0 b1 b2 b3)
        ⟨inst, .call26 symId target argCount retCount cs addend vargCount vretCount⟩ := by
  unfold checkCall26Bytes4Fast checkFnMachInstWordCursor
  cases hmod : Nat.beq (off % 4) 0 with
  | false =>
      have hmod' : decide (off % 4 = 0) = false := by simp [Nat.ne_of_beq_eq_false hmod]
      simp [hmod']
  | true =>
      have hmod' : decide (off % 4 = 0) = true := by simp [Nat.eq_of_beq_eq_true hmod]
      simp only [hmod', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases advanceRelocs off rs with
      | nil => rfl
      | cons r rest =>
          cases hoff : Nat.beq r.offset off with
          | false =>
              have hne : (r.offset == off) = false := beq_false_of_ne (Nat.ne_of_beq_eq_false hoff)
              simp [hoff, hne]
          | true =>
              have heq : (r.offset == off) = true := beq_iff_eq.mpr (Nat.eq_of_beq_eq_true hoff)
              simp only [heq, ↓reduceIte]
              cases hkind : r.kind with
              | call26 =>
                  simp only [hoff, beq_self_eq_true, Bool.true_and]
                  rw [call26_mask_bytes b0 b1 b2 b3, nat_ble_eq_decide, nat_ble_eq_decide,
                      nat_ble_eq_decide, nat_ble_eq_decide, fastIntBeq_eq, validCallAddendFast_eq,
                      fastTargetRefBeq_eq]
                  congr 1
                  simp only [Bool.and_assoc]
                  ac_rfl
              | _ => simp [hoff]

private theorem checkCall26SretBytes4Fast_eq (rs : List RelocSite) (off : Nat) (b0 b1 b2 b3 : BitVec 8)
    (inst : Instr) (symId : SymId) (target : TargetRef) (argCount retCount : Nat) (cs : BitVec 8)
    (addend : Int) (vargCount vretCount : Nat) :
    checkCall26Bytes4Fast rs off b3 target argCount retCount addend vargCount vretCount =
      checkFnMachInstWordCursor rs off (word32Of4Bytes b0 b1 b2 b3)
        ⟨inst, .call26Sret symId target argCount retCount cs addend vargCount vretCount⟩ := by
  rw [checkCall26Bytes4Fast_eq rs off b0 b1 b2 b3 inst symId target argCount retCount cs addend vargCount vretCount]
  rfl

private theorem checkJump26Bytes4Fast_eq (rs : List RelocSite) (off : Nat) (b0 b1 b2 b3 : BitVec 8)
    (inst : Instr) (symId : SymId) (target : TargetRef) (argCount : Nat) (addend : Int) (vargCount : Nat) :
    checkJump26Bytes4Fast rs off b3 target argCount addend vargCount =
      checkFnMachInstWordCursor rs off (word32Of4Bytes b0 b1 b2 b3)
        ⟨inst, .jump26 symId target argCount addend vargCount⟩ := by
  unfold checkJump26Bytes4Fast checkFnMachInstWordCursor
  cases hmod : Nat.beq (off % 4) 0 with
  | false =>
      have hmod' : decide (off % 4 = 0) = false := by simp [Nat.ne_of_beq_eq_false hmod]
      simp [hmod']
  | true =>
      have hmod' : decide (off % 4 = 0) = true := by simp [Nat.eq_of_beq_eq_true hmod]
      simp only [hmod', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases advanceRelocs off rs with
      | nil => rfl
      | cons r rest =>
          cases hoff : Nat.beq r.offset off with
          | false =>
              have hne : (r.offset == off) = false := beq_false_of_ne (Nat.ne_of_beq_eq_false hoff)
              simp [hoff, hne]
          | true =>
              have heq : (r.offset == off) = true := beq_iff_eq.mpr (Nat.eq_of_beq_eq_true hoff)
              simp only [heq, ↓reduceIte]
              cases hkind : r.kind with
              | jump26 =>
                  simp only [hoff, beq_self_eq_true, Bool.true_and]
                  rw [jump26_mask_bytes b0 b1 b2 b3, nat_ble_eq_decide, nat_ble_eq_decide,
                      fastIntBeq_eq, validCallAddendFast_eq, fastTargetRefBeq_eq]
                  congr 1
                  simp only [Bool.and_assoc]
                  ac_rfl
              | _ => simp [hoff]

private theorem checkJump26SretBytes4Fast_eq (rs : List RelocSite) (off : Nat) (b0 b1 b2 b3 : BitVec 8)
    (inst : Instr) (symId : SymId) (target : TargetRef) (argCount : Nat) (addend : Int) (vargCount : Nat) :
    checkJump26Bytes4Fast rs off b3 target argCount addend vargCount =
      checkFnMachInstWordCursor rs off (word32Of4Bytes b0 b1 b2 b3)
        ⟨inst, .jump26Sret symId target argCount addend vargCount⟩ := by
  rw [checkJump26Bytes4Fast_eq rs off b0 b1 b2 b3 inst symId target argCount addend vargCount]
  rfl

private theorem isAdrpWord_template_rd (w0 : BitVec 32) :
    isAdrpWord (0x90000000#32 ||| (w0 &&& 0x1f#32)) = true := by
  unfold isAdrpWord
  have h3 : (0x90000000#32 ||| (w0 &&& 0x1f#32)) &&& 0x9f000000#32 = 0x90000000#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    have h1 := congrArg (fun v : BitVec 32 => v.getLsbD i) (by decide : (0x90000000#32 &&& 0x9f000000#32) = 0x90000000#32)
    have h2 := congrArg (fun v : BitVec 32 => v.getLsbD i) (by decide : (0x1f#32 &&& 0x9f000000#32) = 0#32)
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at h1 h2
    cases h90 : (0x90000000#32).getLsbD i <;> cases h9f : (0x9f000000#32).getLsbD i <;>
    cases h1f : (0x1f#32).getLsbD i <;> simp_all
  simp [h3]

private theorem regFromZRBits_setWidth5_iff (b0 b1 b2 b3 : BitVec 8) (rd : Reg) :
    let rdW := word32Of4Bytes b0 b1 b2 b3 &&& 0x1f#32
    let rdNat := Nat.land b0.toNat 0x1f
    (rdW != 0x1f#32 && (Reg.fromZRBits (rdW.setWidth 5) == rd)) =
      (match rd with | .gpr r => Nat.blt rdNat 31 && Nat.beq r.toNat rdNat | _ => false) := by
  intro rdW rdNat
  have hrdNat : rdW.toNat = rdNat := word32_rd_toNat b0 b1 b2 b3
  have hrdLt : rdNat < 32 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hsw : (rdW.setWidth 5).toNat = rdNat := by
    rw [BitVec.toNat_setWidth, hrdNat]; exact Nat.mod_eq_of_lt hrdLt
  cases hlt : Nat.blt rdNat 31 with
  | false =>
      have hge : 31 ≤ rdNat := Nat.le_of_not_lt (fun h => by
        have : Nat.blt rdNat 31 = true := by simpa [Nat.blt_eq] using h
        rw [this] at hlt; cases hlt)
      have heq31 : rdNat = 31 := by omega
      have h31 : rdW = 0x1f#32 := BitVec.eq_of_toNat_eq (by rw [hrdNat, heq31]; rfl)
      cases rd <;> simp [h31]
  | true =>
      have hlt31 : rdNat < 31 := by simpa [Nat.blt_eq] using hlt
      have hne31 : rdW ≠ 0x1f#32 := fun h => by
        have h1 := congrArg BitVec.toNat h
        have h2 : (0x1f#32).toNat = 31 := rfl
        rw [hrdNat, h2] at h1; exact absurd h1 (by omega)
      have hne31_5 : rdW.setWidth 5 ≠ 31#5 := fun h => by
        have h1 := congrArg BitVec.toNat h
        have h2 : (31#5).toNat = 31 := rfl
        rw [hsw, h2] at h1; exact absurd h1 (by omega)
      have hfrom : Reg.fromZRBits (rdW.setWidth 5) = Reg.gpr (rdW.setWidth 5) := by
        unfold Reg.fromZRBits
        have hb : (rdW.setWidth 5 == 31#5) = false := beq_false_of_ne hne31_5
        simp [hb]
      have hne31b : (rdW != 0x1f#32) = true := bne_iff_ne.mpr hne31
      cases rd with
      | xzr => rw [hne31b, Bool.true_and, hfrom]; rfl
      | sp => rw [hne31b, Bool.true_and, hfrom]; rfl
      | gpr r =>
          simp only [hne31b, Bool.true_and, hfrom]
          cases heq : Nat.beq r.toNat rdNat with
          | true =>
              have hreq : r = rdW.setWidth 5 :=
                BitVec.eq_of_toNat_eq (by rw [hsw]; exact Nat.eq_of_beq_eq_true heq)
              subst hreq
              change (rdW.setWidth 5 == rdW.setWidth 5) = true
              exact beq_self_eq_true _
          | false =>
              have hrne : rdW.setWidth 5 ≠ r := fun h => by
                have := congrArg BitVec.toNat h; rw [hsw] at this
                exact Nat.ne_of_beq_eq_false heq this.symm
              change (rdW.setWidth 5 == r) = false
              exact beq_false_of_ne hrne

private theorem checkAdrpAddBytes8Fast_eq (rs : List RelocSite) (off : Nat)
    (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (inst : Instr) (symId : SymId)
    (target : TargetRef) (addend : Int) (rd : Reg) :
    checkAdrpAddBytes8Fast rs off b0 b1 b2 b3 b4 b5 b6 b7 target addend rd =
      checkFnMachInstWords2Cursor rs off (word32Of4Bytes b0 b1 b2 b3) (word32Of4Bytes b4 b5 b6 b7)
        ⟨inst, .adrpAdd symId target addend rd⟩ := by
  unfold checkAdrpAddBytes8Fast checkFnMachInstWords2Cursor
  cases hmod : Nat.beq (off % 4) 0 with
  | false =>
      have hmod' : decide (off % 4 = 0) = false := by simp [Nat.ne_of_beq_eq_false hmod]
      simp [hmod']
  | true =>
      have hmod' : decide (off % 4 = 0) = true := by simp [Nat.eq_of_beq_eq_true hmod]
      simp only [hmod', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hpk : peekRelocAt off rs with
      | mk r1? rs1 =>
          dsimp only []
          cases hadv : advanceRelocs (off + 4) rs1 with
          | nil => rfl
          | cons r2 rest2 =>
              cases r1? with
              | none => simp [relaxableAdrpAddFromSites]
              | some r1 =>
                  cases hoff2 : Nat.beq r2.offset (off + 4) with
                  | false =>
                      have hne : (r2.offset == off + 4) = false := beq_false_of_ne (Nat.ne_of_beq_eq_false hoff2)
                      simp [hoff2, hne, relaxableAdrpAddFromSites]
                  | true =>
                      have heq2 : (r2.offset == off + 4) = true := beq_iff_eq.mpr (Nat.eq_of_beq_eq_true hoff2)
                      simp only [heq2, ↓reduceIte]
                      cases hk1 : r1.kind with
                      | adrpHi21 =>
                          cases hk2 : r2.kind with
                          | addLo12 =>
                              simp only [hoff2]
                              unfold relaxableAdrpAddFromSites
                              simp only [hk1, hk2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                                beq_self_eq_true, Bool.true_and, isAdrpWord_template_rd]
                              have h_adrp := adrp_mask_bytes b0 b1 b2 b3
                              have h_add := addImm64_mask_bytes b4 b5 b6 b7
                              have h_rd := word32_rd_toNat b0 b1 b2 b3
                              have h_rd1 := word32_rd_toNat b4 b5 b6 b7
                              have h_rn1 := word32_rn_toNat b4 b5 b6 b7
                              have h_reg := regFromZRBits_setWidth5_iff b0 b1 b2 b3 rd
                              have heq_rd1 : Nat.beq (Nat.land b0.toNat 0x1f) (Nat.land b4.toNat 0x1f) =
                                  ((word32Of4Bytes b0 b1 b2 b3 &&& 0x1f#32) == (word32Of4Bytes b4 b5 b6 b7 &&& 0x1f#32)) := by
                                rw [← h_rd, ← h_rd1]
                                cases h : Nat.beq (word32Of4Bytes b0 b1 b2 b3 &&& 0x1f#32).toNat (word32Of4Bytes b4 b5 b6 b7 &&& 0x1f#32).toNat with
                                | true => simp [BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h)]
                                | false => exact (beq_false_of_ne (fun heq => Nat.ne_of_beq_eq_false h (congrArg BitVec.toNat heq))).symm
                              have heq_rn1 : Nat.beq (Nat.land b0.toNat 0x1f) (Nat.lor (Nat.shiftRight b4.toNat 5) (Nat.shiftLeft (Nat.land b5.toNat 0x3) 3)) =
                                  ((word32Of4Bytes b0 b1 b2 b3 &&& 0x1f#32) == ((word32Of4Bytes b4 b5 b6 b7 >>> 5) &&& 0x1f#32)) := by
                                rw [← h_rd, ← h_rn1]
                                cases h : Nat.beq (word32Of4Bytes b0 b1 b2 b3 &&& 0x1f#32).toNat ((word32Of4Bytes b4 b5 b6 b7 >>> 5) &&& 0x1f#32).toNat with
                                | true => simp [BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h)]
                                | false => exact (beq_false_of_ne (fun heq => Nat.ne_of_beq_eq_false h (congrArg BitVec.toNat heq))).symm
                              congr 1
                              apply Bool.eq_iff_iff.mpr
                              simp only [fastIntBeq_eq, fastTargetRefBeq_eq]
                              rw [h_adrp]
                              constructor
                              · intro h
                                cases rd with
                                | xzr | sp => simp at h
                                | gpr r =>
                                    simp only [Bool.and_eq_true] at h
                                    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlt, hr⟩, hadrp⟩, h7⟩, h6⟩, hrd1⟩, hrn1⟩, ha1⟩, ha2⟩, ht1⟩, ht2⟩
                                    have hadd : isAddImm64Word (word32Of4Bytes b4 b5 b6 b7) = true := by
                                      rw [← h_add, h7, h6]; rfl
                                    have hreg' : ((word32Of4Bytes b0 b1 b2 b3 &&& 0x1f#32) != 0x1f#32 &&
                                        (Reg.fromZRBits ((word32Of4Bytes b0 b1 b2 b3 &&& 0x1f#32).setWidth 5) == .gpr r)) = true := by
                                      dsimp only [] at h_reg
                                      rw [h_reg, hlt, hr]; rfl
                                    simp only [Bool.and_eq_true] at hreg'
                                    have ht1' : r1.target = target := beq_iff_eq.mp ht1
                                    have ht2' : r2.target = target := beq_iff_eq.mp ht2
                                    have ha1' : r1.addend = addend := beq_iff_eq.mp ha1
                                    have ha2' : r2.addend = addend := beq_iff_eq.mp ha2
                                    rw [heq_rd1] at hrd1; rw [heq_rn1] at hrn1
                                    simp only [ht1', ht2', ha1', ha2', hadrp, hadd, hrd1, hrn1, hreg'.1, hreg'.2,
                                      beq_self_eq_true, Bool.and_true, ↓reduceIte]
                              · intro h
                                simp only [Bool.and_true] at h
                                by_cases hcond : ((r1.target == r2.target) && (r1.addend == r2.addend) &&
                                    isAdrpWord (word32Of4Bytes b0 b1 b2 b3) &&
                                    isAddImm64Word (word32Of4Bytes b4 b5 b6 b7) &&
                                    ((word32Of4Bytes b0 b1 b2 b3 &&& 0x1f#32) == (word32Of4Bytes b4 b5 b6 b7 &&& 0x1f#32)) &&
                                    ((word32Of4Bytes b0 b1 b2 b3 &&& 0x1f#32) == ((word32Of4Bytes b4 b5 b6 b7 >>> 5) &&& 0x1f#32)) &&
                                    ((word32Of4Bytes b0 b1 b2 b3 &&& 0x1f#32) != 0x1f#32)) = true
                                · simp only [hcond, ↓reduceIte, Bool.and_eq_true] at h
                                  simp only [Bool.and_eq_true] at hcond
                                  rcases hcond with ⟨⟨⟨⟨⟨⟨ht12, ha12⟩, hadrp⟩, hadd⟩, hrd1⟩, hrn1⟩, hne31⟩
                                  rcases h with ⟨⟨hfrom, ht1⟩, ha1⟩
                                  have hreg' := Eq.trans h_reg.symm (show _ = true by rw [hne31, hfrom]; rfl)
                                  cases rd with
                                  | xzr | sp => simp at hreg'
                                  | gpr r =>
                                      simp only [Bool.and_eq_true] at hreg'
                                      have ht1' : r1.target = target := beq_iff_eq.mp ht1
                                      have ht12' : r1.target = r2.target := beq_iff_eq.mp ht12
                                      have ha1' : r1.addend = addend := beq_iff_eq.mp ha1
                                      have ha12' : r1.addend = r2.addend := beq_iff_eq.mp ha12
                                      have hadd' : (Nat.beq b7.toNat 0x91 && Nat.beq (Nat.land b6.toNat 0xc0) 0) = true := by
                                        rw [h_add]; exact hadd
                                      simp only [Bool.and_eq_true] at hadd'
                                      rw [← heq_rd1] at hrd1; rw [← heq_rn1] at hrn1
                                      simp only [hreg'.1, hreg'.2, hadrp, hadd'.1, hadd'.2, hrd1, hrn1,
                                            ← ht12', ht1', ← ha12', ha1', beq_self_eq_true, Bool.and_true]
                                · have hcondf : _ = false := Bool.eq_false_iff.mpr hcond
                                  simp [hcondf] at h
                          | _ => simp [hoff2, relaxableAdrpAddFromSites, hk1, hk2]
                      | _ => simp [hoff2, relaxableAdrpAddFromSites, hk1]

private theorem checkGotPairBytes8Fast_eq (rs : List RelocSite) (off : Nat)
    (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (inst : Instr) (symId : SymId)
    (target : TargetRef) (rd : Reg) :
    checkGotPairBytes8Fast rs off b0 b1 b2 b3 b4 b5 b6 b7 target rd =
      checkFnMachInstWords2Cursor rs off (word32Of4Bytes b0 b1 b2 b3) (word32Of4Bytes b4 b5 b6 b7)
        ⟨inst, .gotPair symId target rd⟩ := by
  unfold checkGotPairBytes8Fast checkFnMachInstWords2Cursor
  cases hmod : Nat.beq (off % 4) 0 with
  | false =>
      have hmod' : decide (off % 4 = 0) = false := by simp [Nat.ne_of_beq_eq_false hmod]
      simp [hmod']
  | true =>
      have hmod' : decide (off % 4 = 0) = true := by simp [Nat.eq_of_beq_eq_true hmod]
      simp only [hmod', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hpk : peekRelocAt off rs with
      | mk r1? rs1 =>
          dsimp only []
          cases hadv : advanceRelocs (off + 4) rs1 with
          | nil => rfl
          | cons r2 rest2 =>
              cases r1? with
              | none => simp [relaxableGotPairFromSites]
              | some r1 =>
                  cases hoff2 : Nat.beq r2.offset (off + 4) with
                  | false =>
                      have hne : (r2.offset == off + 4) = false := beq_false_of_ne (Nat.ne_of_beq_eq_false hoff2)
                      simp [hoff2, hne, relaxableGotPairFromSites]
                  | true =>
                      have heq2 : (r2.offset == off + 4) = true := beq_iff_eq.mpr (Nat.eq_of_beq_eq_true hoff2)
                      simp only [heq2, ↓reduceIte]
                      cases hk1 : r1.kind with
                      | adrGotPage =>
                          cases hk2 : r2.kind with
                          | ld64GotLo12Nc =>
                              simp only [hoff2]
                              unfold relaxableGotPairFromSites
                              simp only [hk1, hk2, bne_self_eq_false, Bool.false_or, beq_self_eq_true, Bool.true_and]
                              have h_adrp := adrp_mask_bytes b0 b1 b2 b3
                              have h_ldr := ldr64Unsigned_mask_bytes b4 b5 b6 b7
                              have h_rd := word32_rd_toNat b0 b1 b2 b3
                              have h_rd1 := word32_rd_toNat b4 b5 b6 b7
                              have h_rn1 := word32_rn_toNat b4 b5 b6 b7
                              have h_reg := regFromZRBits_setWidth5_iff b0 b1 b2 b3 rd
                              have heq_rd1 : Nat.beq (Nat.land b0.toNat 0x1f) (Nat.land b4.toNat 0x1f) =
                                  ((word32Of4Bytes b0 b1 b2 b3 &&& 0x1f#32) == (word32Of4Bytes b4 b5 b6 b7 &&& 0x1f#32)) := by
                                rw [← h_rd, ← h_rd1]
                                cases h : Nat.beq (word32Of4Bytes b0 b1 b2 b3 &&& 0x1f#32).toNat (word32Of4Bytes b4 b5 b6 b7 &&& 0x1f#32).toNat with
                                | true => simp [BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h)]
                                | false => exact (beq_false_of_ne (fun heq => Nat.ne_of_beq_eq_false h (congrArg BitVec.toNat heq))).symm
                              have heq_rn1 : Nat.beq (Nat.land b0.toNat 0x1f) (Nat.lor (Nat.shiftRight b4.toNat 5) (Nat.shiftLeft (Nat.land b5.toNat 0x3) 3)) =
                                  ((word32Of4Bytes b0 b1 b2 b3 &&& 0x1f#32) == ((word32Of4Bytes b4 b5 b6 b7 >>> 5) &&& 0x1f#32)) := by
                                rw [← h_rd, ← h_rn1]
                                cases h : Nat.beq (word32Of4Bytes b0 b1 b2 b3 &&& 0x1f#32).toNat ((word32Of4Bytes b4 b5 b6 b7 >>> 5) &&& 0x1f#32).toNat with
                                | true => simp [BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h)]
                                | false => exact (beq_false_of_ne (fun heq => Nat.ne_of_beq_eq_false h (congrArg BitVec.toNat heq))).symm
                              congr 1
                              apply Bool.eq_iff_iff.mpr
                              simp only [fastIntBeq_eq, fastTargetRefBeq_eq]
                              rw [h_adrp]
                              constructor
                              · intro h
                                cases rd with
                                | xzr | sp => simp at h
                                | gpr r =>
                                    simp only [Bool.and_eq_true] at h
                                    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlt, hr⟩, hadrp⟩, h7⟩, h6⟩, hrd1⟩, hrn1⟩, ha1⟩, ha2⟩, ht1⟩, ht2⟩
                                    have hldr : Arm64.Obj.isLdr64UnsignedWord (word32Of4Bytes b4 b5 b6 b7) = true := by
                                      rw [← h_ldr, h7, h6]; rfl
                                    have hreg' : ((word32Of4Bytes b0 b1 b2 b3 &&& 0x1f#32) != 0x1f#32 &&
                                        (Reg.fromZRBits ((word32Of4Bytes b0 b1 b2 b3 &&& 0x1f#32).setWidth 5) == .gpr r)) = true := by
                                      dsimp only [] at h_reg
                                      rw [h_reg, hlt, hr]; rfl
                                    simp only [Bool.and_eq_true] at hreg'
                                    have ht1' : r1.target = target := beq_iff_eq.mp ht1
                                    have ht2' : r2.target = target := beq_iff_eq.mp ht2
                                    have ha1' : r1.addend = 0 := beq_iff_eq.mp ha1
                                    have ha2' : r2.addend = 0 := beq_iff_eq.mp ha2
                                    rw [heq_rd1] at hrd1; rw [heq_rn1] at hrn1
                                    have hnezr : (Reg.gpr r != Reg.xzr) = true := rfl
                                    simp only [ha1', ha2', ht1', ht2', hadrp, hldr, hrd1, hrn1, hreg'.1, hreg'.2, hnezr,
                                      bne_self_eq_false, beq_self_eq_true, Bool.false_eq_true, Bool.and_true, ↓reduceIte]
                              · intro h
                                by_cases ha1 : (r1.addend != 0) = true
                                · simp [ha1] at h
                                · have ha1f : (r1.addend != 0) = false := Bool.eq_false_iff.mpr ha1
                                  have ha1' : r1.addend = 0 := by simpa [bne] using ha1f
                                  simp only [ha1f, Bool.false_eq_true, ↓reduceIte] at h
                                  by_cases hcond : ((r1.target == r2.target) && (r2.addend == 0) &&
                                      isAdrpWord (word32Of4Bytes b0 b1 b2 b3) &&
                                      Arm64.Obj.isLdr64UnsignedWord (word32Of4Bytes b4 b5 b6 b7) &&
                                      ((word32Of4Bytes b0 b1 b2 b3 &&& 0x1f#32) == (word32Of4Bytes b4 b5 b6 b7 &&& 0x1f#32)) &&
                                      ((word32Of4Bytes b0 b1 b2 b3 &&& 0x1f#32) == ((word32Of4Bytes b4 b5 b6 b7 >>> 5) &&& 0x1f#32)) &&
                                      ((word32Of4Bytes b0 b1 b2 b3 &&& 0x1f#32) != 0x1f#32)) = true
                                  · simp only [hcond, ↓reduceIte, Bool.and_eq_true] at h
                                    simp only [Bool.and_eq_true] at hcond
                                    rcases hcond with ⟨⟨⟨⟨⟨⟨ht12, ha2⟩, hadrp⟩, hldr⟩, hrd1⟩, hrn1⟩, hne31⟩
                                    rcases h with ⟨⟨hfrom, ht1⟩, _⟩
                                    have hreg' := Eq.trans h_reg.symm (show _ = true by rw [hne31, hfrom]; rfl)
                                    cases rd with
                                    | xzr | sp => simp at hreg'
                                    | gpr r =>
                                        simp only [Bool.and_eq_true] at hreg'
                                        have ht1' : r1.target = target := beq_iff_eq.mp ht1
                                        have ht12' : r1.target = r2.target := beq_iff_eq.mp ht12
                                        have ha2' : r2.addend = 0 := beq_iff_eq.mp ha2
                                        have hldr' : (Nat.beq b7.toNat 0xf9 && Nat.beq (Nat.land b6.toNat 0xc0) 0x40) = true := by
                                          rw [h_ldr]; exact hldr
                                        simp only [Bool.and_eq_true] at hldr'
                                        rw [← heq_rd1] at hrd1; rw [← heq_rn1] at hrn1
                                        simp only [hreg'.1, hreg'.2, hadrp, hldr'.1, hldr'.2, hrd1, hrn1,
                                              ha1', ha2', ← ht12', ht1', beq_self_eq_true, Bool.and_true]
                                  · have hcondf : _ = false := Bool.eq_false_iff.mpr hcond
                                    simp [hcondf] at h
                          | _ => simp [hoff2, relaxableGotPairFromSites, hk1, hk2]
                      | _ => simp [hoff2, relaxableGotPairFromSites, hk1]

/-- Linear `O(|insts| + |rs|)` single-pass checker of a byte slice against `FnMachInst`s,
    threading a sorted relocation cursor `rs` positioned at `≤ off - 4`. -/
@[expose] def checkFnMachBytesCursor :
    List RelocSite → Nat → List (BitVec 8) → List FnMachInst → Bool
  | _, _, [], [] => true
  | rs, off, bs, mi :: miRest =>
      match mi.reloc with
      | .none =>
          match bs with
          | b0 :: b1 :: b2 :: b3 :: bsRest =>
              match Nat.beq (off % 4) 0 with
              | false => false
              | true =>
                  match advanceRelocs off rs with
                  | [] =>
                      match FastDecode.checkDecodeBytes4Fast b0 b1 b2 b3 mi.inst with
                      | true => checkFnMachBytesCursor [] (off + 4) bsRest miRest
                      | false => false
                  | r :: rest =>
                      match Nat.beq r.offset off with
                      | true => false
                      | false =>
                          match FastDecode.checkDecodeBytes4Fast b0 b1 b2 b3 mi.inst with
                          | true => checkFnMachBytesCursor (r :: rest) (off + 4) bsRest miRest
                          | false => false
          | _ => false
      | .call26 _ target argCount retCount _ addend vargCount vretCount
      | .call26Sret _ target argCount retCount _ addend vargCount vretCount =>
          match bs with
          | _ :: _ :: _ :: b3 :: bsRest =>
              match checkCall26Bytes4Fast rs off b3 target argCount retCount addend vargCount vretCount with
              | (true, rsNext) => checkFnMachBytesCursor rsNext (off + 4) bsRest miRest
              | (false, _) => false
          | _ => false
      | .jump26 _ target argCount addend vargCount
      | .jump26Sret _ target argCount addend vargCount =>
          match bs with
          | _ :: _ :: _ :: b3 :: bsRest =>
              match checkJump26Bytes4Fast rs off b3 target argCount addend vargCount with
              | (true, rsNext) => checkFnMachBytesCursor rsNext (off + 4) bsRest miRest
              | (false, _) => false
          | _ => false
      | .adrpAdd _ target addend rd =>
          match bs with
          | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: bsRest =>
              match checkAdrpAddBytes8Fast rs off b0 b1 b2 b3 b4 b5 b6 b7 target addend rd with
              | (true, rsNext) => checkFnMachBytesCursor rsNext (off + 8) bsRest miRest
              | (false, _) => false
          | _ => false
      | .gotPair _ target rd =>
          match bs with
          | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: bsRest =>
              match checkGotPairBytes8Fast rs off b0 b1 b2 b3 b4 b5 b6 b7 target rd with
              | (true, rsNext) => checkFnMachBytesCursor rsNext (off + 8) bsRest miRest
              | (false, _) => false
          | _ => false
      | .stackProbeLoop _ _ _ =>
          match bs with
          | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
            b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: bsRest =>
              match checkFnMachInstWords4Cursor rs off
                (word32Of4Bytes b0 b1 b2 b3) (word32Of4Bytes b4 b5 b6 b7)
                (word32Of4Bytes b8 b9 b10 b11) (word32Of4Bytes b12 b13 b14 b15) mi with
              | (true, rsNext) => checkFnMachBytesCursor rsNext (off + 16) bsRest miRest
              | (false, _) => false
          | _ => false
      | _ =>
          match bs with
          | b0 :: b1 :: b2 :: b3 :: bsRest =>
              match checkFnMachInstWordCursor rs off (word32Of4Bytes b0 b1 b2 b3) mi with
              | (true, rsNext) => checkFnMachBytesCursor rsNext (off + 4) bsRest miRest
              | (false, _) => false
          | _ => false
  | _, _, _, _ => false

theorem checkFnMachInstWordCursor_eq {orig rs : List RelocSite} {off : Nat} {w : BitVec 32}
    {mi : FnMachInst} (hinv : RelocCursorInv orig rs (off - 4)) :
    (checkFnMachInstWordCursor rs off w mi).1 = checkFnMachInstWord orig off w mi := by
  unfold checkFnMachInstWordCursor checkFnMachInstWord
  by_cases hmod : decide (off % 4 = 0) = true
  · simp only [hmod, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases mi with ⟨inst, rel⟩
    cases rel with
    | adrpAdd _ _ _ _ | gotPair _ _ _ | stackProbeLoop _ _ _ => rfl
    | none =>
        have hcase := advanceRelocs_cases_relocSiteAt hinv (Nat.sub_le off 4)
        cases h : advanceRelocs off rs with
        | nil => simp only [h] at hcase; simp [hcase]
        | cons r rest =>
            simp only [h] at hcase
            by_cases heq : (r.offset == off) = true
            · simp only [heq, ↓reduceIte] at hcase ⊢; simp [hcase.1]
            · have hf : (r.offset == off) = false := Bool.eq_false_iff.mpr heq
              simp only [hf, Bool.false_eq_true, ↓reduceIte] at hcase ⊢; simp [hcase]
    | call26 _ target argCount retCount _ addend vargCount vretCount
    | call26Sret _ target argCount retCount _ addend vargCount vretCount =>
        have hcase := advanceRelocs_cases_relocSiteAt hinv (Nat.sub_le off 4)
        cases h : advanceRelocs off rs with
        | nil => simp only [h] at hcase; simp [hcase]
        | cons r rest =>
            simp only [h] at hcase
            by_cases heq : (r.offset == off) = true
            · simp only [heq, ↓reduceIte] at hcase ⊢; simp [hcase.1]
            · have hf : (r.offset == off) = false := Bool.eq_false_iff.mpr heq
              simp only [hf, Bool.false_eq_true, ↓reduceIte] at hcase ⊢; simp [hcase]
    | jump26 _ target argCount addend vargCount
    | jump26Sret _ target argCount addend vargCount =>
        have hcase := advanceRelocs_cases_relocSiteAt hinv (Nat.sub_le off 4)
        cases h : advanceRelocs off rs with
        | nil => simp only [h] at hcase; simp [hcase]
        | cons r rest =>
            simp only [h] at hcase
            by_cases heq : (r.offset == off) = true
            · simp only [heq, ↓reduceIte] at hcase ⊢; simp [hcase.1]
            · have hf : (r.offset == off) = false := Bool.eq_false_iff.mpr heq
              simp only [hf, Bool.false_eq_true, ↓reduceIte] at hcase ⊢; simp [hcase]
    | adrpPage _ target addend rd =>
        have hcase := advanceRelocs_cases_relocSiteAt hinv (Nat.sub_le off 4)
        cases h : advanceRelocs off rs with
        | nil => simp only [h] at hcase; simp [hcase]
        | cons r rest =>
            simp only [h] at hcase
            by_cases heq : (r.offset == off) = true
            · simp only [heq, ↓reduceIte] at hcase ⊢
              have hnext : (peekRelocAt (off + 4) rest).1 = relocSiteAt orig (off + 4) :=
                peekRelocAt_fst_eq hcase.2 (by omega)
              simp only [hcase.1, hnext]
              rfl
            · have hf : (r.offset == off) = false := Bool.eq_false_iff.mpr heq
              simp only [hf, Bool.false_eq_true, ↓reduceIte] at hcase ⊢; simp [hcase]
    | addLo12 _ target addend rd rn =>
        by_cases hlt : decide (off < 4) = true
        · simp only [hlt, ↓reduceIte]
          have hcase := advanceRelocs_cases_relocSiteAt hinv (Nat.sub_le off 4)
          cases h : advanceRelocs off rs with
          | nil => simp only [h] at hcase; simp [hcase]
          | cons r rest =>
              simp only [h] at hcase
              by_cases heq : (r.offset == off) = true
              · simp only [heq, ↓reduceIte] at hcase ⊢
                simp only [hcase.1, notRelaxableAddLo12FromPrev, notRelaxableAddLo12At, hlt, ↓reduceIte]
              · have hf : (r.offset == off) = false := Bool.eq_false_iff.mpr heq
                simp only [hf, Bool.false_eq_true, ↓reduceIte] at hcase ⊢; simp [hcase]
        · have hltf : decide (off < 4) = false := Bool.eq_false_iff.mpr hlt
          have hge4 : 4 ≤ off := by
            have : ¬ (off < 4) := by simpa [decide_eq_false_iff_not] using hltf
            omega
          simp only [hltf, Bool.false_eq_true, ↓reduceIte]
          have hprev : (peekRelocAt (off - 4) rs).1 = relocSiteAt orig (off - 4) :=
            peekRelocAt_fst_eq hinv (Nat.le_refl _)
          have hinv1 : RelocCursorInv orig (peekRelocAt (off - 4) rs).2 (off - 4 + 1) :=
            peekRelocAt_snd_inv hinv (Nat.le_refl _)
          have hcase := advanceRelocs_cases_relocSiteAt hinv1 (by omega : off - 4 + 1 ≤ off)
          cases h : advanceRelocs off (peekRelocAt (off - 4) rs).2 with
          | nil => simp only [h] at hcase; simp [hcase]
          | cons r rest =>
              simp only [h] at hcase
              by_cases heq : (r.offset == off) = true
              · simp only [heq, ↓reduceIte] at hcase ⊢
                simp only [hcase.1, notRelaxableAddLo12FromPrev, notRelaxableAddLo12At,
                  hltf, Bool.false_eq_true, ↓reduceIte, hprev]
                rfl
              · have hf : (r.offset == off) = false := Bool.eq_false_iff.mpr heq
                simp only [hf, Bool.false_eq_true, ↓reduceIte] at hcase ⊢; simp [hcase]
    | adrGotPage _ target rd =>
        have hcase := advanceRelocs_cases_relocSiteAt hinv (Nat.sub_le off 4)
        cases h : advanceRelocs off rs with
        | nil => simp only [h] at hcase; simp [hcase]
        | cons r rest =>
            simp only [h] at hcase
            by_cases heq : (r.offset == off) = true
            · simp only [heq, ↓reduceIte] at hcase ⊢
              have hnext : (peekRelocAt (off + 4) rest).1 = relocSiteAt orig (off + 4) :=
                peekRelocAt_fst_eq hcase.2 (by omega)
              simp only [hcase.1, hnext]
              rfl
            · have hf : (r.offset == off) = false := Bool.eq_false_iff.mpr heq
              simp only [hf, Bool.false_eq_true, ↓reduceIte] at hcase ⊢; simp [hcase]
    | ld64GotLo12 _ target rt rn =>
        by_cases hlt : decide (off < 4) = true
        · simp only [hlt, ↓reduceIte]
          have hcase := advanceRelocs_cases_relocSiteAt hinv (Nat.sub_le off 4)
          cases h : advanceRelocs off rs with
          | nil => simp only [h] at hcase; simp [hcase]
          | cons r rest =>
              simp only [h] at hcase
              by_cases heq : (r.offset == off) = true
              · simp only [heq, ↓reduceIte] at hcase ⊢
                simp only [hcase.1, notRelaxableGotLdrFromPrev, notRelaxableGotLdrAt, hlt, Bool.or_true, ↓reduceIte]
              · have hf : (r.offset == off) = false := Bool.eq_false_iff.mpr heq
                simp only [hf, Bool.false_eq_true, ↓reduceIte] at hcase ⊢; simp [hcase]
        · have hltf : decide (off < 4) = false := Bool.eq_false_iff.mpr hlt
          have hge4 : 4 ≤ off := by
            have : ¬ (off < 4) := by simpa [decide_eq_false_iff_not] using hltf
            omega
          simp only [hltf, Bool.false_eq_true, ↓reduceIte]
          have hprev : (peekRelocAt (off - 4) rs).1 = relocSiteAt orig (off - 4) :=
            peekRelocAt_fst_eq hinv (Nat.le_refl _)
          have hinv1 : RelocCursorInv orig (peekRelocAt (off - 4) rs).2 (off - 4 + 1) :=
            peekRelocAt_snd_inv hinv (Nat.le_refl _)
          have hcase := advanceRelocs_cases_relocSiteAt hinv1 (by omega : off - 4 + 1 ≤ off)
          cases h : advanceRelocs off (peekRelocAt (off - 4) rs).2 with
          | nil => simp only [h] at hcase; simp [hcase]
          | cons r rest =>
              simp only [h] at hcase
              by_cases heq : (r.offset == off) = true
              · simp only [heq, ↓reduceIte] at hcase ⊢
                simp only [hcase.1, notRelaxableGotLdrFromPrev, notRelaxableGotLdrAt,
                  hltf, Bool.or_false, hprev]
                rfl
              · have hf : (r.offset == off) = false := Bool.eq_false_iff.mpr heq
                simp only [hf, Bool.false_eq_true, ↓reduceIte] at hcase ⊢; simp [hcase]
    | ldstLo12 _ target addend kind =>
        have hcase := advanceRelocs_cases_relocSiteAt hinv (Nat.sub_le off 4)
        cases h : advanceRelocs off rs with
        | nil =>
            simp only [h] at hcase
            cases isLdstLo12Kind kind <;> cases AtomSep.lo12RelocScale? kind <;> simp [hcase]
        | cons r rest =>
            simp only [h] at hcase
            by_cases heq : (r.offset == off) = true
            · simp only [heq, ↓reduceIte] at hcase ⊢
              cases isLdstLo12Kind kind <;> cases AtomSep.lo12RelocScale? kind <;> simp [hcase.1]
            · have hf : (r.offset == off) = false := Bool.eq_false_iff.mpr heq
              simp only [hf, Bool.false_eq_true, ↓reduceIte] at hcase ⊢
              cases isLdstLo12Kind kind <;> cases AtomSep.lo12RelocScale? kind <;> simp [hcase]
    | blr argCount retCount _ _ vargCount vretCount =>
        have hcase := advanceRelocs_cases_relocSiteAt hinv (Nat.sub_le off 4)
        cases h : advanceRelocs off rs with
        | nil => simp only [h] at hcase; simp [hcase]
        | cons r rest =>
            simp only [h] at hcase
            by_cases heq : (r.offset == off) = true
            · simp only [heq, ↓reduceIte] at hcase ⊢; simp [hcase.1]
            · have hf : (r.offset == off) = false := Bool.eq_false_iff.mpr heq
              simp only [hf, Bool.false_eq_true, ↓reduceIte] at hcase ⊢; simp [hcase]
    | tailBr argCount vargCount =>
        have hcase := advanceRelocs_cases_relocSiteAt hinv (Nat.sub_le off 4)
        cases h : advanceRelocs off rs with
        | nil => simp only [h] at hcase; simp [hcase]
        | cons r rest =>
            simp only [h] at hcase
            by_cases heq : (r.offset == off) = true
            · simp only [heq, ↓reduceIte] at hcase ⊢; simp [hcase.1]
            · have hf : (r.offset == off) = false := Bool.eq_false_iff.mpr heq
              simp only [hf, Bool.false_eq_true, ↓reduceIte] at hcase ⊢; simp [hcase]
    | adrAnchor anchorOff =>
        have hcase := advanceRelocs_cases_relocSiteAt hinv (Nat.sub_le off 4)
        cases h : advanceRelocs off rs with
        | nil => simp only [h] at hcase; simp [hcase]
        | cons r rest =>
            simp only [h] at hcase
            by_cases heq : (r.offset == off) = true
            · simp only [heq, ↓reduceIte] at hcase ⊢; simp [hcase.1]
            · have hf : (r.offset == off) = false := Bool.eq_false_iff.mpr heq
              simp only [hf, Bool.false_eq_true, ↓reduceIte] at hcase ⊢; simp [hcase]
    | jumpTable cases =>
        have hcase := advanceRelocs_cases_relocSiteAt hinv (Nat.sub_le off 4)
        cases h : advanceRelocs off rs with
        | nil => simp only [h] at hcase; simp [hcase]
        | cons r rest =>
            simp only [h] at hcase
            by_cases heq : (r.offset == off) = true
            · simp only [heq, ↓reduceIte] at hcase ⊢; simp [hcase.1]
            · have hf : (r.offset == off) = false := Bool.eq_false_iff.mpr heq
              simp only [hf, Bool.false_eq_true, ↓reduceIte] at hcase ⊢; simp [hcase]
    | selfCall _ argCount retCount _ _ vargCount vretCount =>
        have hcase := advanceRelocs_cases_relocSiteAt hinv (Nat.sub_le off 4)
        cases h : advanceRelocs off rs with
        | nil => simp only [h] at hcase; simp [hcase]
        | cons r rest =>
            simp only [h] at hcase
            by_cases heq : (r.offset == off) = true
            · simp only [heq, ↓reduceIte] at hcase ⊢; simp [hcase.1]
            · have hf : (r.offset == off) = false := Bool.eq_false_iff.mpr heq
              simp only [hf, Bool.false_eq_true, ↓reduceIte] at hcase ⊢; simp [hcase]
    | selfTailCall _ argCount _ vargCount =>
        have hcase := advanceRelocs_cases_relocSiteAt hinv (Nat.sub_le off 4)
        cases h : advanceRelocs off rs with
        | nil => simp only [h] at hcase; simp [hcase]
        | cons r rest =>
            simp only [h] at hcase
            by_cases heq : (r.offset == off) = true
            · simp only [heq, ↓reduceIte] at hcase ⊢; simp [hcase.1]
            · have hf : (r.offset == off) = false := Bool.eq_false_iff.mpr heq
              simp only [hf, Bool.false_eq_true, ↓reduceIte] at hcase ⊢; simp [hcase]
  · have hf : decide (off % 4 = 0) = false := Bool.eq_false_iff.mpr hmod
    simp [hf]

theorem checkFnMachInstWordCursor_snd_inv {orig rs : List RelocSite} {off : Nat} {w : BitVec 32}
    {mi : FnMachInst} (hinv : RelocCursorInv orig rs (off - 4))
    (hok : (checkFnMachInstWordCursor rs off w mi).1 = true) :
    RelocCursorInv orig (checkFnMachInstWordCursor rs off w mi).2 off := by
  unfold checkFnMachInstWordCursor at hok ⊢
  by_cases hmod : decide (off % 4 = 0) = true
  · simp only [hmod, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    have hadv := hinv.advance (Nat.sub_le off 4)
    rcases mi with ⟨inst, rel⟩
    cases rel with
    | adrpAdd _ _ _ _ | gotPair _ _ _ | stackProbeLoop _ _ _ => simp at hok
    | none | call26 _ _ _ _ _ _ _ _ | call26Sret _ _ _ _ _ _ _ _ | jump26 _ _ _ _ _ | jump26Sret _ _ _ _ _
    | adrpPage _ _ _ _ | adrGotPage _ _ _ | blr _ _ _ _ _ _ | tailBr _ _
    | adrAnchor _ | jumpTable _ | selfCall _ _ _ _ _ _ _ | selfTailCall _ _ _ _ =>
        cases h : advanceRelocs off rs with
        | nil => rw [h] at hadv; exact hadv
        | cons r rest =>
            rw [h] at hadv
            by_cases heq : (r.offset == off) = true
            · simp only [heq, ↓reduceIte]; exact hadv
            · have hf : (r.offset == off) = false := Bool.eq_false_iff.mpr heq
              simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact hadv
    | ldstLo12 _ _ _ kind =>
        cases h : advanceRelocs off rs with
        | nil => rw [h] at hadv; exact hadv
        | cons r rest =>
            rw [h] at hadv
            by_cases heq : (r.offset == off) = true
            · simp only [heq, ↓reduceIte]
              cases isLdstLo12Kind kind <;> cases AtomSep.lo12RelocScale? kind <;> exact hadv
            · have hf : (r.offset == off) = false := Bool.eq_false_iff.mpr heq
              simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact hadv
    | addLo12 _ _ _ _ _ | ld64GotLo12 _ _ _ _ =>
        by_cases hlt : decide (off < 4) = true
        · simp only [hlt, ↓reduceIte]
          cases h : advanceRelocs off rs with
          | nil => rw [h] at hadv; exact hadv
          | cons r rest =>
              rw [h] at hadv
              by_cases heq : (r.offset == off) = true
              · simp only [heq, ↓reduceIte]; exact hadv
              · have hf : (r.offset == off) = false := Bool.eq_false_iff.mpr heq
                simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact hadv
        · have hltf : decide (off < 4) = false := Bool.eq_false_iff.mpr hlt
          have hge4 : 4 ≤ off := by
            have : ¬ (off < 4) := by simpa [decide_eq_false_iff_not] using hltf
            omega
          simp only [hltf, Bool.false_eq_true, ↓reduceIte]
          have hinv1 := peekRelocAt_snd_inv hinv (Nat.le_refl _)
          have hadv1 := hinv1.advance (by omega : off - 4 + 1 ≤ off)
          cases h : advanceRelocs off (peekRelocAt (off - 4) rs).2 with
          | nil => rw [h] at hadv1; exact hadv1
          | cons r rest =>
              rw [h] at hadv1
              by_cases heq : (r.offset == off) = true
              · simp only [heq, ↓reduceIte]; exact hadv1
              · have hf : (r.offset == off) = false := Bool.eq_false_iff.mpr heq
                simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact hadv1
  · have hf : decide (off % 4 = 0) = false := Bool.eq_false_iff.mpr hmod
    simp [hf] at hok

theorem checkFnMachInstWords2Cursor_eq {orig rs : List RelocSite} {off : Nat} {w0 w1 : BitVec 32}
    {mi : FnMachInst} (hinv : RelocCursorInv orig rs (off - 4)) :
    (checkFnMachInstWords2Cursor rs off w0 w1 mi).1 = checkFnMachInstWords2 orig off w0 w1 mi := by
  unfold checkFnMachInstWords2Cursor checkFnMachInstWords2
  by_cases hmod : decide (off % 4 = 0) = true
  · simp only [hmod, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases mi with ⟨inst, rel⟩
    cases rel with
    | none | call26 _ _ _ _ _ _ _ _ | call26Sret _ _ _ _ _ _ _ _ | jump26 _ _ _ _ _ | jump26Sret _ _ _ _ _
    | adrpPage _ _ _ _ | addLo12 _ _ _ _ _ | adrGotPage _ _ _ | ld64GotLo12 _ _ _ _
    | ldstLo12 _ _ _ _ | blr _ _ _ _ _ _ | tailBr _ _ | adrAnchor _ | jumpTable _ | selfCall _ _ _ _ _ _ _ | selfTailCall _ _ _ _ | stackProbeLoop _ _ _ => rfl
    | adrpAdd _ target addend rd =>
        have hr1 : (peekRelocAt off rs).1 = relocSiteAt orig off :=
          peekRelocAt_fst_eq hinv (Nat.sub_le off 4)
        have hinv1 : RelocCursorInv orig (peekRelocAt off rs).2 (off + 1) :=
          peekRelocAt_snd_inv hinv (Nat.sub_le off 4)
        have hcase2 := advanceRelocs_cases_relocSiteAt hinv1 (by omega : off + 1 ≤ off + 4)
        cases h2 : advanceRelocs (off + 4) (peekRelocAt off rs).2 with
        | nil =>
            simp only [h2] at hcase2
            have hrelax : relaxableAdrpAddWords orig off w0 w1 = none := by
              unfold relaxableAdrpAddWords
              cases relocSiteAt orig off with
              | none => rfl
              | some r1 => by_cases hk : (r1.kind != .adrpHi21) = true <;> simp [hk, hcase2]
            simp [hrelax]
        | cons r2 rest2 =>
            simp only [h2] at hcase2
            have hr2 : (if r2.offset == off + 4 then some r2 else none) = relocSiteAt orig (off + 4) := by
              by_cases heq : (r2.offset == off + 4) = true
              · simp only [heq, ↓reduceIte] at hcase2 ⊢; exact hcase2.1.symm
              · have hf : (r2.offset == off + 4) = false := Bool.eq_false_iff.mpr heq
                simp only [hf, Bool.false_eq_true, ↓reduceIte] at hcase2 ⊢; exact hcase2.symm
            dsimp only
            rw [hr1, hr2]
            rfl
    | gotPair _ target rd =>
        have hr1 : (peekRelocAt off rs).1 = relocSiteAt orig off :=
          peekRelocAt_fst_eq hinv (Nat.sub_le off 4)
        have hinv1 : RelocCursorInv orig (peekRelocAt off rs).2 (off + 1) :=
          peekRelocAt_snd_inv hinv (Nat.sub_le off 4)
        have hcase2 := advanceRelocs_cases_relocSiteAt hinv1 (by omega : off + 1 ≤ off + 4)
        cases h2 : advanceRelocs (off + 4) (peekRelocAt off rs).2 with
        | nil =>
            simp only [h2] at hcase2
            have hrelax : relaxableGotPairWords orig off w0 w1 = none := by
              unfold relaxableGotPairWords
              cases relocSiteAt orig off with
              | none => rfl
              | some r1 => by_cases hk : (r1.kind != .adrGotPage || r1.addend != 0) = true <;> simp [hk, hcase2]
            simp [hrelax]
        | cons r2 rest2 =>
            simp only [h2] at hcase2
            have hr2 : (if r2.offset == off + 4 then some r2 else none) = relocSiteAt orig (off + 4) := by
              by_cases heq : (r2.offset == off + 4) = true
              · simp only [heq, ↓reduceIte] at hcase2 ⊢; exact hcase2.1.symm
              · have hf : (r2.offset == off + 4) = false := Bool.eq_false_iff.mpr heq
                simp only [hf, Bool.false_eq_true, ↓reduceIte] at hcase2 ⊢; exact hcase2.symm
            dsimp only
            rw [hr1, hr2]
            rfl
  · have hf : decide (off % 4 = 0) = false := Bool.eq_false_iff.mpr hmod
    simp [hf]

theorem checkFnMachInstWords2Cursor_snd_inv {orig rs : List RelocSite} {off : Nat} {w0 w1 : BitVec 32}
    {mi : FnMachInst} (hinv : RelocCursorInv orig rs (off - 4))
    (hok : (checkFnMachInstWords2Cursor rs off w0 w1 mi).1 = true) :
    RelocCursorInv orig (checkFnMachInstWords2Cursor rs off w0 w1 mi).2 (off + 4) := by
  unfold checkFnMachInstWords2Cursor at hok ⊢
  by_cases hmod : decide (off % 4 = 0) = true
  · simp only [hmod, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    rcases mi with ⟨inst, rel⟩
    cases rel with
    | none | call26 _ _ _ _ _ _ _ _ | call26Sret _ _ _ _ _ _ _ _ | jump26 _ _ _ _ _ | jump26Sret _ _ _ _ _
    | adrpPage _ _ _ _ | addLo12 _ _ _ _ _ | adrGotPage _ _ _ | ld64GotLo12 _ _ _ _
    | ldstLo12 _ _ _ _ | blr _ _ _ _ _ _ | tailBr _ _ | adrAnchor _ | jumpTable _ | selfCall _ _ _ _ _ _ _ | selfTailCall _ _ _ _ | stackProbeLoop _ _ _ => simp at hok
    | adrpAdd _ target addend rd | gotPair _ target rd =>
        have hinv1 := peekRelocAt_snd_inv hinv (Nat.sub_le off 4)
        have hadv2 := hinv1.advance (by omega : off + 1 ≤ off + 4)
        cases h2 : advanceRelocs (off + 4) (peekRelocAt off rs).2 with
        | nil => rw [h2] at hadv2; exact hadv2
        | cons r2 rest2 => rw [h2] at hadv2; exact hadv2
  · have hf : decide (off % 4 = 0) = false := Bool.eq_false_iff.mpr hmod
    simp [hf] at hok

theorem checkFnMachInstWords4Cursor_eq {orig rs : List RelocSite} {off : Nat}
    {w0 w1 w2 w3 : BitVec 32} {mi : FnMachInst} (hinv : RelocCursorInv orig rs (off - 4)) :
    (checkFnMachInstWords4Cursor rs off w0 w1 w2 w3 mi).1 =
      checkFnMachInstWords4 orig off w0 w1 w2 w3 mi := by
  unfold checkFnMachInstWords4Cursor checkFnMachInstWords4
  by_cases hmod : decide (off % 4 = 0) = true
  · simp only [hmod, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases mi with ⟨inst, rel⟩
    cases rel with
    | none | call26 _ _ _ _ _ _ _ _ | call26Sret _ _ _ _ _ _ _ _ | jump26 _ _ _ _ _ | jump26Sret _ _ _ _ _
    | adrpAdd _ _ _ _ | adrpPage _ _ _ _ | addLo12 _ _ _ _ _
    | gotPair _ _ _ | adrGotPage _ _ _ | ld64GotLo12 _ _ _ _
    | ldstLo12 _ _ _ _ | blr _ _ _ _ _ _ | tailBr _ _ | adrAnchor _ | jumpTable _ | selfCall _ _ _ _ _ _ _ | selfTailCall _ _ _ _ => rfl
    | stackProbeLoop limReg stepPages strBeforeCmp =>
        have hr0 : (peekRelocAt off rs).1 = relocSiteAt orig off :=
          peekRelocAt_fst_eq hinv (Nat.sub_le off 4)
        have hinv0 : RelocCursorInv orig (peekRelocAt off rs).2 (off + 1) :=
          peekRelocAt_snd_inv hinv (Nat.sub_le off 4)
        have hr1 : (peekRelocAt (off + 4) (peekRelocAt off rs).2).1 = relocSiteAt orig (off + 4) :=
          peekRelocAt_fst_eq hinv0 (by omega)
        have hinv1 : RelocCursorInv orig (peekRelocAt (off + 4) (peekRelocAt off rs).2).2 (off + 5) :=
          peekRelocAt_snd_inv hinv0 (by omega)
        have hr2 : (peekRelocAt (off + 8) (peekRelocAt (off + 4) (peekRelocAt off rs).2).2).1 =
            relocSiteAt orig (off + 8) :=
          peekRelocAt_fst_eq hinv1 (by omega)
        have hinv2 : RelocCursorInv orig
            (peekRelocAt (off + 8) (peekRelocAt (off + 4) (peekRelocAt off rs).2).2).2 (off + 9) :=
          peekRelocAt_snd_inv hinv1 (by omega)
        have hcase3 := advanceRelocs_cases_relocSiteAt hinv2 (by omega : off + 9 ≤ off + 12)
        cases h3 : advanceRelocs (off + 12)
            (peekRelocAt (off + 8) (peekRelocAt (off + 4) (peekRelocAt off rs).2).2).2 with
        | nil =>
            simp only [h3] at hcase3
            dsimp only
            rw [hr0, hr1, hr2, hcase3]
            simp
        | cons r3 rest3 =>
            simp only [h3] at hcase3
            have hr3 : (!(r3.offset == off + 12)) = (relocSiteAt orig (off + 12)).isNone := by
              by_cases heq : (r3.offset == off + 12) = true
              · simp only [heq, ↓reduceIte] at hcase3 ⊢; simp [hcase3.1]
              · have hf : (r3.offset == off + 12) = false := Bool.eq_false_iff.mpr heq
                simp only [hf, Bool.false_eq_true, ↓reduceIte] at hcase3 ⊢; simp [hcase3]
            dsimp only
            rw [hr0, hr1, hr2, hr3]
  · have hf : decide (off % 4 = 0) = false := Bool.eq_false_iff.mpr hmod
    simp [hf]

theorem checkFnMachInstWords4Cursor_snd_inv {orig rs : List RelocSite} {off : Nat}
    {w0 w1 w2 w3 : BitVec 32} {mi : FnMachInst} (hinv : RelocCursorInv orig rs (off - 4))
    (hok : (checkFnMachInstWords4Cursor rs off w0 w1 w2 w3 mi).1 = true) :
    RelocCursorInv orig (checkFnMachInstWords4Cursor rs off w0 w1 w2 w3 mi).2 (off + 12) := by
  unfold checkFnMachInstWords4Cursor at hok ⊢
  by_cases hmod : decide (off % 4 = 0) = true
  · simp only [hmod, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    rcases mi with ⟨inst, rel⟩
    cases rel with
    | none | call26 _ _ _ _ _ _ _ _ | call26Sret _ _ _ _ _ _ _ _ | jump26 _ _ _ _ _ | jump26Sret _ _ _ _ _
    | adrpAdd _ _ _ _ | adrpPage _ _ _ _ | addLo12 _ _ _ _ _
    | gotPair _ _ _ | adrGotPage _ _ _ | ld64GotLo12 _ _ _ _
    | ldstLo12 _ _ _ _ | blr _ _ _ _ _ _ | tailBr _ _ | adrAnchor _ | jumpTable _ | selfCall _ _ _ _ _ _ _ | selfTailCall _ _ _ _ => simp at hok
    | stackProbeLoop limReg stepPages strBeforeCmp =>
        have hinv0 := peekRelocAt_snd_inv hinv (Nat.sub_le off 4)
        have hinv1 := peekRelocAt_snd_inv hinv0 (by omega : off + 1 ≤ off + 4)
        have hinv2 := peekRelocAt_snd_inv hinv1 (by omega : off + 5 ≤ off + 8)
        have hadv3 := hinv2.advance (by omega : off + 9 ≤ off + 12)
        cases h3 : advanceRelocs (off + 12)
            (peekRelocAt (off + 8) (peekRelocAt (off + 4) (peekRelocAt off rs).2).2).2 with
        | nil => rw [h3] at hadv3; exact hadv3
        | cons r3 rest3 => rw [h3] at hadv3; exact hadv3
  · have hf : decide (off % 4 = 0) = false := Bool.eq_false_iff.mpr hmod
    simp [hf] at hok

theorem checkFnMachBytesCursor_eq (orig : List RelocSite) :
    ∀ (rs : List RelocSite) (off : Nat) (bs : List (BitVec 8)) (insts : List FnMachInst),
      RelocCursorInv orig rs (off - 4) →
      checkFnMachBytesCursor rs off bs insts = checkFnMachBytes orig off bs insts
  | _, _, [], [], _ => rfl
  | _, _, _ :: _, [], _ => rfl
  | rs, off, bs, mi :: miRest, hinv => by
      cases hrel : mi.reloc with
      | adrpAdd symId target addend rd =>
          match bs with
          | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: bsRest =>
              unfold checkFnMachBytesCursor checkFnMachBytes
              simp only [hrel]
              have hmi : mi = ⟨mi.inst, .adrpAdd symId target addend rd⟩ := by cases mi; simp_all
              rw [checkAdrpAddBytes8Fast_eq rs off b0 b1 b2 b3 b4 b5 b6 b7 mi.inst symId target addend rd, ← hmi]
              have heq := checkFnMachInstWords2Cursor_eq
                (w0 := word32Of4Bytes b0 b1 b2 b3) (w1 := word32Of4Bytes b4 b5 b6 b7)
                (mi := mi) hinv
              cases hres : checkFnMachInstWords2Cursor rs off
                (word32Of4Bytes b0 b1 b2 b3) (word32Of4Bytes b4 b5 b6 b7) mi with
              | mk ok rsNext =>
                  rw [hres] at heq
                  dsimp only at heq
                  cases ok with
                  | false => simp [← heq]
                  | true =>
                      simp only [← heq, Bool.true_and]
                      have hinvNext : RelocCursorInv orig rsNext (off + 4) := by
                        have h' := checkFnMachInstWords2Cursor_snd_inv hinv (by rw [hres])
                        simpa [hres] using h'
                      exact checkFnMachBytesCursor_eq orig rsNext (off + 8) bsRest miRest
                        (by simpa [show off + 8 - 4 = off + 4 by omega] using hinvNext)
          | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
          | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] =>
              unfold checkFnMachBytesCursor checkFnMachBytes; simp [hrel]
      | gotPair symId target rd =>
          match bs with
          | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: bsRest =>
              unfold checkFnMachBytesCursor checkFnMachBytes
              simp only [hrel]
              have hmi : mi = ⟨mi.inst, .gotPair symId target rd⟩ := by cases mi; simp_all
              rw [checkGotPairBytes8Fast_eq rs off b0 b1 b2 b3 b4 b5 b6 b7 mi.inst symId target rd, ← hmi]
              have heq := checkFnMachInstWords2Cursor_eq
                (w0 := word32Of4Bytes b0 b1 b2 b3) (w1 := word32Of4Bytes b4 b5 b6 b7)
                (mi := mi) hinv
              cases hres : checkFnMachInstWords2Cursor rs off
                (word32Of4Bytes b0 b1 b2 b3) (word32Of4Bytes b4 b5 b6 b7) mi with
              | mk ok rsNext =>
                  rw [hres] at heq
                  dsimp only at heq
                  cases ok with
                  | false => simp [← heq]
                  | true =>
                      simp only [← heq, Bool.true_and]
                      have hinvNext : RelocCursorInv orig rsNext (off + 4) := by
                        have h' := checkFnMachInstWords2Cursor_snd_inv hinv (by rw [hres])
                        simpa [hres] using h'
                      exact checkFnMachBytesCursor_eq orig rsNext (off + 8) bsRest miRest
                        (by simpa [show off + 8 - 4 = off + 4 by omega] using hinvNext)
          | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
          | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] =>
              unfold checkFnMachBytesCursor checkFnMachBytes; simp [hrel]
      | stackProbeLoop limReg stepPages strBeforeCmp =>
          match bs with
          | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
            b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: bsRest =>
              unfold checkFnMachBytesCursor checkFnMachBytes
              simp only [hrel]
              have heq := checkFnMachInstWords4Cursor_eq
                (w0 := word32Of4Bytes b0 b1 b2 b3) (w1 := word32Of4Bytes b4 b5 b6 b7)
                (w2 := word32Of4Bytes b8 b9 b10 b11) (w3 := word32Of4Bytes b12 b13 b14 b15)
                (mi := mi) hinv
              cases hres : checkFnMachInstWords4Cursor rs off
                (word32Of4Bytes b0 b1 b2 b3) (word32Of4Bytes b4 b5 b6 b7)
                (word32Of4Bytes b8 b9 b10 b11) (word32Of4Bytes b12 b13 b14 b15) mi with
              | mk ok rsNext =>
                  rw [hres] at heq
                  dsimp only at heq
                  cases ok with
                  | false => simp [← heq]
                  | true =>
                      simp only [← heq, Bool.true_and]
                      have hinvNext : RelocCursorInv orig rsNext (off + 12) := by
                        have h' := checkFnMachInstWords4Cursor_snd_inv hinv (by rw [hres])
                        simpa [hres] using h'
                      exact checkFnMachBytesCursor_eq orig rsNext (off + 16) bsRest miRest
                        (by simpa [show off + 16 - 4 = off + 12 by omega] using hinvNext)
          | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
          | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _]
          | [_, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _]
          | [_, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _]
          | [_, _, _, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _, _, _]
          | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _] =>
              unfold checkFnMachBytesCursor checkFnMachBytes; simp [hrel]
      | none =>
          match bs with
          | b0 :: b1 :: b2 :: b3 :: bsRest =>
              unfold checkFnMachBytesCursor checkFnMachBytes
              simp only [hrel]
              have heq := checkFnMachInstWordCursor_eq
                (w := word32Of4Bytes b0 b1 b2 b3) (mi := mi) hinv
              unfold checkFnMachInstWordCursor at heq
              simp only [hrel] at heq
              cases hmod : Nat.beq (off % 4) 0 with
              | false =>
                  have hmod' : decide (off % 4 = 0) = false := by
                    simp [Nat.ne_of_beq_eq_false hmod]
                  simp only [hmod', Bool.not_false, ↓reduceIte] at heq
                  simp [← heq]
              | true =>
                  have hmod' : decide (off % 4 = 0) = true := by
                    simp [Nat.eq_of_beq_eq_true hmod]
                  simp only [hmod', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heq
                  have hadvInv : RelocCursorInv orig (advanceRelocs off rs) off :=
                    hinv.advance (by omega)
                  cases hadv : advanceRelocs off rs with
                  | nil =>
                      rw [hadv] at heq hadvInv
                      dsimp only [] at heq
                      rw [← FastDecode.checkDecodeBytes4Fast_eq b0 b1 b2 b3 mi.inst] at heq
                      cases hdec : FastDecode.checkDecodeBytes4Fast b0 b1 b2 b3 mi.inst with
                      | false => rw [hdec] at heq; simp [← heq]
                      | true =>
                          rw [hdec] at heq
                          simp only [← heq, Bool.true_and]
                          exact checkFnMachBytesCursor_eq orig [] (off + 4) bsRest miRest
                            (by simpa [show off + 4 - 4 = off by omega] using hadvInv)
                  | cons r rest =>
                      rw [hadv] at heq hadvInv
                      dsimp only [] at heq ⊢
                      cases hroff : Nat.beq r.offset off with
                      | true =>
                          have hroff' : (r.offset == off) = true := by
                            rw [Nat.eq_of_beq_eq_true hroff, beq_self_eq_true]
                          simp only [hroff', ↓reduceIte] at heq
                          simp [← heq]
                      | false =>
                          have hroff' : (r.offset == off) = false :=
                            beq_false_of_ne (Nat.ne_of_beq_eq_false hroff)
                          simp only [hroff', Bool.false_eq_true, ↓reduceIte] at heq
                          rw [← FastDecode.checkDecodeBytes4Fast_eq b0 b1 b2 b3 mi.inst] at heq
                          dsimp only []
                          cases hdec : FastDecode.checkDecodeBytes4Fast b0 b1 b2 b3 mi.inst with
                          | false => rw [hdec] at heq; simp [← heq]
                          | true =>
                              rw [hdec] at heq
                              simp only [← heq, Bool.true_and]
                              exact checkFnMachBytesCursor_eq orig (r :: rest) (off + 4) bsRest miRest
                                (by simpa [show off + 4 - 4 = off by omega] using hadvInv)
          | [] | [_] | [_, _] | [_, _, _] =>
              unfold checkFnMachBytesCursor checkFnMachBytes; simp [hrel]
      | call26 symId target argCount retCount cs addend vargCount vretCount =>
          match bs with
          | b0 :: b1 :: b2 :: b3 :: bsRest =>
              unfold checkFnMachBytesCursor checkFnMachBytes
              simp only [hrel]
              have hmi : mi = ⟨mi.inst, .call26 symId target argCount retCount cs addend vargCount vretCount⟩ := by
                cases mi; simp_all
              rw [checkCall26Bytes4Fast_eq rs off b0 b1 b2 b3 mi.inst symId target argCount retCount cs addend vargCount vretCount, ← hmi]
              have heq := checkFnMachInstWordCursor_eq
                (w := word32Of4Bytes b0 b1 b2 b3) (mi := mi) hinv
              cases hres : checkFnMachInstWordCursor rs off (word32Of4Bytes b0 b1 b2 b3) mi with
              | mk ok rsNext =>
                  rw [hres] at heq; dsimp only at heq
                  cases ok with
                  | false => simp [← heq]
                  | true =>
                      simp only [← heq, Bool.true_and]
                      have hinvNext : RelocCursorInv orig rsNext off := by
                        have h' := checkFnMachInstWordCursor_snd_inv hinv (by rw [hres])
                        simpa [hres] using h'
                      exact checkFnMachBytesCursor_eq orig rsNext (off + 4) bsRest miRest
                        (by simpa [show off + 4 - 4 = off by omega] using hinvNext)
          | [] | [_] | [_, _] | [_, _, _] =>
              unfold checkFnMachBytesCursor checkFnMachBytes; simp [hrel]
      | call26Sret symId target argCount retCount cs addend vargCount vretCount =>
          match bs with
          | b0 :: b1 :: b2 :: b3 :: bsRest =>
              unfold checkFnMachBytesCursor checkFnMachBytes
              simp only [hrel]
              have hmi : mi = ⟨mi.inst, .call26Sret symId target argCount retCount cs addend vargCount vretCount⟩ := by
                cases mi; simp_all
              rw [checkCall26SretBytes4Fast_eq rs off b0 b1 b2 b3 mi.inst symId target argCount retCount cs addend vargCount vretCount, ← hmi]
              have heq := checkFnMachInstWordCursor_eq
                (w := word32Of4Bytes b0 b1 b2 b3) (mi := mi) hinv
              cases hres : checkFnMachInstWordCursor rs off (word32Of4Bytes b0 b1 b2 b3) mi with
              | mk ok rsNext =>
                  rw [hres] at heq; dsimp only at heq
                  cases ok with
                  | false => simp [← heq]
                  | true =>
                      simp only [← heq, Bool.true_and]
                      have hinvNext : RelocCursorInv orig rsNext off := by
                        have h' := checkFnMachInstWordCursor_snd_inv hinv (by rw [hres])
                        simpa [hres] using h'
                      exact checkFnMachBytesCursor_eq orig rsNext (off + 4) bsRest miRest
                        (by simpa [show off + 4 - 4 = off by omega] using hinvNext)
          | [] | [_] | [_, _] | [_, _, _] =>
              unfold checkFnMachBytesCursor checkFnMachBytes; simp [hrel]
      | jump26 symId target argCount addend vargCount =>
          match bs with
          | b0 :: b1 :: b2 :: b3 :: bsRest =>
              unfold checkFnMachBytesCursor checkFnMachBytes
              simp only [hrel]
              have hmi : mi = ⟨mi.inst, .jump26 symId target argCount addend vargCount⟩ := by
                cases mi; simp_all
              rw [checkJump26Bytes4Fast_eq rs off b0 b1 b2 b3 mi.inst symId target argCount addend vargCount, ← hmi]
              have heq := checkFnMachInstWordCursor_eq
                (w := word32Of4Bytes b0 b1 b2 b3) (mi := mi) hinv
              cases hres : checkFnMachInstWordCursor rs off (word32Of4Bytes b0 b1 b2 b3) mi with
              | mk ok rsNext =>
                  rw [hres] at heq; dsimp only at heq
                  cases ok with
                  | false => simp [← heq]
                  | true =>
                      simp only [← heq, Bool.true_and]
                      have hinvNext : RelocCursorInv orig rsNext off := by
                        have h' := checkFnMachInstWordCursor_snd_inv hinv (by rw [hres])
                        simpa [hres] using h'
                      exact checkFnMachBytesCursor_eq orig rsNext (off + 4) bsRest miRest
                        (by simpa [show off + 4 - 4 = off by omega] using hinvNext)
          | [] | [_] | [_, _] | [_, _, _] =>
              unfold checkFnMachBytesCursor checkFnMachBytes; simp [hrel]
      | jump26Sret symId target argCount addend vargCount =>
          match bs with
          | b0 :: b1 :: b2 :: b3 :: bsRest =>
              unfold checkFnMachBytesCursor checkFnMachBytes
              simp only [hrel]
              have hmi : mi = ⟨mi.inst, .jump26Sret symId target argCount addend vargCount⟩ := by
                cases mi; simp_all
              rw [checkJump26SretBytes4Fast_eq rs off b0 b1 b2 b3 mi.inst symId target argCount addend vargCount, ← hmi]
              have heq := checkFnMachInstWordCursor_eq
                (w := word32Of4Bytes b0 b1 b2 b3) (mi := mi) hinv
              cases hres : checkFnMachInstWordCursor rs off (word32Of4Bytes b0 b1 b2 b3) mi with
              | mk ok rsNext =>
                  rw [hres] at heq; dsimp only at heq
                  cases ok with
                  | false => simp [← heq]
                  | true =>
                      simp only [← heq, Bool.true_and]
                      have hinvNext : RelocCursorInv orig rsNext off := by
                        have h' := checkFnMachInstWordCursor_snd_inv hinv (by rw [hres])
                        simpa [hres] using h'
                      exact checkFnMachBytesCursor_eq orig rsNext (off + 4) bsRest miRest
                        (by simpa [show off + 4 - 4 = off by omega] using hinvNext)
          | [] | [_] | [_, _] | [_, _, _] =>
              unfold checkFnMachBytesCursor checkFnMachBytes; simp [hrel]
      | adrpPage _ _ _ _ | addLo12 _ _ _ _ _ | adrGotPage _ _ _ | ld64GotLo12 _ _ _ _
      | ldstLo12 _ _ _ _ | blr _ _ _ _ _ _ | tailBr _ _ | adrAnchor _ | jumpTable _ | selfCall _ _ _ _ _ _ _ | selfTailCall _ _ _ _ =>
          match bs with
          | b0 :: b1 :: b2 :: b3 :: bsRest =>
              unfold checkFnMachBytesCursor checkFnMachBytes
              simp only [hrel]
              have heq := checkFnMachInstWordCursor_eq
                (w := word32Of4Bytes b0 b1 b2 b3) (mi := mi) hinv
              cases hres : checkFnMachInstWordCursor rs off
                (word32Of4Bytes b0 b1 b2 b3) mi with
              | mk ok rsNext =>
                  rw [hres] at heq
                  dsimp only at heq
                  cases ok with
                  | false => simp [← heq]
                  | true =>
                      simp only [← heq, Bool.true_and]
                      have hinvNext : RelocCursorInv orig rsNext off := by
                        have h' := checkFnMachInstWordCursor_snd_inv hinv (by rw [hres])
                        simpa [hres] using h'
                      exact checkFnMachBytesCursor_eq orig rsNext (off + 4) bsRest miRest
                        (by simpa [show off + 4 - 4 = off by omega] using hinvNext)
          | [] | [_] | [_, _] | [_, _, _] =>
              unfold checkFnMachBytesCursor checkFnMachBytes; simp [hrel]

/-- Check a single `FnMachBlock` against its exact byte slice `bs`.
    When `relocs` has strictly increasing `.offset`s, threads a linear `O(|b| + |relocs|)` cursor;
    otherwise falls back to `checkFnMachBytes` so soundness and completeness hold unconditionally. -/
@[expose] def checkFnMachBlockBytes (relocs : List RelocSite) (bs : List (BitVec 8))
    (b : FnMachBlock) : Bool :=
  match relocsStrictlySorted relocs with
  | true =>
      checkFnMachBytesCursor (advanceRelocs (b.startOff - 4) relocs)
        b.startOff bs (b.insts ++ b.term.toList)
  | false =>
      checkFnMachBytes relocs b.startOff bs (b.insts ++ b.term.toList)

theorem checkFnMachBlockBytes_eq (relocs : List RelocSite) (bs : List (BitVec 8))
    (b : FnMachBlock) :
    checkFnMachBlockBytes relocs bs b =
      checkFnMachBytes relocs b.startOff bs (b.insts ++ b.term.toList) := by
  unfold checkFnMachBlockBytes
  cases hsorted : relocsStrictlySorted relocs with
  | true =>
      exact checkFnMachBytesCursor_eq relocs (advanceRelocs (b.startOff - 4) relocs)
        b.startOff bs (b.insts ++ b.term.toList)
        ((RelocCursorInv.of_sorted hsorted).advance (Nat.zero_le _))
  | false => rfl

theorem checkFnMachInst_of_word {atom : CodeAtom} {pre post : List (BitVec 8)}
    {b0 b1 b2 b3 : BitVec 8} {mi : FnMachInst}
    (hbytes : atom.bytes = pre ++ b0 :: b1 :: b2 :: b3 :: post)
    (hchk : checkFnMachInstWord atom.relocs pre.length (word32Of4Bytes b0 b1 b2 b3) mi = true) :
    checkFnMachInst atom pre.length mi true = true := by
  have hlen : pre.length + 4 ≤ atom.bytes.length := by
    rw [hbytes]; simp only [List.length_append, List.length_cons]; omega
  have hw : word32OfBytesLE atom.bytes pre.length = word32Of4Bytes b0 b1 b2 b3 := by
    rw [hbytes]; exact word32OfBytesLE_append_cons4 pre b0 b1 b2 b3 post
  unfold checkFnMachInstWord at hchk
  by_cases hmod : decide (pre.length % 4 = 0) = true
  · simp only [hmod, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    have hbase : (decide (pre.length % 4 = 0) && decide (pre.length + mi.byteSize ≤ atom.bytes.length)) = true := by
      rcases mi with ⟨inst, rel⟩
      cases rel with
      | adrpAdd _ _ _ _ | gotPair _ _ _ | stackProbeLoop _ _ _ => simp at hchk
      | none | call26 _ _ _ _ _ _ _ _ | call26Sret _ _ _ _ _ _ _ _ | jump26 _ _ _ _ _ | jump26Sret _ _ _ _ _
      | adrpPage _ _ _ _ | addLo12 _ _ _ _ _ | adrGotPage _ _ _ | ld64GotLo12 _ _ _ _
      | ldstLo12 _ _ _ _ | blr _ _ _ _ _ _ | tailBr _ _ | adrAnchor _ | jumpTable _ | selfCall _ _ _ _ _ _ _ | selfTailCall _ _ _ _ =>
        simp [FnMachInst.byteSize, hmod, hlen]
    unfold checkFnMachInst
    dsimp only
    rw [hbase]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases mi with ⟨inst, rel⟩
    cases rel with
    | adrpAdd _ _ _ _ | gotPair _ _ _ | stackProbeLoop _ _ _ => simp at hchk
    | none | blr _ _ _ _ _ _ | tailBr _ _ => simpa [hw] using hchk
    | adrAnchor _ | jumpTable _ | selfCall _ _ _ _ _ _ _ | selfTailCall _ _ _ _ => rw [hw]; exact hchk
    | call26 _ _ _ _ _ _ _ _ | call26Sret _ _ _ _ _ _ _ _ | jump26 _ _ _ _ _ | jump26Sret _ _ _ _ _ =>
      cases hr : relocSiteAt atom.relocs pre.length with
      | none => simp [hr] at hchk
      | some r =>
        simp only [hr, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk ⊢
        simpa [hw] using hchk
    | adrpPage _ _ _ _ | addLo12 _ _ _ _ _ | adrGotPage _ _ _ | ld64GotLo12 _ _ _ _ =>
      cases hr : relocSiteAt atom.relocs pre.length with
      | none => simp [hr] at hchk
      | some r =>
        simpa [hr, hw] using hchk
    | ldstLo12 _ _ _ kind =>
      cases hk : isLdstLo12Kind kind with
      | false => simp [hk] at hchk
      | true =>
        cases hsc : AtomSep.lo12RelocScale? kind with
        | none => simp [hk, hsc] at hchk
        | some scale =>
          cases hr : relocSiteAt atom.relocs pre.length with
          | none => simp [hk, hsc, hr] at hchk
          | some r =>
            simpa [hk, hsc, hr, hw] using hchk
  · have hf : decide (pre.length % 4 = 0) = false := Bool.eq_false_iff.mpr hmod
    simp [hf] at hchk

theorem checkFnMachInst_of_words2 {atom : CodeAtom} {pre post : List (BitVec 8)}
    {b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8} {mi : FnMachInst}
    (hbytes : atom.bytes = pre ++ b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: post)
    (hchk : checkFnMachInstWords2 atom.relocs pre.length
      (word32Of4Bytes b0 b1 b2 b3) (word32Of4Bytes b4 b5 b6 b7) mi = true) :
    checkFnMachInst atom pre.length mi true = true := by
  have hlen : pre.length + 8 ≤ atom.bytes.length := by
    rw [hbytes]; simp only [List.length_append, List.length_cons]; omega
  have hw0 : word32OfBytesLE atom.bytes pre.length = word32Of4Bytes b0 b1 b2 b3 := by
    rw [hbytes]; exact word32OfBytesLE_append_cons4 pre b0 b1 b2 b3 (b4 :: b5 :: b6 :: b7 :: post)
  have hw1 : word32OfBytesLE atom.bytes (pre.length + 4) = word32Of4Bytes b4 b5 b6 b7 := by
    let pre' := pre ++ [b0, b1, b2, b3]
    have hlen' : pre'.length = pre.length + 4 := by simp [pre']
    have hbytes' : atom.bytes = pre' ++ b4 :: b5 :: b6 :: b7 :: post := by
      simpa [pre', List.append_assoc] using hbytes
    rw [← hlen', hbytes']
    exact word32OfBytesLE_append_cons4 pre' b4 b5 b6 b7 post
  have hadrp : relaxableAdrpAddAt atom pre.length =
      relaxableAdrpAddWords atom.relocs pre.length
        (word32Of4Bytes b0 b1 b2 b3) (word32Of4Bytes b4 b5 b6 b7) := by
    unfold relaxableAdrpAddAt relaxableAdrpAddWords
    rw [hw0, hw1]
  have hgot : relaxableGotPairAt atom pre.length =
      relaxableGotPairWords atom.relocs pre.length
        (word32Of4Bytes b0 b1 b2 b3) (word32Of4Bytes b4 b5 b6 b7) := by
    unfold relaxableGotPairAt relaxableGotPairWords
    rw [hw0, hw1]
  unfold checkFnMachInstWords2 at hchk
  by_cases hmod : decide (pre.length % 4 = 0) = true
  · simp only [hmod, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    rcases mi with ⟨inst, rel⟩
    cases rel with
    | none | call26 _ _ _ _ _ _ _ _ | call26Sret _ _ _ _ _ _ _ _ | jump26 _ _ _ _ _ | jump26Sret _ _ _ _ _
    | adrpPage _ _ _ _ | addLo12 _ _ _ _ _ | adrGotPage _ _ _ | ld64GotLo12 _ _ _ _
    | ldstLo12 _ _ _ _ | blr _ _ _ _ _ _ | tailBr _ _ | adrAnchor _ | jumpTable _ | selfCall _ _ _ _ _ _ _ | selfTailCall _ _ _ _ | stackProbeLoop _ _ _ => simp at hchk
    | adrpAdd symId target addend rd =>
      have hbase :
          (decide (pre.length % 4 = 0) &&
            decide (pre.length + FnMachInst.byteSize { inst := inst, reloc := .adrpAdd symId target addend rd } ≤ atom.bytes.length)) = true := by
        simp [FnMachInst.byteSize, hmod, hlen]
      unfold checkFnMachInst
      dsimp only
      rw [hbase]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hadrp]
      exact hchk
    | gotPair symId target rd =>
      have hbase :
          (decide (pre.length % 4 = 0) &&
            decide (pre.length + FnMachInst.byteSize { inst := inst, reloc := .gotPair symId target rd } ≤ atom.bytes.length)) = true := by
        simp [FnMachInst.byteSize, hmod, hlen]
      unfold checkFnMachInst
      dsimp only
      rw [hbase]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hgot]
      exact hchk
  · have hf : decide (pre.length % 4 = 0) = false := Bool.eq_false_iff.mpr hmod
    simp [hf] at hchk

theorem checkFnMachInst_of_words4 {atom : CodeAtom} {pre post : List (BitVec 8)}
    {b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8} {mi : FnMachInst}
    (hbytes : atom.bytes =
      pre ++ b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
      b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: post)
    (hchk : checkFnMachInstWords4 atom.relocs pre.length
      (word32Of4Bytes b0 b1 b2 b3) (word32Of4Bytes b4 b5 b6 b7)
      (word32Of4Bytes b8 b9 b10 b11) (word32Of4Bytes b12 b13 b14 b15) mi = true) :
    checkFnMachInst atom pre.length mi true = true := by
  have hlen : pre.length + 16 ≤ atom.bytes.length := by
    rw [hbytes]; simp only [List.length_append, List.length_cons]; omega
  have hw0 : word32OfBytesLE atom.bytes pre.length = word32Of4Bytes b0 b1 b2 b3 := by
    rw [hbytes]
    exact word32OfBytesLE_append_cons4 pre b0 b1 b2 b3
      (b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: post)
  have hw1 : word32OfBytesLE atom.bytes (pre.length + 4) = word32Of4Bytes b4 b5 b6 b7 := by
    let pre' := pre ++ [b0, b1, b2, b3]
    have hlen' : pre'.length = pre.length + 4 := by simp [pre']
    have hbytes' : atom.bytes =
        pre' ++ b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: post := by
      simpa [pre', List.append_assoc] using hbytes
    rw [← hlen', hbytes']
    exact word32OfBytesLE_append_cons4 pre' b4 b5 b6 b7
      (b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: post)
  have hw2 : word32OfBytesLE atom.bytes (pre.length + 8) = word32Of4Bytes b8 b9 b10 b11 := by
    let pre' := pre ++ [b0, b1, b2, b3, b4, b5, b6, b7]
    have hlen' : pre'.length = pre.length + 8 := by simp [pre']
    have hbytes' : atom.bytes =
        pre' ++ b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: post := by
      simpa [pre', List.append_assoc] using hbytes
    rw [← hlen', hbytes']
    exact word32OfBytesLE_append_cons4 pre' b8 b9 b10 b11 (b12 :: b13 :: b14 :: b15 :: post)
  have hw3 : word32OfBytesLE atom.bytes (pre.length + 12) = word32Of4Bytes b12 b13 b14 b15 := by
    let pre' := pre ++ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11]
    have hlen' : pre'.length = pre.length + 12 := by simp [pre']
    have hbytes' : atom.bytes = pre' ++ b12 :: b13 :: b14 :: b15 :: post := by
      simpa [pre', List.append_assoc] using hbytes
    rw [← hlen', hbytes']
    exact word32OfBytesLE_append_cons4 pre' b12 b13 b14 b15 post
  unfold checkFnMachInstWords4 at hchk
  by_cases hmod : decide (pre.length % 4 = 0) = true
  · simp only [hmod, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    rcases mi with ⟨inst, rel⟩
    cases rel with
    | none | call26 _ _ _ _ _ _ _ _ | call26Sret _ _ _ _ _ _ _ _ | jump26 _ _ _ _ _ | jump26Sret _ _ _ _ _
    | adrpAdd _ _ _ _ | adrpPage _ _ _ _ | addLo12 _ _ _ _ _
    | gotPair _ _ _ | adrGotPage _ _ _ | ld64GotLo12 _ _ _ _
    | ldstLo12 _ _ _ _ | blr _ _ _ _ _ _ | tailBr _ _ | adrAnchor _ | jumpTable _ | selfCall _ _ _ _ _ _ _ | selfTailCall _ _ _ _ => simp at hchk
    | stackProbeLoop limReg stepPages strBeforeCmp =>
      have hbase :
          (decide (pre.length % 4 = 0) &&
            decide (pre.length + FnMachInst.byteSize
              { inst := inst, reloc := .stackProbeLoop limReg stepPages strBeforeCmp } ≤ atom.bytes.length)) = true := by
        simp [FnMachInst.byteSize, hmod, hlen]
      unfold checkFnMachInst
      dsimp only
      rw [hbase]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hw0, hw1, hw2, hw3]
      exact hchk
  · have hf : decide (pre.length % 4 = 0) = false := Bool.eq_false_iff.mpr hmod
    simp [hf] at hchk

theorem checkFnMachInsts_append {atom : CodeAtom} {allowGot : Bool} :
    ∀ (off : Nat) (xs ys : List FnMachInst),
      checkFnMachInsts atom off (xs ++ ys) allowGot =
        (checkFnMachInsts atom off xs allowGot &&
         checkFnMachInsts atom (off + fnMachInstsByteLen xs) ys allowGot)
  | off, [], ys => by simp [checkFnMachInsts, fnMachInstsByteLen]
  | off, mi :: rest, ys => by
      simp only [List.cons_append, checkFnMachInsts, fnMachInstsByteLen, Bool.and_assoc]
      rw [checkFnMachInsts_append (off + mi.byteSize) rest ys]
      have hoff : off + mi.byteSize + fnMachInstsByteLen rest = off + (mi.byteSize + fnMachInstsByteLen rest) := by
        omega
      rw [hoff]

theorem checkFnMachBytes_sound {atom : CodeAtom} :
    ∀ (pre bs post : List (BitVec 8)) (insts : List FnMachInst),
      atom.bytes = pre ++ bs ++ post →
      checkFnMachBytes atom.relocs pre.length bs insts = true →
      checkFnMachInsts atom pre.length insts true = true
  | _, [], _, [], _, _ => rfl
  | _, _ :: _, _, [], _, hchk => by simp [checkFnMachBytes] at hchk
  | pre, bs, post, mi :: miRest, hbytes, hchk => by
      rcases mi with ⟨inst, rel⟩
      cases rel with
      | adrpAdd symId target addend rd | gotPair symId target rd =>
          match bs with
          | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: bsRest =>
              unfold checkFnMachBytes at hchk
              dsimp only at hchk
              have ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp hchk
              unfold checkFnMachInsts
              refine Bool.and_eq_true _ _ |>.mpr ⟨?_, ?_⟩
              · exact checkFnMachInst_of_words2 (by simpa [List.append_assoc] using hbytes) h1
              · let pre' := pre ++ [b0, b1, b2, b3, b4, b5, b6, b7]
                have hlen' : pre'.length = pre.length + 8 := by simp [pre']
                have hbytes' : atom.bytes = pre' ++ bsRest ++ post := by
                  simpa [pre', List.append_assoc] using hbytes
                dsimp only [FnMachInst.byteSize]
                rw [← hlen']
                exact checkFnMachBytes_sound pre' bsRest post miRest hbytes' (by rwa [hlen'])
          | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
          | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] =>
              simp [checkFnMachBytes] at hchk
      | stackProbeLoop limReg stepPages strBeforeCmp =>
          match bs with
          | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
            b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: bsRest =>
              unfold checkFnMachBytes at hchk
              dsimp only at hchk
              have ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp hchk
              unfold checkFnMachInsts
              refine Bool.and_eq_true _ _ |>.mpr ⟨?_, ?_⟩
              · exact checkFnMachInst_of_words4 (by simpa [List.append_assoc] using hbytes) h1
              · let pre' := pre ++ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]
                have hlen' : pre'.length = pre.length + 16 := by simp [pre']
                have hbytes' : atom.bytes = pre' ++ bsRest ++ post := by
                  simpa [pre', List.append_assoc] using hbytes
                dsimp only [FnMachInst.byteSize]
                rw [← hlen']
                exact checkFnMachBytes_sound pre' bsRest post miRest hbytes' (by rwa [hlen'])
          | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
          | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _]
          | [_, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _]
          | [_, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _]
          | [_, _, _, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _, _, _]
          | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _] =>
              simp [checkFnMachBytes] at hchk
      | none | call26 _ _ _ _ _ _ _ _ | call26Sret _ _ _ _ _ _ _ _ | jump26 _ _ _ _ _ | jump26Sret _ _ _ _ _
      | adrpPage _ _ _ _ | addLo12 _ _ _ _ _ | adrGotPage _ _ _ | ld64GotLo12 _ _ _ _
      | ldstLo12 _ _ _ _ | blr _ _ _ _ _ _ | tailBr _ _ | adrAnchor _ | jumpTable _ | selfCall _ _ _ _ _ _ _ | selfTailCall _ _ _ _ =>
          match bs with
          | b0 :: b1 :: b2 :: b3 :: bsRest =>
              unfold checkFnMachBytes at hchk
              dsimp only at hchk
              have ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp hchk
              unfold checkFnMachInsts
              refine Bool.and_eq_true _ _ |>.mpr ⟨?_, ?_⟩
              · exact checkFnMachInst_of_word (by simpa [List.append_assoc] using hbytes) h1
              · let pre' := pre ++ [b0, b1, b2, b3]
                have hlen' : pre'.length = pre.length + 4 := by simp [pre']
                have hbytes' : atom.bytes = pre' ++ bsRest ++ post := by
                  simpa [pre', List.append_assoc] using hbytes
                dsimp only [FnMachInst.byteSize]
                rw [← hlen']
                exact checkFnMachBytes_sound pre' bsRest post miRest hbytes' (by rwa [hlen'])
          | [] | [_] | [_, _] | [_, _, _] =>
              simp [checkFnMachBytes] at hchk

theorem checkFnMachBlock_of_bytes {atom : CodeAtom} {pre bs post : List (BitVec 8)} {b : FnMachBlock}
    (hbytes : atom.bytes = pre ++ bs ++ post)
    (hoff : b.startOff = pre.length)
    (hchk : checkFnMachBlockBytes atom.relocs bs b = true) :
    checkFnMachBlock atom b true = true := by
  rw [checkFnMachBlockBytes_eq] at hchk
  rw [hoff] at hchk
  have hall := checkFnMachBytes_sound pre bs post (b.insts ++ b.term.toList) hbytes hchk
  rw [checkFnMachInsts_append] at hall
  have ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp hall
  unfold checkFnMachBlock
  rw [hoff]
  refine Bool.and_eq_true _ _ |>.mpr ⟨h1, ?_⟩
  cases ht : b.term with
  | none => rfl
  | some t =>
      simp only [ht, Option.toList_some, checkFnMachInsts, Bool.and_true] at h2
      exact h2

theorem checkFnMachBlocks_of_gapped {atom : CodeAtom}
    (pre : List (BitVec 8))
    (chunks : List (List (BitVec 8) × List (BitVec 8)))
    (tail : List (BitVec 8)) (blocks : List FnMachBlock)
    (hbytes : atom.bytes = pre ++ (chunks.flatMap fun p => p.1 ++ p.2) ++ tail)
    (hoffs : chunksMatchStartOffs pre.length chunks blocks = true)
    (hfor : ListForall2 (fun p b => checkFnMachBlockBytes atom.relocs p.2 b = true) chunks blocks) :
    checkFnMachBlocks atom blocks true = true := by
  induction hfor generalizing pre with
  | nil => rfl
  | @cons p b chs blks hblk hrest ih =>
      rcases p with ⟨gap, bs⟩
      unfold chunksMatchStartOffs at hoffs
      have ⟨hboff, hoffs'⟩ := Bool.and_eq_true _ _ |>.mp hoffs
      have hboff_eq : b.startOff = (pre ++ gap).length := by
        rw [List.length_append]; exact beq_iff_eq.mp hboff
      have hbytes1 : atom.bytes = (pre ++ gap) ++ bs ++ ((chs.flatMap fun p => p.1 ++ p.2) ++ tail) := by
        rw [List.flatMap_cons] at hbytes
        simp only [List.append_assoc] at hbytes ⊢
        exact hbytes
      have hb_ok := checkFnMachBlock_of_bytes hbytes1 hboff_eq hblk
      unfold checkFnMachBlocks
      refine Bool.and_eq_true _ _ |>.mpr ⟨hb_ok, ?_⟩
      let pre' := pre ++ gap ++ bs
      have hlen' : pre'.length = pre.length + gap.length + bs.length := by
        simp only [pre', List.length_append, Nat.add_assoc]
      have hbytes' : atom.bytes = pre' ++ (chs.flatMap fun p => p.1 ++ p.2) ++ tail := by
        rw [List.flatMap_cons] at hbytes
        simp only [pre', List.append_assoc] at hbytes ⊢
        exact hbytes
      exact ih pre' hbytes' (by rw [hlen']; exact hoffs')

/-! ## 3. Per-Block `liftFnBlockFast` & `List.Forall₂` Composer -/

/-- Find the `BlockId` in a compact `offs : List Nat` whose entry equals `targetOff`.
    Uses 1-step `List.rec` (no `List.brecOn`) and primitive `Nat.beq`. -/
@[expose] def findBlockIdxByOffAux (targetOff : Nat) : Nat → List Nat → Option Nat
  | _, [] => none
  | idx, o :: rest =>
      match Nat.beq o targetOff with
      | true => some idx
      | false => findBlockIdxByOffAux targetOff (idx + 1) rest

@[expose] def findBlockIdxByOff (offs : List Nat) (targetOff : Nat) : Option Nat :=
  findBlockIdxByOffAux targetOff 0 offs

private theorem findBlockIdxByOffAux_map_helper (a b : Nat) :
    (a == b) = Nat.beq a b := by
  cases h : Nat.beq a b
  · exact beq_false_of_ne (fun he => by rw [he, Nat.beq_refl] at h; cases h)
  · exact beq_iff_eq.mpr (Nat.eq_of_beq_eq_true h)

theorem findBlockIdxByOffAux_map (targetOff : Nat) :
    ∀ (idx : Nat) (bs : List FnMachBlock),
      findBlockIdxByOffAux targetOff idx (bs.map (·.startOff)) = findFnBlockByOffAux targetOff idx bs
  | _, [] => rfl
  | idx, b :: rest => by
      simp only [List.map_cons, findBlockIdxByOffAux, findFnBlockByOffAux, findBlockIdxByOffAux_map_helper]
      cases Nat.beq b.startOff targetOff
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact findBlockIdxByOffAux_map targetOff (idx + 1) rest
      · simp only [↓reduceIte]

theorem findBlockIdxByOff_map (m : FnMachCFG) (targetOff : Nat) :
    findBlockIdxByOff (m.blocks.map (·.startOff)) targetOff = m.findBlockByOff targetOff :=
  findBlockIdxByOffAux_map targetOff 0 m.blocks

@[expose] def listGetJoinFast {α : Type} : List (Option α) → Nat → Option α
  | [], _ => none
  | x :: _, 0 => x
  | _ :: xs, n + 1 => listGetJoinFast xs n

@[expose] def listSetIfNoneFast {α : Type} (v : α) : List (Option α) → Nat → Option (List (Option α))
  | [], _ => none
  | none :: xs, 0 => some (some v :: xs)
  | some _ :: _, 0 => none
  | x :: xs, n + 1 =>
      match listSetIfNoneFast v xs n with
      | some xs' => some (x :: xs')
      | none => none

private theorem listGetJoinFast_eq {α : Type} : ∀ (xs : List (Option α)) (n : Nat),
    listGetJoinFast xs n = (xs[n]?).join
  | [], _ => rfl
  | none :: _, 0 => rfl
  | some _ :: _, 0 => rfl
  | _ :: xs, n + 1 => listGetJoinFast_eq xs n

private theorem listSetIfNoneFast_eq {α : Type} (v : α) : ∀ (xs : List (Option α)) (n : Nat),
    listSetIfNoneFast v xs n =
      if decide (n < xs.length) && ((xs[n]?).join).isNone then some (xs.set n (some v)) else none
  | [], _ => rfl
  | none :: _, 0 => rfl
  | some _ :: _, 0 => rfl
  | x :: xs, n + 1 => by
      simp only [listSetIfNoneFast, listSetIfNoneFast_eq v xs n,
        List.length_cons, List.getElem?_cons_succ, List.set_cons_succ]
      by_cases h : n < xs.length
      · simp only [h, Nat.add_lt_add_iff_right, decide_true, Bool.true_and,
          List.getElem?_eq_getElem, Option.join_some]
        cases xs[n] <;> rfl
      · simp [h]

/-- Single-traversal check-none-and-set on `RegTree (Option α)` (depth 0..4 unrolled, fallback at depth > 5). -/
@[expose] def rtSetIfNone0 {α : Type} (v : α) : RegTree (Option α) → Nat → Option (RegTree (Option α))
  | .leaf none, _ => some (.leaf (some v))
  | .leaf (some _), _ => none
  | t, idx =>
      match t.getRec (Nat.shiftRight idx 5) with
      | none => some (t.setRec (some v) (Nat.shiftRight idx 5))
      | some _ => none

@[expose] def rtSetIfNone1 {α : Type} (v : α) : RegTree (Option α) → Nat → Option (RegTree (Option α))
  | .leaf none, _ => some (.leaf (some v))
  | .leaf (some _), _ => none
  | .node l r, idx =>
      match Nat.beq (Nat.land idx 16) 0 with
      | true => match rtSetIfNone0 v l idx with | some l' => some (.node l' r) | none => none
      | false => match rtSetIfNone0 v r idx with | some r' => some (.node l r') | none => none

@[expose] def rtSetIfNone2 {α : Type} (v : α) : RegTree (Option α) → Nat → Option (RegTree (Option α))
  | .leaf none, _ => some (.leaf (some v))
  | .leaf (some _), _ => none
  | .node l r, idx =>
      match Nat.beq (Nat.land idx 8) 0 with
      | true => match rtSetIfNone1 v l idx with | some l' => some (.node l' r) | none => none
      | false => match rtSetIfNone1 v r idx with | some r' => some (.node l r') | none => none

@[expose] def rtSetIfNone3 {α : Type} (v : α) : RegTree (Option α) → Nat → Option (RegTree (Option α))
  | .leaf none, _ => some (.leaf (some v))
  | .leaf (some _), _ => none
  | .node l r, idx =>
      match Nat.beq (Nat.land idx 4) 0 with
      | true => match rtSetIfNone2 v l idx with | some l' => some (.node l' r) | none => none
      | false => match rtSetIfNone2 v r idx with | some r' => some (.node l r') | none => none

@[expose] def rtSetIfNone4 {α : Type} (v : α) : RegTree (Option α) → Nat → Option (RegTree (Option α))
  | .leaf none, _ => some (.leaf (some v))
  | .leaf (some _), _ => none
  | .node l r, idx =>
      match Nat.beq (Nat.land idx 2) 0 with
      | true => match rtSetIfNone3 v l idx with | some l' => some (.node l' r) | none => none
      | false => match rtSetIfNone3 v r idx with | some r' => some (.node l r') | none => none

@[expose] def rtSetIfNone5 {α : Type} (v : α) : RegTree (Option α) → Nat → Option (RegTree (Option α))
  | .leaf none, _ => some (.leaf (some v))
  | .leaf (some _), _ => none
  | .node l r, idx =>
      match Nat.beq (Nat.land idx 1) 0 with
      | true => match rtSetIfNone4 v l idx with | some l' => some (.node l' r) | none => none
      | false => match rtSetIfNone4 v r idx with | some r' => some (.node l r') | none => none

private theorem rtSetIfNone0_eq {α : Type} (v : α) (t : RegTree (Option α)) (idx : Nat) :
    rtSetIfNone0 v t idx = match t.get0 idx with | none => some (t.set0 (some v) idx) | some _ => none := by
  cases t with
  | leaf o => cases o <;> rfl
  | node l r => rfl

private theorem rtSetIfNone1_eq {α : Type} (v : α) (t : RegTree (Option α)) (idx : Nat) :
    rtSetIfNone1 v t idx = match t.get1 idx with | none => some (t.set1 (some v) idx) | some _ => none := by
  cases t with
  | leaf o => cases o <;> rfl
  | node l r =>
      unfold rtSetIfNone1 RegTree.get1 RegTree.set1; dsimp only []
      cases Nat.beq (Nat.land idx 16) 0 <;>
      · dsimp only []; rw [rtSetIfNone0_eq]; cases RegTree.get0 _ idx <;> rfl

private theorem rtSetIfNone2_eq {α : Type} (v : α) (t : RegTree (Option α)) (idx : Nat) :
    rtSetIfNone2 v t idx = match t.get2 idx with | none => some (t.set2 (some v) idx) | some _ => none := by
  cases t with
  | leaf o => cases o <;> rfl
  | node l r =>
      unfold rtSetIfNone2 RegTree.get2 RegTree.set2; dsimp only []
      cases Nat.beq (Nat.land idx 8) 0 <;>
      · dsimp only []; rw [rtSetIfNone1_eq]; cases RegTree.get1 _ idx <;> rfl

private theorem rtSetIfNone3_eq {α : Type} (v : α) (t : RegTree (Option α)) (idx : Nat) :
    rtSetIfNone3 v t idx = match t.get3 idx with | none => some (t.set3 (some v) idx) | some _ => none := by
  cases t with
  | leaf o => cases o <;> rfl
  | node l r =>
      unfold rtSetIfNone3 RegTree.get3 RegTree.set3; dsimp only []
      cases Nat.beq (Nat.land idx 4) 0 <;>
      · dsimp only []; rw [rtSetIfNone2_eq]; cases RegTree.get2 _ idx <;> rfl

private theorem rtSetIfNone4_eq {α : Type} (v : α) (t : RegTree (Option α)) (idx : Nat) :
    rtSetIfNone4 v t idx = match t.get4 idx with | none => some (t.set4 (some v) idx) | some _ => none := by
  cases t with
  | leaf o => cases o <;> rfl
  | node l r =>
      unfold rtSetIfNone4 RegTree.get4 RegTree.set4; dsimp only []
      cases Nat.beq (Nat.land idx 2) 0 <;>
      · dsimp only []; rw [rtSetIfNone3_eq]; cases RegTree.get3 _ idx <;> rfl

private theorem rtSetIfNone5_eq {α : Type} (v : α) (t : RegTree (Option α)) (idx : Nat) :
    rtSetIfNone5 v t idx = match t.get idx with | none => some (t.set (some v) idx) | some _ => none := by
  cases t with
  | leaf o => cases o <;> rfl
  | node l r =>
      unfold rtSetIfNone5 RegTree.get RegTree.set; dsimp only []
      cases Nat.beq (Nat.land idx 1) 0 <;>
      · dsimp only []; rw [rtSetIfNone4_eq]; cases RegTree.get4 _ idx <;> rfl

private theorem bv5_beq_31_false_iff (r : BitVec 5) :
    Nat.beq r.toFin.val 31 = false ↔ r.toNat < 31 := by
  have hlt : r.toNat < 32 := r.isLt
  change Nat.beq r.toNat 31 = false ↔ r.toNat < 31
  cases h : Nat.beq r.toNat 31 with
  | true =>
      have heq : r.toNat = 31 := Nat.eq_of_beq_eq_true h
      simp [heq]
  | false =>
      have hne : r.toNat ≠ 31 := Nat.ne_of_beq_eq_false h
      simp; omega

/-- Raw `(gpr, slots)` initializer for `bin.symLocs`: avoids rebuilding `FnLiftState` per entry,
    skips `sv.isSymbolic` on `.savedCallee`, and uses 1-level `match loc`. -/
@[expose] def initSymLocsRaw : List (Loc × SymVal) →
    RegTree (Option SymVal) → List (Option SymVal) →
    Option (RegTree (Option SymVal) × List (Option SymVal))
  | [], gpr, slots => some (gpr, slots)
  | (loc, sv) :: rest, gpr, slots =>
      match loc with
      | .slot id =>
          match sv with
          | .savedCallee _ =>
              match listSetIfNoneFast sv slots id with
              | some s' => initSymLocsRaw rest gpr s'
              | none => none
          | _ =>
              match sv.isSymbolic with
              | false => none
              | true =>
                  match listSetIfNoneFast sv slots id with
                  | some s' => initSymLocsRaw rest gpr s'
                  | none => none
      | .gpr r =>
          let i := r.toFin.val
          match Nat.beq i 31 with
          | true => none
          | false =>
              match sv with
              | .savedCallee _ =>
                  match rtSetIfNone5 sv gpr i with
                  | some g' => initSymLocsRaw rest g' slots
                  | none => none
              | _ =>
                  match sv.isSymbolic with
                  | false => none
                  | true =>
                      match rtSetIfNone5 sv gpr i with
                      | some g' => initSymLocsRaw rest g' slots
                      | none => none
      | .vreg _ | .stackArg _ => none

private theorem initSymLocsRaw_eq (spOff : Int) (vreg : RegTree (Option Nat))
    (flags : Option Nat) (nextId : Nat) (revOps : List Op) (dSaved : BitVec 8)
    (exclMon : Option (Nat × MemWidth)) :
    ∀ (xs : List (Loc × SymVal)) (gpr : RegTree (Option SymVal)) (slots : List (Option SymVal)),
      (match initSymLocsRaw xs gpr slots with
       | some (g', s') => some ({ spOff, gpr := g', vreg, slots := s', flags, nextId, revOps, dSaved, exclMon } : FnLiftState)
       | none => none) =
      initFnSymLocs xs { spOff, gpr, vreg, slots, flags, nextId, revOps, dSaved, exclMon }
  | [], _, _ => rfl
  | (loc, sv) :: rest, gpr, slots => by
      cases loc with
      | slot id =>
          simp only [initSymLocsRaw, initFnSymLocs, FnLiftState.getLoc, FnLiftState.setLoc, listSetIfNoneFast_eq]
          cases sv with
          | savedCallee c =>
              dsimp only [SymVal.isSymbolic]
              by_cases hlt : id < slots.length
              · simp only [hlt, decide_true, Bool.true_and, List.getElem?_eq_getElem, Option.join_some]
                cases slots[id] with
                | some _ => rfl
                | none =>
                    simp only [Option.isNone_none, ↓reduceIte]
                    exact initSymLocsRaw_eq spOff vreg flags nextId revOps dSaved exclMon rest gpr (slots.set id (some (.savedCallee c)))
              · simp [hlt]
          | ssa _ _ | codeTarget _ _ _ => simp [SymVal.isSymbolic]
          | savedD _ | entrySp _ | symPage _ _ _ | gotPage _ _ | codeAnchor _ =>
              dsimp only [SymVal.isSymbolic]
              by_cases hlt : id < slots.length
              · simp only [hlt, decide_true, Bool.true_and, List.getElem?_eq_getElem, Option.join_some]
                cases slots[id] with
                | some _ => rfl
                | none =>
                    simp only [Option.isNone_none, ↓reduceIte]
                    exact initSymLocsRaw_eq spOff vreg flags nextId revOps dSaved exclMon rest gpr (slots.set id (some _))
              · simp [hlt]
      | gpr r =>
          have hto : r.toFin.val = r.toNat := rfl
          simp only [initSymLocsRaw, initFnSymLocs, FnLiftState.getLoc, FnLiftState.setLoc, hto]
          cases h31 : Nat.beq r.toNat 31 with
          | true =>
              have hge : ¬(r.toNat < 31) := fun hlt => by
                have := (bv5_beq_31_false_iff r).mpr hlt; rw [hto] at this; rw [this] at h31; cases h31
              cases sv <;> simp [SymVal.isSymbolic, hge]
          | false =>
              have hlt : r.toNat < 31 := (bv5_beq_31_false_iff r).mp (by rwa [hto])
              cases sv with
              | ssa _ _ | codeTarget _ _ _ => simp [SymVal.isSymbolic]
              | savedCallee _ | savedD _ | entrySp _ | symPage _ _ _ | gotPage _ _ | codeAnchor _ =>
                  simp only [SymVal.isSymbolic, decide_eq_true hlt, ↓reduceIte, Bool.true_and, rtSetIfNone5_eq]
                  cases gpr.get r.toNat with
                  | some _ => rfl
                  | none =>
                      exact initSymLocsRaw_eq spOff vreg flags nextId revOps dSaved exclMon rest (gpr.set (some _) r.toNat) slots
      | vreg vr =>
          simp only [initSymLocsRaw, initFnSymLocs, FnLiftState.getLoc, FnLiftState.setLoc]
          cases sv with
          | ssa _ _ | codeTarget _ _ _ => simp [SymVal.isSymbolic]
          | savedCallee _ | savedD _ | entrySp _ | symPage _ _ _ | gotPage _ _ | codeAnchor _ =>
              have hv : vreg.get vr.toNat = none ∨ ∃ x, vreg.get vr.toNat = some x := by
                cases vreg.get vr.toNat <;> simp
              rcases hv with h | ⟨x, h⟩ <;> simp [SymVal.isSymbolic, h]
      | stackArg _ =>
          simp only [initSymLocsRaw, initFnSymLocs, FnLiftState.getLoc, FnLiftState.setLoc]
          cases sv <;> simp [SymVal.isSymbolic]

/-- Raw `(gpr, vreg, slots, sa)` fused initializer for `bin.ssaLocs` + `blockStackArgs`. -/
@[expose] def initSsaAndStackRaw : Nat → List (Loc × Ty) →
    RegTree (Option SymVal) → RegTree (Option Nat) → List (Option SymVal) → List (Option Nat) →
    Option (RegTree (Option SymVal) × RegTree (Option Nat) × List (Option SymVal) × List (Option Nat) × List Ty × Nat)
  | id, [], gpr, vreg, slots, sa => some (gpr, vreg, slots, sa, [], id)
  | id, (loc, ty) :: rest, gpr, vreg, slots, sa =>
      match loc with
      | .gpr r =>
          match ty with
          | .i64 | .i32 =>
              let i := r.toFin.val
              match Nat.beq i 31 with
              | true => none
              | false =>
                  match rtSetIfNone5 (.ssa id ty) gpr i with
                  | none => none
                  | some g' =>
                      match initSsaAndStackRaw (id + 1) rest g' vreg slots sa with
                      | some (g'', v'', s'', sa'', tys, n) => some (g'', v'', s'', sa'', ty :: tys, n)
                      | none => none
          | .v128 | .flags => none
      | .slot sid =>
          match ty with
          | .i64 | .i32 =>
              match listSetIfNoneFast (.ssa id ty) slots sid with
              | none => none
              | some s' =>
                  match initSsaAndStackRaw (id + 1) rest gpr vreg s' sa with
                  | some (g'', v'', s'', sa'', tys, n) => some (g'', v'', s'', sa'', ty :: tys, n)
                  | none => none
          | .v128 | .flags => none
      | .vreg vr =>
          match ty with
          | .v128 =>
              match rtSetIfNone5 id vreg vr.toFin.val with
              | none => none
              | some v' =>
                  match initSsaAndStackRaw (id + 1) rest gpr v' slots sa with
                  | some (g'', v'', s'', sa'', tys, n) => some (g'', v'', s'', sa'', .v128 :: tys, n)
                  | none => none
          | .i64 | .i32 | .flags => none
      | .stackArg idx =>
          match ty with
          | .i64 =>
              match listSetIfNoneFast id sa idx with
              | none => none
              | some sa' =>
                  match initSsaAndStackRaw (id + 1) rest gpr vreg slots sa' with
                  | some (g'', v'', s'', sa'', tys, n) => some (g'', v'', s'', sa'', .i64 :: tys, n)
                  | none => none
          | .i32 | .v128 | .flags => none

private theorem initSsaAndStackRaw_eq (spOff : Int) (flags : Option Nat) (nextId : Nat)
    (revOps : List Op) (dSaved : BitVec 8) (exclMon : Option (Nat × MemWidth)) :
    ∀ (id : Nat) (xs : List (Loc × Ty))
      (gpr : RegTree (Option SymVal)) (vreg : RegTree (Option Nat))
      (slots : List (Option SymVal)) (sa : List (Option Nat)),
      (match initSsaAndStackRaw id xs gpr vreg slots sa with
       | some (g', v', s', sa', tys, n) =>
           some (({ spOff, gpr := g', vreg := v', slots := s', flags, nextId, revOps, dSaved, exclMon } : FnLiftState), sa', tys, n)
       | none => none) =
      match blockStackArgsAux xs id sa, initFnSsaLocs id xs { spOff, gpr, vreg, slots, flags, nextId, revOps, dSaved, exclMon } with
      | some sa', some st' => some (st', sa', xs.map Prod.snd, id + xs.length)
      | _, _ => none
  | id, [], gpr, vreg, slots, sa => by simp [initSsaAndStackRaw, blockStackArgsAux, initFnSsaLocs]
  | id, (loc, ty) :: rest, gpr, vreg, slots, sa => by
      cases loc with
      | stackArg idx =>
          cases ty with
          | i64 =>
              simp only [initSsaAndStackRaw, blockStackArgsAux, initFnSsaLocs, listSetIfNoneFast_eq]
              by_cases hlt : idx < sa.length
              · simp only [hlt, decide_true, Bool.true_and, List.getElem?_eq_getElem, Option.join_some]
                cases sa[idx] with
                | some _ => rfl
                | none =>
                    simp only [Option.isNone_none, ↓reduceIte]
                    have ih := initSsaAndStackRaw_eq spOff flags nextId revOps dSaved exclMon (id + 1) rest gpr vreg slots (sa.set idx (some id))
                    cases hr : initSsaAndStackRaw (id + 1) rest gpr vreg slots (sa.set idx (some id)) with
                    | none =>
                        rw [hr] at ih; dsimp only [] at ih
                        cases hb : blockStackArgsAux rest (id + 1) (sa.set idx (some id)) <;>
                        cases hs : initFnSsaLocs (id + 1) rest _ <;> simp [hb, hs] at ih ⊢
                    | some p =>
                        rcases p with ⟨g'', v'', s'', sa'', tys, n⟩
                        rw [hr] at ih; dsimp only [] at ih
                        cases hb : blockStackArgsAux rest (id + 1) (sa.set idx (some id)) <;>
                        cases hs : initFnSsaLocs (id + 1) rest _ <;> simp [hb, hs] at ih ⊢
                        rcases ih with ⟨rfl, rfl, rfl, hn⟩
                        exact ⟨rfl, rfl, rfl, by omega⟩
              · simp [hlt]
          | i32 | v128 | flags => rfl
      | gpr r =>
          have hto : r.toFin.val = r.toNat := rfl
          cases ty with
          | i64 | i32 =>
              simp only [initSsaAndStackRaw, blockStackArgsAux, initFnSsaLocs, FnLiftState.getLoc, FnLiftState.setLoc, hto]
              cases h31 : Nat.beq r.toNat 31 with
              | true =>
                  have hge : ¬(r.toNat < 31) := fun hlt => by
                    have := (bv5_beq_31_false_iff r).mpr hlt; rw [hto] at this; rw [this] at h31; cases h31
                  simp only [decide_eq_false hge, Bool.false_eq_true, ↓reduceIte, Option.isNone_none, Bool.and_true]
                  cases blockStackArgsAux rest (id + 1) sa <;> rfl
              | false =>
                  have hlt : r.toNat < 31 := (bv5_beq_31_false_iff r).mp (by rwa [hto])
                  simp only [decide_eq_true hlt, ↓reduceIte, Bool.true_and, rtSetIfNone5_eq]
                  cases gpr.get r.toNat with
                  | some _ => cases blockStackArgsAux rest (id + 1) sa <;> rfl
                  | none =>
                      generalize hgv : (gpr.set _ r.toNat) = g1
                      have ih := initSsaAndStackRaw_eq spOff flags nextId revOps dSaved exclMon (id + 1) rest g1 vreg slots sa
                      cases hr : initSsaAndStackRaw (id + 1) rest g1 vreg slots sa with
                      | none =>
                          cases hb : blockStackArgsAux rest (id + 1) sa <;>
                          cases hs : initFnSsaLocs (id + 1) rest _ <;> simp [hr, hb, hs] at ih ⊢
                      | some p =>
                          rcases p with ⟨g'', v'', s'', sa'', tys, n⟩
                          cases hb : blockStackArgsAux rest (id + 1) sa <;>
                          cases hs : initFnSsaLocs (id + 1) rest _ <;> simp [hr, hb, hs] at ih ⊢
                          rcases ih with ⟨rfl, rfl, rfl, hn⟩
                          exact ⟨rfl, rfl, rfl, by omega⟩
          | v128 | flags =>
              simp only [initSsaAndStackRaw, blockStackArgsAux, initFnSsaLocs]
              cases blockStackArgsAux rest (id + 1) sa <;> rfl
      | slot sid =>
          cases ty with
          | i64 | i32 =>
              simp only [initSsaAndStackRaw, blockStackArgsAux, initFnSsaLocs, FnLiftState.getLoc, FnLiftState.setLoc, listSetIfNoneFast_eq]
              by_cases hlt : sid < slots.length
              · simp only [hlt, decide_true, Bool.true_and, List.getElem?_eq_getElem, Option.join_some]
                cases slots[sid] with
                | some _ => cases blockStackArgsAux rest (id + 1) sa <;> rfl
                | none =>
                    simp only [Option.isNone_none, ↓reduceIte]
                    generalize hsv : (slots.set sid _) = s1
                    have ih := initSsaAndStackRaw_eq spOff flags nextId revOps dSaved exclMon (id + 1) rest gpr vreg s1 sa
                    cases hr : initSsaAndStackRaw (id + 1) rest gpr vreg s1 sa with
                    | none =>
                        cases hb : blockStackArgsAux rest (id + 1) sa <;>
                        cases hs : initFnSsaLocs (id + 1) rest _ <;> simp [hr, hb, hs] at ih ⊢
                    | some p =>
                        rcases p with ⟨g'', v'', s'', sa'', tys, n⟩
                        cases hb : blockStackArgsAux rest (id + 1) sa <;>
                        cases hs : initFnSsaLocs (id + 1) rest _ <;> simp [hr, hb, hs] at ih ⊢
                        rcases ih with ⟨rfl, rfl, rfl, hn⟩
                        exact ⟨rfl, rfl, rfl, by omega⟩
              · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte,
                  List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.join_none, Option.isNone_none, Bool.and_true]
                cases blockStackArgsAux rest (id + 1) sa <;> rfl
          | v128 | flags =>
              simp only [initSsaAndStackRaw, blockStackArgsAux, initFnSsaLocs]
              cases blockStackArgsAux rest (id + 1) sa <;> rfl
      | vreg vr =>
          have hto : vr.toFin.val = vr.toNat := rfl
          cases ty with
          | v128 =>
              simp only [initSsaAndStackRaw, blockStackArgsAux, initFnSsaLocs, FnLiftState.getLoc, FnLiftState.setLoc, hto, rtSetIfNone5_eq]
              have hv : vreg.get vr.toNat = none ∨ ∃ x, vreg.get vr.toNat = some x := by
                cases vreg.get vr.toNat <;> simp
              rcases hv with h | ⟨x, h⟩
              · simp only [h, Option.map_none, Option.isNone_none, Bool.and_true, ↓reduceIte]
                have ih := initSsaAndStackRaw_eq spOff flags nextId revOps dSaved exclMon (id + 1) rest gpr (vreg.set (some id) vr.toNat) slots sa
                cases hr : initSsaAndStackRaw (id + 1) rest gpr (vreg.set (some id) vr.toNat) slots sa with
                | none =>
                    rw [hr] at ih; dsimp only [] at ih
                    cases hb : blockStackArgsAux rest (id + 1) sa <;>
                    cases hs : initFnSsaLocs (id + 1) rest _ <;> simp [hb, hs] at ih ⊢
                | some p =>
                    rcases p with ⟨g'', v'', s'', sa'', tys, n⟩
                    rw [hr] at ih; dsimp only [] at ih
                    cases hb : blockStackArgsAux rest (id + 1) sa <;>
                    cases hs : initFnSsaLocs (id + 1) rest _ <;> simp [hb, hs] at ih ⊢
                    rcases ih with ⟨rfl, rfl, rfl, hn⟩
                    exact ⟨rfl, rfl, rfl, by omega⟩
              · simp only [h, Option.map_some, Option.isNone_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                cases blockStackArgsAux rest (id + 1) sa <;> rfl
          | i64 | i32 | flags =>
              simp only [initSsaAndStackRaw, blockStackArgsAux, initFnSsaLocs]
              cases blockStackArgsAux rest (id + 1) sa <;> rfl

@[expose] def checkSpOffFast (frameSize : Nat) : Int → Bool
  | .ofNat 0 => true
  | .ofNat (_ + 1) => false
  | .negSucc k => Nat.ble (k + 1) frameSize && Nat.beq ((k + 1) % 16) 0

private theorem checkSpOffFast_eq (frameSize : Nat) (spOff : Int) :
    checkSpOffFast frameSize spOff =
      (decide (-(Int.ofNat frameSize) ≤ spOff) && decide (spOff ≤ 0) && (spOff % 16 == 0)) := by
  cases spOff with
  | ofNat n =>
      cases n with
      | zero => simp [checkSpOffFast]
      | succ k =>
          simp only [checkSpOffFast, Int.ofNat_eq_natCast]
          have hgt : ¬(((k + 1 : Nat) : Int) ≤ 0) := by omega
          rw [decide_eq_false hgt, Bool.and_false, Bool.false_and]
  | negSucc k =>
      have hneg : Int.negSucc k = -((k + 1 : Nat) : Int) := rfl
      simp only [checkSpOffFast, hneg, Int.ofNat_eq_natCast]
      have hle0 : -((k + 1 : Nat) : Int) ≤ 0 := by omega
      have hge : Nat.ble (k + 1) frameSize = decide (-(frameSize : Int) ≤ -((k + 1 : Nat) : Int)) := by
        rw [nat_ble_eq_decide]
        by_cases h : k + 1 ≤ frameSize
        · have h' : -(frameSize : Int) ≤ -((k + 1 : Nat) : Int) := by omega
          rw [decide_eq_true h, decide_eq_true h']
        · have h' : ¬(-(frameSize : Int) ≤ -((k + 1 : Nat) : Int)) := by omega
          rw [decide_eq_false h, decide_eq_false h']
      have hmod : Nat.beq ((k + 1) % 16) 0 = (-((k + 1 : Nat) : Int) % 16 == 0) := by
        cases hm : Nat.beq ((k + 1) % 16) 0 with
        | true =>
            have h0 : (k + 1) % 16 = 0 := Nat.eq_of_beq_eq_true hm
            have hi0 : -((k + 1 : Nat) : Int) % 16 = 0 := by omega
            exact (beq_iff_eq.mpr hi0).symm
        | false =>
            have hne : (k + 1) % 16 ≠ 0 := Nat.ne_of_beq_eq_false hm
            have hine : -((k + 1 : Nat) : Int) % 16 ≠ 0 := by omega
            exact (beq_false_of_ne hine).symm
      rw [hge, hmod, decide_eq_true hle0, Bool.and_true]

/-- Fused single-pass `initFnBlockState` + `blockStackArgs` using raw `(gpr, vreg, slots, sa)`
    state (constructs `FnLiftState` once, eliminates duplicate `blockStackArgs`, double
    `getLoc`/`setLoc` walks, and `Int` `Decidable` proofs). -/
@[expose] def initFnBlockStateFast (lay : FrameLayout) (bin : FnBlockInHint) :
    Option (FnLiftState × List (Option Nat) × List Ty) :=
  match checkSpOffFast lay.frameSize bin.spOff with
  | false => none
  | true =>
      match (match bin.exclMon with | none => true | some (idx, _) => decide (idx < bin.ssaLocs.length)) with
      | false => none
      | true =>
          match initSymLocsRaw bin.symLocs (RegTree.mk32 none) (List.replicate lay.numSlots none) with
          | none => none
          | some (g1, s1) =>
              match initSsaAndStackRaw 0 bin.ssaLocs g1 (RegTree.mk32 none) s1 (List.replicate lay.numStackArgs none) with
              | none => none
              | some (g2, v2, s2, sa, regTys, n) =>
                  match bin.hasFlags with
                  | true =>
                      some ({ spOff := bin.spOff, gpr := g2, vreg := v2, slots := s2,
                              flags := some n, nextId := n + 1, revOps := [], dSaved := bin.dSaved,
                              exclMon := bin.exclMon },
                            sa, regTys ++ [.flags])
                  | false =>
                      some ({ spOff := bin.spOff, gpr := g2, vreg := v2, slots := s2,
                              flags := none, nextId := n, revOps := [], dSaved := bin.dSaved,
                              exclMon := bin.exclMon },
                            sa, regTys)

private theorem initFnBlockStateFast_eq (lay : FrameLayout) (bin : FnBlockInHint) :
    initFnBlockStateFast lay bin =
      (do let (st0, paramTys) ← initFnBlockState lay bin
          let stackArgs ← blockStackArgs lay bin
          some (st0, stackArgs, paramTys)) := by
  simp only [initFnBlockStateFast, initFnBlockState, blockStackArgs, checkSpOffFast_eq,
    Bind.bind, Option.bind]
  cases (decide (-(Int.ofNat lay.frameSize) ≤ bin.spOff) && decide (bin.spOff ≤ 0) && (bin.spOff % 16 == 0)) with
  | false => rfl
  | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      suffices hmain :
          (match bin.exclMon with | none => true | some (idx, _) => decide (idx < bin.ssaLocs.length)) = true →
          (match initSymLocsRaw bin.symLocs (RegTree.mk32 none) (List.replicate lay.numSlots none) with
          | none => none
          | some (g1, s1) =>
              match initSsaAndStackRaw 0 bin.ssaLocs g1 (RegTree.mk32 none) s1 (List.replicate lay.numStackArgs none) with
              | none => none
              | some (g2, v2, s2, sa, regTys, n) =>
                  match bin.hasFlags with
                  | true =>
                      some ({ spOff := bin.spOff, gpr := g2, vreg := v2, slots := s2,
                              flags := some n, nextId := n + 1, revOps := [], dSaved := bin.dSaved,
                              exclMon := bin.exclMon },
                            sa, regTys ++ [Ty.flags])
                  | false =>
                      some ({ spOff := bin.spOff, gpr := g2, vreg := v2, slots := s2,
                              flags := none, nextId := n, revOps := [], dSaved := bin.dSaved,
                              exclMon := bin.exclMon },
                            sa, regTys)) =
          (Option.bind (blockStackArgsAux bin.ssaLocs 0 (List.replicate lay.numStackArgs none)) fun _ =>
            Option.bind
              (Option.bind (initFnSymLocs bin.symLocs {
                  spOff := bin.spOff, gpr := RegTree.mk32 none, vreg := RegTree.mk32 none,
                  slots := List.replicate lay.numSlots none, flags := none, nextId := 0,
                  revOps := [], dSaved := bin.dSaved, exclMon := bin.exclMon }) fun st1 =>
                Option.bind (initFnSsaLocs 0 bin.ssaLocs st1) fun st2 =>
                  if bin.hasFlags = true then
                    some ({ st2 with flags := some bin.ssaLocs.length, nextId := bin.ssaLocs.length + 1 },
                          bin.ssaLocs.map Prod.snd ++ [Ty.flags])
                  else
                    some ({ st2 with nextId := bin.ssaLocs.length }, bin.ssaLocs.map Prod.snd))
              fun (st0, paramTys) =>
                Option.bind (blockStackArgsAux bin.ssaLocs 0 (List.replicate lay.numStackArgs none)) fun stackArgs =>
                  some (st0, stackArgs, paramTys)) by
        cases hbm : bin.exclMon with
        | none =>
            have hm := hmain (by simp [hbm])
            dsimp only [Option.bind] at hm ⊢
            cases hb : blockStackArgsAux bin.ssaLocs 0 (List.replicate lay.numStackArgs none) <;>
              simpa [hbm, hb] using hm
        | some p =>
            rcases p with ⟨idx, w⟩
            cases hidx : decide (idx < bin.ssaLocs.length) with
            | false =>
                cases blockStackArgsAux bin.ssaLocs 0 (List.replicate lay.numStackArgs none) <;>
                  simp [hidx]
            | true =>
                have hm := hmain (by simp [hbm, hidx])
                dsimp only [Option.bind] at hm ⊢
                cases hb : blockStackArgsAux bin.ssaLocs 0 (List.replicate lay.numStackArgs none) <;>
                  simpa [hbm, hidx, hb] using hm
      intro _
      dsimp only [Option.bind]
      have hsymEq := initSymLocsRaw_eq bin.spOff (RegTree.mk32 none) none 0 [] bin.dSaved bin.exclMon
        bin.symLocs (RegTree.mk32 none) (List.replicate lay.numSlots none)
      rw [← hsymEq]
      cases initSymLocsRaw bin.symLocs (RegTree.mk32 none) (List.replicate lay.numSlots none) with
      | none => cases blockStackArgsAux bin.ssaLocs 0 (List.replicate lay.numStackArgs none) <;> rfl
      | some gs =>
          rcases gs with ⟨g1, s1⟩
          dsimp only []
          have hssaEq := initSsaAndStackRaw_eq bin.spOff none 0 [] bin.dSaved bin.exclMon 0 bin.ssaLocs
            g1 (RegTree.mk32 none) s1 (List.replicate lay.numStackArgs none)
          cases hr : initSsaAndStackRaw 0 bin.ssaLocs g1 (RegTree.mk32 none) s1 (List.replicate lay.numStackArgs none) with
          | none =>
              rw [hr] at hssaEq; dsimp only [] at hssaEq
              cases hb : blockStackArgsAux bin.ssaLocs 0 (List.replicate lay.numStackArgs none) <;>
              cases hs : initFnSsaLocs 0 bin.ssaLocs _ <;> simp [hb, hs] at hssaEq ⊢
          | some p =>
              rcases p with ⟨g2, v2, s2, sa, regTys, n⟩
              rw [hr] at hssaEq; dsimp only [] at hssaEq
              cases hb : blockStackArgsAux bin.ssaLocs 0 (List.replicate lay.numStackArgs none) <;>
              cases hs : initFnSsaLocs 0 bin.ssaLocs _ <;> simp [hb, hs] at hssaEq ⊢
              rcases hssaEq with ⟨hst, hsa, htys, hn⟩
              subst hst hsa htys hn
              cases bin.hasFlags <;> simp

/-- Raw `(gpr, slots)` symbolic location checker: inlines `.savedCallee` matching (skipping
    `FnLiftState.getLoc`, `SymVal.isSymbolic`, and `SymVal.beq` on ~99% of entries). -/
@[expose] def checkSymLocsRaw (gpr : RegTree (Option SymVal)) (slots : List (Option SymVal)) :
    List (Loc × SymVal) → Bool
  | [] => true
  | (loc, sv) :: rest =>
      match loc with
      | .slot id =>
          match listGetJoinFast slots id with
          | none => false
          | some sv' =>
              match sv with
              | .savedCallee c =>
                  match sv' with
                  | .savedCallee c' =>
                      match CalleeReg.beq c' c with
                      | true => checkSymLocsRaw gpr slots rest
                      | false => false
                  | _ => false
              | _ =>
                  match sv.isSymbolic with
                  | true =>
                      match SymVal.beq sv' sv with
                      | true => checkSymLocsRaw gpr slots rest
                      | false => false
                  | false => false
      | .gpr r =>
          let i := r.toFin.val
          match Nat.beq i 31 with
          | true => false
          | false =>
              match gpr.get i with
              | none => false
              | some sv' =>
                  match sv with
                  | .savedCallee c =>
                      match sv' with
                      | .savedCallee c' =>
                          match CalleeReg.beq c' c with
                          | true => checkSymLocsRaw gpr slots rest
                          | false => false
                      | _ => false
                  | _ =>
                      match sv.isSymbolic with
                      | true =>
                          match SymVal.beq sv' sv with
                          | true => checkSymLocsRaw gpr slots rest
                          | false => false
                      | false => false
      | .vreg _ | .stackArg _ => false

private theorem checkSymLocsRaw_eq (st : FnLiftState) : ∀ xs : List (Loc × SymVal),
    checkSymLocsRaw st.gpr st.slots xs = checkSymLocs st xs
  | [] => rfl
  | (loc, sv) :: rest => by
      cases loc with
      | slot id =>
          unfold checkSymLocsRaw checkSymLocs
          dsimp only [FnLiftState.getLoc]
          rw [listGetJoinFast_eq]
          cases (st.slots[id]?).join with
          | none => cases sv.isSymbolic <;> rfl
          | some sv' =>
              cases sv with
              | savedCallee c =>
                  cases sv' with
                  | savedCallee c' =>
                      change (match CalleeReg.beq c' c with | true => checkSymLocsRaw st.gpr st.slots rest | false => false) =
                        (true && CalleeReg.beq c' c && checkSymLocs st rest)
                      cases CalleeReg.beq c' c with
                      | false => rfl
                      | true => simpa using checkSymLocsRaw_eq st rest
                  | ssa _ _ | savedD _ | entrySp _ | symPage _ _ _ | gotPage _ _ | codeAnchor _ | codeTarget _ _ _ => rfl
              | ssa _ _ | codeTarget _ _ _ => rfl
              | savedD _ | entrySp _ | symPage _ _ _ | gotPage _ _ | codeAnchor _ =>
                  dsimp only [SymVal.isSymbolic]
                  change (match SymVal.beq sv' _ with | true => checkSymLocsRaw st.gpr st.slots rest | false => false) =
                    (true && SymVal.beq sv' _ && checkSymLocs st rest)
                  cases SymVal.beq sv' _ with
                  | false => rfl
                  | true => simpa using checkSymLocsRaw_eq st rest
      | gpr r =>
          have hto : r.toFin.val = r.toNat := rfl
          unfold checkSymLocsRaw checkSymLocs
          simp only [FnLiftState.getLoc, hto]
          cases h31 : Nat.beq r.toNat 31 with
          | true =>
              have hge : ¬(r.toNat < 31) := fun hlt => by
                have := (bv5_beq_31_false_iff r).mpr hlt; rw [hto] at this; rw [this] at h31; cases h31
              simp [hge]
          | false =>
              have hlt : r.toNat < 31 := (bv5_beq_31_false_iff r).mp (by rwa [hto])
              simp only [decide_eq_true hlt, ↓reduceIte]
              cases st.gpr.get r.toNat with
              | none => cases sv.isSymbolic <;> rfl
              | some sv' =>
                  cases sv with
                  | savedCallee c =>
                      cases sv' with
                      | savedCallee c' =>
                          change (match CalleeReg.beq c' c with | true => checkSymLocsRaw st.gpr st.slots rest | false => false) =
                            (true && CalleeReg.beq c' c && checkSymLocs st rest)
                          cases CalleeReg.beq c' c with
                          | false => rfl
                          | true => simpa using checkSymLocsRaw_eq st rest
                      | ssa _ _ | savedD _ | entrySp _ | symPage _ _ _ | gotPage _ _ | codeAnchor _ | codeTarget _ _ _ => rfl
                  | ssa _ _ | codeTarget _ _ _ => rfl
                  | savedD _ | entrySp _ | symPage _ _ _ | gotPage _ _ | codeAnchor _ =>
                      dsimp only [SymVal.isSymbolic]
                      change (match SymVal.beq sv' _ with | true => checkSymLocsRaw st.gpr st.slots rest | false => false) =
                        (true && SymVal.beq sv' _ && checkSymLocs st rest)
                      cases SymVal.beq sv' _ with
                      | false => rfl
                      | true => simpa using checkSymLocsRaw_eq st rest
      | vreg vr =>
          unfold checkSymLocsRaw checkSymLocs
          dsimp only [FnLiftState.getLoc]
          cases st.vreg.get vr.toNat with
          | none => cases sv.isSymbolic <;> rfl
          | some id => cases sv <;> rfl
      | stackArg _ =>
          unfold checkSymLocsRaw checkSymLocs
          cases sv.isSymbolic <;> rfl

@[expose] def liftReadLocListFast (lay : FrameLayout) (st : FnLiftState) :
    List (Loc × Ty) → List (Option Nat) → Option (List Nat × FnLiftState)
  | [], _ => some ([], st)
  | (loc, ty) :: rest, sa =>
      match loc with
      | .gpr r =>
          let i := r.toFin.val
          match Nat.beq i 31 with
          | true => none
          | false =>
              match ty with
              | .i64 =>
                  match st.gpr.get i with
                  | some (.ssa id .i64) =>
                      match liftReadLocListFast lay st rest sa with
                      | some (restIds, st2) => some (id :: restIds, st2)
                      | none => none
                  | some sv =>
                      match materialize64 lay st sv with
                      | some (id, st1) =>
                          match liftReadLocListFast lay st1 rest sa with
                          | some (restIds, st2) => some (id :: restIds, st2)
                          | none => none
                      | none => none
                  | none =>
                      let (id, st1) := st.pushOp .undef64
                      match liftReadLocListFast lay st1 rest sa with
                      | some (restIds, st2) => some (id :: restIds, st2)
                      | none => none
              | .i32 =>
                  match st.gpr.get i with
                  | some (.ssa id .i32) =>
                      match liftReadLocListFast lay st rest sa with
                      | some (restIds, st2) => some (id :: restIds, st2)
                      | none => none
                  | some sv =>
                      match materialize32 st sv with
                      | some (id, st1) =>
                          match liftReadLocListFast lay st1 rest sa with
                          | some (restIds, st2) => some (id :: restIds, st2)
                          | none => none
                      | none => none
                  | none => none
              | .v128 =>
                  match st.gpr.get i with
                  | some (.ssa id .v128) =>
                      match liftReadLocListFast lay st rest sa with
                      | some (restIds, st2) => some (id :: restIds, st2)
                      | none => none
                  | _ => none
              | .flags => none
      | .slot sid =>
          match ty with
          | .i64 =>
              match listGetJoinFast st.slots sid with
              | some (.ssa id .i64) =>
                  match liftReadLocListFast lay st rest sa with
                  | some (restIds, st2) => some (id :: restIds, st2)
                  | none => none
              | some (.ssa _ .i32) => none
              | some sv =>
                  match materialize64 lay st sv with
                  | some (id, st1) =>
                      match liftReadLocListFast lay st1 rest sa with
                      | some (restIds, st2) => some (id :: restIds, st2)
                      | none => none
                  | none => none
              | none => none
          | .i32 =>
              match listGetJoinFast st.slots sid with
              | some (.ssa id .i32) =>
                  match liftReadLocListFast lay st rest sa with
                  | some (restIds, st2) => some (id :: restIds, st2)
                  | none => none
              | _ => none
          | .v128 =>
              match listGetJoinFast st.slots sid with
              | some (.ssa id .v128) =>
                  match liftReadLocListFast lay st rest sa with
                  | some (restIds, st2) => some (id :: restIds, st2)
                  | none => none
              | _ => none
          | .flags => none
      | .vreg vr =>
          match ty with
          | .v128 =>
              match st.vreg.get vr.toFin.val with
              | some id =>
                  match liftReadLocListFast lay st rest sa with
                  | some (restIds, st2) => some (id :: restIds, st2)
                  | none => none
              | none =>
                  let (lo, st1) := st.pushOp .undef64
                  let (hi, st2) := st1.pushOp .undef64
                  let (v0, st3) := st2.emit1 .fmovDFrom64 lo
                  let (id, st4) := st3.emit2 .fmovHiDFrom64 v0 hi
                  match liftReadLocListFast lay st4 rest sa with
                  | some (restIds, st5) => some (id :: restIds, st5)
                  | none => none
          | .i64 | .i32 | .flags => none
      | .stackArg idx =>
          match ty with
          | .i64 =>
              match listGetJoinFast sa idx with
              | none => none
              | some id =>
                  match liftReadLocListFast lay st rest sa with
                  | some (restIds, st2) => some (id :: restIds, st2)
                  | none => none
          | .i32 | .v128 | .flags => none

private theorem liftReadLocListFast_eq (lay : FrameLayout) :
    ∀ (st : FnLiftState) (xs : List (Loc × Ty)) (sa : List (Option Nat)),
      liftReadLocListFast lay st xs sa = liftReadLocList lay st xs sa
  | _, [], _ => rfl
  | st, (.stackArg idx, ty) :: rest, sa => by
      cases ty with
      | i64 =>
          simp only [liftReadLocListFast, liftReadLocList, listGetJoinFast_eq, Bind.bind, Option.bind]
          cases (sa[idx]?).join with
          | none => rfl
          | some id =>
              simp only [liftReadLocListFast_eq lay st rest sa]
              cases liftReadLocList lay st rest sa <;> rfl
      | i32 | v128 | flags => rfl
  | st, (.gpr r, ty) :: rest, sa => by
      have hto : r.toFin.val = r.toNat := rfl
      simp only [liftReadLocListFast, liftReadLocList, FnLiftState.getLoc, hto, Bind.bind, Option.bind]
      cases h31 : Nat.beq r.toNat 31 with
      | true =>
          have hge : ¬(r.toNat < 31) := fun hlt => by
            have := (bv5_beq_31_false_iff r).mpr hlt; rw [hto] at this; rw [this] at h31; cases h31
          cases ty <;> simp [hge]
      | false =>
          have hlt : r.toNat < 31 := (bv5_beq_31_false_iff r).mp (by rwa [hto])
          simp only [decide_eq_true hlt, ↓reduceIte]
          cases ty with
          | i64 =>
              cases st.gpr.get r.toNat with
              | none =>
                  simp only [hlt, ↓reduceIte, liftReadLocListFast_eq]
                  cases liftReadLocList lay (st.pushOp .undef64).2 rest sa <;> rfl
              | some sv =>
                  cases sv with
                  | ssa id t =>
                      cases t with
                      | i64 =>
                          simp only [materialize64, liftReadLocListFast_eq]
                          cases liftReadLocList lay st rest sa <;> rfl
                      | i32 | v128 | flags =>
                          dsimp only []
                          cases materialize64 lay st _ with
                          | none => rfl
                          | some p =>
                              rcases p with ⟨id', st1⟩
                              simp only [liftReadLocListFast_eq]; cases liftReadLocList lay st1 rest sa <;> rfl
                  | savedCallee _ | savedD _ | entrySp _ | symPage _ _ _ | gotPage _ _ | codeAnchor _ | codeTarget _ _ _ =>
                      dsimp only []
                      cases materialize64 lay st _ with
                      | none => rfl
                      | some p =>
                          rcases p with ⟨id', st1⟩
                          simp only [liftReadLocListFast_eq]; cases liftReadLocList lay st1 rest sa <;> rfl
          | i32 =>
              cases st.gpr.get r.toNat with
              | none => rfl
              | some sv =>
                  cases sv with
                  | ssa id t =>
                      cases t with
                      | i32 =>
                          simp only [materialize32, liftReadLocListFast_eq]
                          cases liftReadLocList lay st rest sa <;> rfl
                      | i64 | v128 | flags =>
                          dsimp only []
                          cases materialize32 st _ with
                          | none => rfl
                          | some p =>
                              rcases p with ⟨id', st1⟩
                              simp only [liftReadLocListFast_eq]; cases liftReadLocList lay st1 rest sa <;> rfl
                  | savedCallee _ | savedD _ | entrySp _ | symPage _ _ _ | gotPage _ _ | codeAnchor _ | codeTarget _ _ _ =>
                      dsimp only []
                      cases materialize32 st _ with
                      | none => rfl
                      | some p =>
                          rcases p with ⟨id', st1⟩
                          simp only [liftReadLocListFast_eq]; cases liftReadLocList lay st1 rest sa <;> rfl
          | v128 =>
              cases st.gpr.get r.toNat with
              | none => rfl
              | some sv =>
                  cases sv with
                  | ssa _ t =>
                      cases t with
                      | v128 => simp only [liftReadLocListFast_eq]; cases liftReadLocList lay st rest sa <;> rfl
                      | _ => rfl
                  | _ => rfl
          | flags => cases st.gpr.get r.toNat <;> rfl
  | st, (.slot sid, ty) :: rest, sa => by
      simp only [liftReadLocListFast, liftReadLocList, FnLiftState.getLoc, listGetJoinFast_eq, Bind.bind, Option.bind]
      cases ty with
      | i64 =>
          cases (st.slots[sid]?).join with
          | none => rfl
          | some sv =>
              cases sv with
              | ssa _ t =>
                  cases t with
                  | i64 =>
                      simp only [materialize64, liftReadLocListFast_eq]
                      cases liftReadLocList lay st rest sa <;> rfl
                  | i32 => rfl
                  | v128 | flags =>
                      dsimp only []
                      cases materialize64 lay st _ with
                      | none => rfl
                      | some p =>
                          rcases p with ⟨id', st1⟩
                          simp only [liftReadLocListFast_eq]; cases liftReadLocList lay st1 rest sa <;> rfl
              | savedCallee _ | savedD _ | entrySp _ | symPage _ _ _ | gotPage _ _ | codeAnchor _ | codeTarget _ _ _ =>
                  dsimp only []
                  cases materialize64 lay st _ with
                  | none => rfl
                  | some p =>
                      rcases p with ⟨id', st1⟩
                      simp only [liftReadLocListFast_eq]; cases liftReadLocList lay st1 rest sa <;> rfl
      | i32 =>
          cases (st.slots[sid]?).join with
          | none => rfl
          | some sv =>
              cases sv with
              | ssa _ t =>
                  cases t with
                  | i32 => simp only [liftReadLocListFast_eq]; cases liftReadLocList lay st rest sa <;> rfl
                  | _ => rfl
              | _ => rfl
      | v128 =>
          cases (st.slots[sid]?).join with
          | none => rfl
          | some sv =>
              cases sv with
              | ssa _ t =>
                  cases t with
                  | v128 => simp only [liftReadLocListFast_eq]; cases liftReadLocList lay st rest sa <;> rfl
                  | _ => rfl
              | _ => rfl
      | flags => cases (st.slots[sid]?).join <;> rfl
  | st, (.vreg vr, ty) :: rest, sa => by
      have hto : vr.toFin.val = vr.toNat := rfl
      simp only [liftReadLocListFast, liftReadLocList, FnLiftState.getLoc, hto, Bind.bind, Option.bind]
      cases ty with
      | v128 =>
          cases st.vreg.get vr.toNat with
          | none =>
              simp only [liftReadLocListFast_eq]
              cases liftReadLocList lay _ rest sa <;> rfl
          | some id =>
              simp only [Option.map_some, liftReadLocListFast_eq]
              cases liftReadLocList lay st rest sa <;> rfl
      | i64 => cases st.vreg.get vr.toNat <;> rfl
      | i32 => cases st.vreg.get vr.toNat <;> rfl
      | flags => cases st.vreg.get vr.toNat <;> rfl

@[expose] def mapToDeBruijn (nextId : Nat) : List Nat → List Nat
  | [] => []
  | id :: rest => (nextId - 1 - id) :: mapToDeBruijn nextId rest

@[expose] def mapToDeBruijnSnoc (nextId fId : Nat) : List Nat → List Nat
  | [] => [nextId - 1 - fId]
  | id :: rest => (nextId - 1 - id) :: mapToDeBruijnSnoc nextId fId rest

private theorem mapToDeBruijn_eq (nextId : Nat) : ∀ xs : List Nat,
    mapToDeBruijn nextId xs = xs.map (toDeBruijn nextId)
  | [] => rfl
  | id :: rest => by unfold mapToDeBruijn toDeBruijn; rw [mapToDeBruijn_eq nextId rest]; rfl

private theorem mapToDeBruijnSnoc_eq (nextId fId : Nat) : ∀ xs : List Nat,
    mapToDeBruijnSnoc nextId fId xs = (xs ++ [fId]).map (toDeBruijn nextId)
  | [] => rfl
  | id :: rest => by unfold mapToDeBruijnSnoc toDeBruijn; rw [mapToDeBruijnSnoc_eq nextId fId rest]; rfl

/-- Fast `liftFnJumpArgs` using `listGetFast`, `fastIntBeq`, `Nat.land`, `checkSymLocsFast`,
    `liftReadLocListFast`, and direct `match` (zero `do`/`Bind.bind` dispatch). -/
@[expose] def liftFnJumpArgsFast (hints : FnHints) (st : FnLiftState) (bid : Nat)
    (stackArgs : List (Option Nat) := []) : Option (List Nat × FnLiftState) :=
  match listGetFast hints.blockIns bid with
  | none => none
  | some bin =>
      match fastIntBeq st.spOff bin.spOff with
      | false => none
      | true =>
          match Nat.beq (Nat.land st.dSaved.toNat bin.dSaved.toNat) bin.dSaved.toNat with
          | false => none
          | true =>
              match checkSymLocsRaw st.gpr st.slots bin.symLocs with
              | false => none
              | true =>
                  match liftReadLocListFast hints.layout st bin.ssaLocs stackArgs with
                  | none => none
                  | some (ssaIds, st1) =>
                      let exclOk : Bool :=
                        match bin.exclMon with
                        | none => true
                        | some (dstIdx, w) =>
                            match st.exclMon with
                            | some (srcAddrId, w') => (w == w') && (ssaIds[dstIdx]? == some srcAddrId)
                            | none => false
                      match exclOk with
                      | false => none
                      | true =>
                          match bin.hasFlags with
                          | true =>
                              match st1.flags with
                              | none => none
                              | some fId => some (mapToDeBruijnSnoc st1.nextId fId ssaIds, st1)
                          | false => some (mapToDeBruijn st1.nextId ssaIds, st1)

private theorem dSaved_mask_eq (a b : BitVec 8) :
    Nat.beq (Nat.land a.toNat b.toNat) b.toNat = ((a &&& b) == b) := by
  cases h : Nat.beq (Nat.land a.toNat b.toNat) b.toNat with
  | true =>
      have heq : a &&& b = b := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_and]; exact Nat.eq_of_beq_eq_true h)
      simp [heq]
  | false =>
      have hne : a &&& b ≠ b := fun heq => by
        have := congrArg BitVec.toNat heq; rw [BitVec.toNat_and] at this
        exact Nat.ne_of_beq_eq_false h this
      exact (beq_false_of_ne hne).symm

private theorem liftFnJumpArgsFast_eq (hints : FnHints) (st : FnLiftState) (bid : Nat)
    (stackArgs : List (Option Nat)) :
    liftFnJumpArgsFast hints st bid stackArgs = liftFnJumpArgs hints st bid stackArgs := by
  simp only [liftFnJumpArgsFast, liftFnJumpArgs, listGetFast_eq, Bind.bind, Option.bind]
  cases hints.blockIns[bid]? with
  | none => rfl
  | some bin =>
      simp only [fastIntBeq_eq, dSaved_mask_eq, checkSymLocsRaw_eq, liftReadLocListFast_eq, bne]
      by_cases hsp : (st.spOff == bin.spOff) = true
      · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hd : ((st.dSaved &&& bin.dSaved) == bin.dSaved) = true
        · simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          by_cases hc : checkSymLocs st bin.symLocs = true
          · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases liftReadLocList hints.layout st bin.ssaLocs stackArgs with
            | none => rfl
            | some p =>
                rcases p with ⟨ssaIds, st1⟩
                dsimp only []
                cases bin.exclMon with
                | none =>
                    dsimp only []
                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    cases bin.hasFlags with
                    | false => simp only [mapToDeBruijn_eq]; rfl
                    | true =>
                        dsimp only []
                        cases st1.flags with
                        | none => rfl
                        | some fId => simp only [mapToDeBruijnSnoc_eq]; rfl
                | some p =>
                    rcases p with ⟨dstIdx, w⟩
                    cases st.exclMon with
                    | none => dsimp only []; rfl
                    | some q =>
                        rcases q with ⟨srcAddrId, w'⟩
                        cases hchk : ((w == w') && (ssaIds[dstIdx]? == some srcAddrId)) with
                        | false => dsimp only []; simp only [hchk]; rfl
                        | true =>
                            dsimp only []
                            simp only [hchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                            cases bin.hasFlags with
                            | false => simp only [mapToDeBruijn_eq]; rfl
                            | true =>
                                dsimp only []
                                cases st1.flags with
                                | none => rfl
                                | some fId => simp only [mapToDeBruijnSnoc_eq]; rfl
          · have hcf : checkSymLocs st bin.symLocs = false := Bool.eq_false_iff.mpr hc
            simp [hcf]
        · have hdf : ((st.dSaved &&& bin.dSaved) == bin.dSaved) = false := Bool.eq_false_iff.mpr hd
          simp [hdf]
      · have hspf : (st.spOff == bin.spOff) = false := Bool.eq_false_iff.mpr hsp
        simp [hspf]

@[expose] def checkCalleeListFast (gpr : RegTree (Option SymVal)) : List CalleeReg → Bool
  | [] => true
  | c :: rest =>
      match gpr.get c.toIdx.toNat with
      | some (.savedCallee c') =>
          match CalleeReg.beq c' c with
          | true => checkCalleeListFast gpr rest
          | false => false
      | _ => false

@[expose] def checkAllCalleeRestoredFast (st : FnLiftState) (flavor : AtomSep.AbiFlavor) : Bool :=
  match Nat.beq st.dSaved.toNat 0xff with
  | false => false
  | true => checkCalleeListFast st.gpr (CalleeReg.allFor flavor)

private theorem checkCalleeListFast_eq (gpr : RegTree (Option SymVal)) : ∀ cs : List CalleeReg,
    checkCalleeListFast gpr cs = cs.all (fun c => gpr.get c.toIdx.toNat == some (.savedCallee c))
  | [] => rfl
  | c :: rest => by
      simp only [checkCalleeListFast, List.all_cons]
      cases gpr.get c.toIdx.toNat with
      | none => rfl
      | some sv =>
          cases sv with
          | savedCallee c' =>
              change (match CalleeReg.beq c' c with | true => checkCalleeListFast gpr rest | false => false) =
                (CalleeReg.beq c' c && rest.all _)
              cases CalleeReg.beq c' c with
              | false => rfl
              | true => simpa using checkCalleeListFast_eq gpr rest
          | _ => rfl

private theorem checkAllCalleeRestoredFast_eq (st : FnLiftState) (flavor : AtomSep.AbiFlavor) :
    checkAllCalleeRestoredFast st flavor = checkAllCalleeRestored st flavor := by
  unfold checkAllCalleeRestoredFast checkAllCalleeRestored
  rw [checkCalleeListFast_eq]
  cases h : Nat.beq st.dSaved.toNat 0xff with
  | true =>
      have heq : st.dSaved = 0xff#8 := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h)
      simp [heq]
  | false =>
      have hne : st.dSaved ≠ 0xff#8 := fun heq => Nat.ne_of_beq_eq_false h (congrArg BitVec.toNat heq)
      simp [beq_false_of_ne hne]

@[expose] def shiftNatList (shift : Nat) : List Nat → List Nat
  | [] => []
  | d :: rest => (d + shift) :: shiftNatList shift rest

private theorem shiftNatList_eq (shift : Nat) : ∀ xs : List Nat,
    shiftNatList shift xs = xs.map (fun d => d + shift)
  | [] => rfl
  | d :: rest => by unfold shiftNatList; rw [shiftNatList_eq shift rest]; rfl

@[expose] def resolveFnBranchTargetFast (offs : List Nat) (pcOff : Nat) (imm : BitVec 64) : Option Nat :=
  findBlockIdxByOff offs (Nat.land (pcOff + imm.toNat) 0xffffffffffffffff)

private theorem resolveFnBranchTargetFast_toNat (pcOff : Nat) (imm : BitVec 64) :
    Nat.land (pcOff + imm.toNat) 0xffffffffffffffff = (BitVec.ofNat 64 pcOff + imm).toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  change (pcOff + imm.toNat) &&& (2 ^ 64 - 1) = (pcOff % 2 ^ 64 + imm.toNat) % 2 ^ 64
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mod, Nat.mod_eq_of_lt imm.isLt]

/-- Closed-branch helpers for `liftFnTermFast` so `Instr.casesOn` does not substitute
    `(offs, hints, st, termOff, flavor, stackArgs)` into unused branches during kernel reduction. -/
@[expose] def liftTermNone (offs : List Nat) (hints : FnHints) (st : FnLiftState) (termOff : Nat)
    (stackArgs : List (Option Nat)) : Option (Term × FnLiftState) :=
  match findBlockIdxByOff offs termOff with
  | none => none
  | some tgt =>
      match liftFnJumpArgsFast hints st tgt stackArgs with
      | some (args, st1) => some (.jump tgt args, st1)
      | none => none

@[expose] def liftTermRet (r : Reg) (offs : List Nat) (hints : FnHints) (st : FnLiftState)
    (_termOff : Nat) (flavor : AtomSep.AbiFlavor) (_stackArgs : List (Option Nat)) :
    Option (Term × FnLiftState) :=
  let _ := offs
  match r with
  | .gpr 30#5 =>
      match fastIntBeq st.spOff 0 with
      | false => none
      | true =>
          match checkAllCalleeRestoredFast st flavor with
          | false => none
          | true =>
              match liftFnReadRetRegs hints.layout st hints.retRegs with
              | none => none
              | some (retIds, st1) =>
                  match hints.retVRegs with
                  | [] => some (.ret (mapToDeBruijn st1.nextId retIds), st1)
                  | vrs =>
                      match liftFnReadRetVRegs st1 vrs with
                      | none => none
                      | some retVIds => some (.ret (mapToDeBruijn st1.nextId (retIds ++ retVIds)), st1)
  | _ => none

@[expose] def liftTermB (imm : BitVec 64) (offs : List Nat) (hints : FnHints) (st : FnLiftState)
    (termOff : Nat) (_flavor : AtomSep.AbiFlavor) (stackArgs : List (Option Nat)) :
    Option (Term × FnLiftState) :=
  match resolveFnBranchTargetFast offs termOff imm with
  | none => none
  | some tgt =>
      match liftFnJumpArgsFast hints st tgt stackArgs with
      | some (args, st1) => some (.jump tgt args, st1)
      | none => none

@[expose] def liftTermBCond (cond : CondCode) (imm : BitVec 64) (offs : List Nat) (hints : FnHints)
    (st : FnLiftState) (termOff : Nat) (_flavor : AtomSep.AbiFlavor) (stackArgs : List (Option Nat)) :
    Option (Term × FnLiftState) :=
  match st.flags with
  | none => none
  | some fId =>
      match resolveFnBranchTargetFast offs termOff imm with
      | none => none
      | some tBid =>
          match findBlockIdxByOff offs (termOff + 4) with
          | none => none
          | some fBid =>
              match liftFnJumpArgsFast hints st tBid stackArgs with
              | none => none
              | some (tArgs, st1) =>
                  match liftFnJumpArgsFast hints st1 fBid stackArgs with
                  | none => none
                  | some (fArgs, st2) =>
                      let shift := st2.nextId - st1.nextId
                      let tArgsShifted := match Nat.beq shift 0 with | true => tArgs | false => shiftNatList shift tArgs
                      some (.condBr (.flags cond (st2.nextId - 1 - fId)) tBid tArgsShifted fBid fArgs, st2)

@[expose] def liftTermCbz (w : RegWidth) (isNonZero : Bool) (rt : Reg) (imm : BitVec 64)
    (offs : List Nat) (hints : FnHints) (st : FnLiftState) (termOff : Nat)
    (_flavor : AtomSep.AbiFlavor) (stackArgs : List (Option Nat)) : Option (Term × FnLiftState) :=
  match st.readRegW hints.layout w rt with
  | none => none
  | some (vId, st0) =>
      match resolveFnBranchTargetFast offs termOff imm with
      | none => none
      | some tBid =>
          match findBlockIdxByOff offs (termOff + 4) with
          | none => none
          | some fBid =>
              match liftFnJumpArgsFast hints st0 tBid stackArgs with
              | none => none
              | some (tArgs, st1) =>
                  match liftFnJumpArgsFast hints st1 fBid stackArgs with
                  | none => none
                  | some (fArgs, st2) =>
                      let shift := st2.nextId - st1.nextId
                      let tArgsShifted := match Nat.beq shift 0 with | true => tArgs | false => shiftNatList shift tArgs
                      let db := st2.nextId - 1 - vId
                      let c : Cond := match w, isNonZero with
                        | .W64, false => .eqZero64 db
                        | .W64, true  => .neZero64 db
                        | .W32, false => .eqZero32 db
                        | .W32, true  => .neZero32 db
                      some (.condBr c tBid tArgsShifted fBid fArgs, st2)

@[expose] def liftTermTbz (isNonZero : Bool) (rt : Reg) (bit : Nat) (imm : BitVec 64)
    (offs : List Nat) (hints : FnHints) (st : FnLiftState) (termOff : Nat)
    (_flavor : AtomSep.AbiFlavor) (stackArgs : List (Option Nat)) : Option (Term × FnLiftState) :=
  match st.readReg64 hints.layout rt with
  | none => none
  | some (vId, st0) =>
      match resolveFnBranchTargetFast offs termOff imm with
      | none => none
      | some tBid =>
          match findBlockIdxByOff offs (termOff + 4) with
          | none => none
          | some fBid =>
              match liftFnJumpArgsFast hints st0 tBid stackArgs with
              | none => none
              | some (tArgs, st1) =>
                  match liftFnJumpArgsFast hints st1 fBid stackArgs with
                  | none => none
                  | some (fArgs, st2) =>
                      let shift := st2.nextId - st1.nextId
                      let tArgsShifted := match Nat.beq shift 0 with | true => tArgs | false => shiftNatList shift tArgs
                      let db := st2.nextId - 1 - vId
                      let c : Cond := match isNonZero with
                        | false => .bitZero64 db bit
                        | true  => .bitOne64 db bit
                      some (.condBr c tBid tArgsShifted fBid fArgs, st2)

@[expose] def liftTermReject : List Nat → FnHints → FnLiftState → Nat → AtomSep.AbiFlavor →
    List (Option Nat) → Option (Term × FnLiftState) :=
  fun _ _ _ _ _ _ => none

@[expose] def liftTermNoneInst : Instr → List Nat → FnHints → FnLiftState → Nat →
    AtomSep.AbiFlavor → List (Option Nat) → Option (Term × FnLiftState)
  | .ret r => liftTermRet r
  | .b imm => liftTermB imm
  | .bCond cond imm => liftTermBCond cond imm
  | .cbz w isNonZero rt imm => liftTermCbz w isNonZero rt imm
  | .tbz _ isNonZero rt bit imm => liftTermTbz isNonZero rt bit imm
  | _ => liftTermReject

@[expose] def liftTermReloc (mi : FnMachInst) (offs : List Nat) (hints : FnHints) (st : FnLiftState)
    (flavor : AtomSep.AbiFlavor) (stackArgs : List (Option Nat)) : Option (Term × FnLiftState) :=
  match mi.reloc with
  | .tailBr argCount vargCount =>
      match mi.inst with
      | .br rn => do
          if rn == .sp then none
          if st.spOff != 0 then none
          if !checkAllCalleeRestored st flavor then none
          if !decide (argCount ≤ 8) || !decide (vargCount ≤ 8) then none
          if !isStandardRetLocs hints.retRegs hints.retVRegs then none
          let (targetId, st1) ← st.readReg64 hints.layout rn
          let (argIds, st2) ← liftCallAllArgs hints.layout false argCount vargCount st1
          let dbTarget := toDeBruijn st2.nextId targetId
          let dbArgs := argIds.map (toDeBruijn st2.nextId)
          some (.tailCallIndirect dbTarget dbArgs vargCount hints.retVRegs.length, st2)
      | _ => none
  | .jump26 symId _ argCount _ vargCount =>
      match mi.inst with
      | .b imm => do
          if imm != 0#64 then none
          if st.spOff != 0 then none
          if !checkAllCalleeRestored st flavor then none
          if !decide (argCount ≤ 8) || !decide (vargCount ≤ 8) then none
          if !isStandardRetLocs hints.retRegs hints.retVRegs then none
          let (argIds, st1) ← liftCallAllArgs hints.layout false argCount vargCount st
          some (.tailCall symId (argIds.map (toDeBruijn st1.nextId)), st1)
      | _ => none
  | .jump26Sret symId _ argCount _ vargCount =>
      match mi.inst with
      | .b imm => do
          if imm != 0#64 then none
          if st.spOff != 0 then none
          if !checkAllCalleeRestored st flavor then none
          if !decide (argCount ≤ 8) || !decide (vargCount ≤ 8) then none
          if !isStandardRetLocs hints.retRegs hints.retVRegs then none
          let (argIds, st1) ← liftCallAllArgs hints.layout true argCount vargCount st
          some (.tailCall symId (argIds.map (toDeBruijn st1.nextId)), st1)
      | _ => none
  | .selfTailCall symId argCount isSret vargCount =>
      match mi.inst with
      | .b _ => do
          if st.spOff != 0 then none
          if !checkAllCalleeRestored st flavor then none
          if !decide (argCount ≤ 8) || !decide (vargCount ≤ 8) then none
          if !isStandardRetLocs hints.retRegs hints.retVRegs then none
          let (argIds, st1) ← liftCallAllArgs hints.layout isSret argCount vargCount st
          some (.tailCall symId (argIds.map (toDeBruijn st1.nextId)), st1)
      | _ => none
  | .call26 symId _ argCount retCount _ _ vargCount vretCount => do
      if st.spOff != -(Int.ofNat hints.layout.frameSize) then none
      if !decide (argCount ≤ 8) || !decide (retCount ≤ 2) ||
         !decide (vargCount ≤ 8) || !decide (vretCount ≤ 8) then none
      let (argIds, st1) ← liftCallAllArgs hints.layout false argCount vargCount st
      some (.callNoRet symId (argIds.map (toDeBruijn st1.nextId)), st1)
  | .call26Sret symId _ argCount retCount _ _ vargCount vretCount => do
      if st.spOff != -(Int.ofNat hints.layout.frameSize) then none
      if !decide (argCount ≤ 8) || !decide (retCount ≤ 2) ||
         !decide (vargCount ≤ 8) || !decide (vretCount ≤ 8) then none
      let (argIds, st1) ← liftCallAllArgs hints.layout true argCount vargCount st
      some (.callNoRet symId (argIds.map (toDeBruijn st1.nextId)), st1)
  | .jumpTable cases =>
      match mi.inst with
      | .br rn => do
          if rn == .sp || rn == .xzr then none
          if cases.isEmpty then none
          match st.readGpr rn with
          | some (.codeTarget anchorOff offId shift) => do
              let (rawArms, stEnd) ← liftFnSwitchArmsAux (findBlockIdxByOff offs) hints anchorOff shift st cases stackArgs
              let arms := shiftSwitchArms stEnd.nextId rawArms
              some (.switch (toDeBruijn stEnd.nextId offId) arms, stEnd)
          | _ => none
      | _ => none
  | _ => none

/-- Lightweight terminator lifter taking only `offs : List Nat` instead of the full `FnMachCFG`. -/
@[expose] def liftFnTermFast (offs : List Nat) (hints : FnHints) (st : FnLiftState) (termOff : Nat)
    (term? : Option FnMachInst) (flavor : AtomSep.AbiFlavor := .sysv)
    (stackArgs : List (Option Nat) := []) : Option (Term × FnLiftState) :=
  match term? with
  | none => liftTermNone offs hints st termOff stackArgs
  | some mi =>
      match mi.reloc with
      | .none => liftTermNoneInst mi.inst offs hints st termOff flavor stackArgs
      | _ => liftTermReloc mi offs hints st flavor stackArgs

/-- Check that a terminator's `.jump26` / `.jump26Sret` / `.selfTailCall` symbol signature matches the caller's `(retCount, vretCount)`. -/
@[expose] def checkFnTermJump26Sig (symSigs : List (TargetRef × Nat × Nat)) (retCount : Nat)
    (term? : Option FnMachInst)
    (symSimdSigs : List (SymId × Nat × Nat) := []) (vretCount : Nat := 0) : Bool :=
  match term? with
  | some { reloc := .jump26 symId target argCount addend vargCount, .. }
  | some { reloc := .jump26Sret symId target argCount addend vargCount, .. } =>
      (symSigs[symId]? == some (effectiveCallTarget target addend, argCount, retCount)) &&
      (symSimdSigOf symSimdSigs symId == (vargCount, vretCount))
  | some { reloc := .selfTailCall symId argCount _ vargCount, .. } =>
      (symSimdSigOf symSimdSigs symId == (vargCount, vretCount)) &&
      match symSigs[symId]? with
      | some (_, ac, rc) => (ac == argCount) && (rc == retCount)
      | none => false
  | _ => true

/-- Check all block terminators' `.jump26` symbol signatures match `(retCount, vretCount)`. -/
@[expose] def checkFnBlocksJump26Sigs (symSigs : List (TargetRef × Nat × Nat)) (retCount : Nat)
    (bs : List FnMachBlock)
    (symSimdSigs : List (SymId × Nat × Nat) := []) (vretCount : Nat := 0) : Bool :=
  match bs with
  | [] => true
  | b :: rest =>
      checkFnTermJump26Sig symSigs retCount b.term symSimdSigs vretCount &&
      checkFnBlocksJump26Sigs symSigs retCount rest symSimdSigs vretCount

/-- Lightweight single-block lifter taking `offs : List Nat` instead of the full `FnMachCFG`. -/
@[expose] def liftFnBlockFast (offs : List Nat) (hints : FnHints) (bid : Nat) (b : FnMachBlock)
    (flavor : AtomSep.AbiFlavor := .sysv) :
    Option BasicBlock :=
  match listGetFast hints.blockIns bid with
  | none => none
  | some bin =>
      match initFnBlockStateFast hints.layout bin with
      | none => none
      | some (st0, stackArgs, paramTys) =>
          match b.isUnreachable with
          | true => some { params := paramTys, ops := [], term := .unreachable }
          | false =>
              match liftFnInstsAndOffFast hints.layout flavor stackArgs st0 b.startOff b.insts with
              | none => none
              | some (st1, termOff) =>
                  match liftFnTermFast offs hints st1 termOff b.term flavor stackArgs with
                  | none => none
                  | some (irTerm, st2) =>
                      some { params := paramTys, ops := st2.revOps.reverse, term := irTerm }

private theorem shiftNatList_opt_eq (shift : Nat) (xs : List Nat) :
    (match Nat.beq shift 0 with | true => xs | false => shiftNatList shift xs) =
      xs.map (fun d => d + shift) := by
  cases h : Nat.beq shift 0 with
  | true =>
      have hs : shift = 0 := Nat.eq_of_beq_eq_true h
      subst hs; simp
  | false => exact shiftNatList_eq shift xs

theorem liftFnTermFast_eq (m : FnMachCFG) (hints : FnHints) (st : FnLiftState) (termOff : Nat)
    (term? : Option FnMachInst) (flavor : AtomSep.AbiFlavor := .sysv)
    (stackArgs : List (Option Nat) := [])
    (hjump : checkFnTermJump26Sig m.symSigs hints.retRegs.length term? m.symSimdSigs hints.retVRegs.length = true) :
    liftFnTermFast (m.blocks.map (·.startOff)) hints st termOff term? flavor stackArgs =
      liftFnTerm m hints st termOff term? flavor stackArgs := by
  have hfn : findBlockIdxByOff (m.blocks.map (·.startOff)) = m.findBlockByOff :=
    funext (findBlockIdxByOff_map m)
  have hres : ∀ pc imm, resolveFnBranchTargetFast (m.blocks.map (·.startOff)) pc imm =
      resolveFnBranchTarget m pc imm := fun pc imm => by
    unfold resolveFnBranchTargetFast resolveFnBranchTarget
    rw [resolveFnBranchTargetFast_toNat, hfn]
  simp only [liftFnTermFast, liftFnTerm, Bind.bind, Option.bind]
  cases term? with
  | none =>
      simp only [liftTermNone, hfn]
      cases m.findBlockByOff termOff with
      | none => rfl
      | some tgt =>
          simp only [liftFnJumpArgsFast_eq]
          cases liftFnJumpArgs hints st tgt stackArgs <;> rfl
  | some mi =>
    rcases mi with ⟨inst, reloc⟩
    cases reloc with
    | none =>
      cases inst with
      | ret r =>
        simp only [liftTermNoneInst, liftTermRet]
        cases r with
        | gpr idx =>
          by_cases h30 : idx = 30#5
          · subst h30
            simp only [fastIntBeq_eq, checkAllCalleeRestoredFast_eq, bne]
            by_cases hsp : (st.spOff == 0) = true
            · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              by_cases hc : checkAllCalleeRestored st flavor = true
              · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                cases liftFnReadRetRegs hints.layout st hints.retRegs with
                | none => rfl
                | some p =>
                    rcases p with ⟨retIds, st1⟩
                    dsimp only []
                    cases hints.retVRegs with
                    | nil => simp only [mapToDeBruijn_eq]
                    | cons v vs =>
                        dsimp only []
                        cases liftFnReadRetVRegs st1 (v :: vs) with
                        | none => rfl
                        | some retVIds => simp only [mapToDeBruijn_eq]
              · have hcf : checkAllCalleeRestored st flavor = false := Bool.eq_false_iff.mpr hc
                simp [hcf]
            · have hspf : (st.spOff == 0) = false := Bool.eq_false_iff.mpr hsp
              simp [hspf]
          · simp [h30]
        | sp | xzr => rfl
      | b imm =>
        simp only [liftTermNoneInst, liftTermB, hres]
        cases resolveFnBranchTarget m termOff imm with
        | none => rfl
        | some tgt =>
            simp only [liftFnJumpArgsFast_eq]
            cases liftFnJumpArgs hints st tgt stackArgs <;> rfl
      | bCond cond imm =>
        simp only [liftTermNoneInst, liftTermBCond]
        cases st.flags with
        | none => rfl
        | some fId =>
            simp only [hres, hfn]
            cases resolveFnBranchTarget m termOff imm with
            | none => rfl
            | some tBid =>
                cases m.findBlockByOff (termOff + 4) with
                | none => rfl
                | some fBid =>
                    simp only [liftFnJumpArgsFast_eq]
                    cases liftFnJumpArgs hints st tBid stackArgs with
                    | none => rfl
                    | some p1 =>
                        rcases p1 with ⟨tArgs, st1⟩
                        dsimp only []
                        cases liftFnJumpArgs hints st1 fBid stackArgs with
                        | none => rfl
                        | some p2 =>
                            rcases p2 with ⟨fArgs, st2⟩
                            dsimp only []
                            simp only [shiftNatList_opt_eq]; rfl
      | cbz w isNonZero rt imm =>
        simp only [liftTermNoneInst, liftTermCbz]
        cases FnLiftState.readRegW hints.layout st w rt with
        | none => rfl
        | some p0 =>
            rcases p0 with ⟨vId, st0⟩
            dsimp only []
            simp only [hres, hfn]
            cases resolveFnBranchTarget m termOff imm with
            | none => rfl
            | some tBid =>
                cases m.findBlockByOff (termOff + 4) with
                | none => rfl
                | some fBid =>
                    simp only [liftFnJumpArgsFast_eq]
                    cases liftFnJumpArgs hints st0 tBid stackArgs with
                    | none => rfl
                    | some p1 =>
                        rcases p1 with ⟨tArgs, st1⟩
                        dsimp only []
                        cases liftFnJumpArgs hints st1 fBid stackArgs with
                        | none => rfl
                        | some p2 =>
                            rcases p2 with ⟨fArgs, st2⟩
                            dsimp only []
                            simp only [shiftNatList_opt_eq]; cases w <;> cases isNonZero <;> rfl
      | tbz w isNonZero rt bit imm =>
        simp only [liftTermNoneInst, liftTermTbz]
        cases FnLiftState.readReg64 hints.layout st rt with
        | none => rfl
        | some p0 =>
            rcases p0 with ⟨vId, st0⟩
            dsimp only []
            simp only [hres, hfn]
            cases resolveFnBranchTarget m termOff imm with
            | none => rfl
            | some tBid =>
                cases m.findBlockByOff (termOff + 4) with
                | none => rfl
                | some fBid =>
                    simp only [liftFnJumpArgsFast_eq]
                    cases liftFnJumpArgs hints st0 tBid stackArgs with
                    | none => rfl
                    | some p1 =>
                        rcases p1 with ⟨tArgs, st1⟩
                        dsimp only []
                        cases liftFnJumpArgs hints st1 fBid stackArgs with
                        | none => rfl
                        | some p2 =>
                            rcases p2 with ⟨fArgs, st2⟩
                            dsimp only []
                            simp only [shiftNatList_opt_eq]; cases isNonZero <;> rfl
      | _ => rfl
    | jump26 symId target argCount addend vargCount
    | jump26Sret symId target argCount addend vargCount =>
      simp only [liftTermReloc, Bind.bind, Option.bind]
      simp only [checkFnTermJump26Sig, Bool.and_eq_true, beq_iff_eq] at hjump
      have hsig : (m.symSigs[symId]? != some (effectiveCallTarget target addend, argCount, hints.retRegs.length)) = false := by
        simp [hjump.1]
      have hsimd : (symSimdSigOf m.symSimdSigs symId != (vargCount, hints.retVRegs.length)) = false := by
        simp [hjump.2]
      cases inst <;> simp [hsig, hsimd]
    | selfTailCall symId argCount isSret vargCount =>
      simp only [liftTermReloc, Bind.bind, Option.bind]
      simp only [checkFnTermJump26Sig, Bool.and_eq_true, beq_iff_eq] at hjump
      have hsimd : (symSimdSigOf m.symSimdSigs symId != (vargCount, hints.retVRegs.length)) = false := by
        simp [hjump.1]
      cases hget : m.symSigs[symId]? with
      | none => simp [hget] at hjump
      | some s =>
        rcases s with ⟨t, ac, rc⟩
        have h2 := hjump.2
        simp only [hget, Bool.and_eq_true, beq_iff_eq] at h2
        cases inst <;> simp [hsimd, h2.1, h2.2]
    | call26 _ _ _ _ _ _ _ _ | call26Sret _ _ _ _ _ _ _ _ | adrpAdd _ _ _ _ | adrpPage _ _ _ _ | addLo12 _ _ _ _ _
    | gotPair _ _ _ | adrGotPage _ _ _ | ld64GotLo12 _ _ _ _
    | ldstLo12 _ _ _ _ | blr _ _ _ _ _ _ | tailBr _ _ | adrAnchor _ | jumpTable _ | selfCall _ _ _ _ _ _ _ | stackProbeLoop _ _ _ =>
      simp only [liftTermReloc, Bind.bind, Option.bind]
      try (cases inst <;> (try simp only [hfn]) <;> rfl)

theorem liftFnBlockFast_eq (m : FnMachCFG) (hints : FnHints) (bid : Nat) (b : FnMachBlock)
    (flavor : AtomSep.AbiFlavor := .sysv)
    (hjump : checkFnTermJump26Sig m.symSigs hints.retRegs.length b.term m.symSimdSigs hints.retVRegs.length = true) :
    liftFnBlockFast (m.blocks.map (·.startOff)) hints bid b flavor =
      liftFnBlock m hints bid b flavor := by
  simp only [liftFnBlockFast, liftFnBlock, listGetFast_eq, Bind.bind, Option.bind]
  cases hints.blockIns[bid]? with
  | none => rfl
  | some bin =>
      simp only [initFnBlockStateFast_eq, Bind.bind, Option.bind]
      cases initFnBlockState hints.layout bin with
      | none => rfl
      | some p0 =>
          rcases p0 with ⟨st0, paramTys⟩
          cases blockStackArgs hints.layout bin with
          | none => rfl
          | some stackArgs =>
              cases b.isUnreachable with
              | true => rfl
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, liftFnInstsAndOffFast_eq]
                  cases liftFnInsts hints.layout st0 b.insts flavor stackArgs with
                  | none => rfl
                  | some st1 =>
                      dsimp only [Option.map_some]
                      simp only [liftFnTermFast_eq m hints st1 _ b.term flavor stackArgs hjump]
                      cases liftFnTerm m hints st1 _ b.term flavor stackArgs <;> rfl

theorem liftFnBlocks_of_forall2 {m : FnMachCFG} {hints : FnHints} {offs : List Nat}
    {flavor : AtomSep.AbiFlavor}
    (hoffs : offs = m.blocks.map (·.startOff)) :
    ∀ {idx : Nat} {bs : List FnMachBlock} {irs : List BasicBlock},
      checkFnBlocksJump26Sigs m.symSigs hints.retRegs.length bs m.symSimdSigs hints.retVRegs.length = true →
      ListForall2 (fun p ir => (liftFnBlockFast offs hints p.2 p.1 flavor == some ir) = true)
        (bs.zipIdx idx) irs →
      liftFnBlocks m hints idx bs flavor = some irs
  | _, [], [], _, .nil => rfl
  | idx, b :: bs, ir :: irs, hjs, .cons h1 hrest => by
      simp only [checkFnBlocksJump26Sigs, Bool.and_eq_true] at hjs
      have h1' : liftFnBlock m hints idx b flavor = some ir := by
        rw [← liftFnBlockFast_eq m hints idx b flavor hjs.1, ← hoffs]
        exact beq_iff_eq.mp h1
      unfold liftFnBlocks
      rw [h1', liftFnBlocks_of_forall2 hoffs hjs.2 hrest]
      rfl

/-! ## 4. Master Per-Block Certificate Composer -/

/-- Single-pass check that `offs = blocks.map (·.startOff)` without allocating `List.map`. -/
@[expose] def offsMatchBlocks : List Nat → List FnMachBlock → Bool
  | [], [] => true
  | o :: os, b :: bs => Nat.beq o b.startOff && offsMatchBlocks os bs
  | _, _ => false

private theorem offsMatchBlocks_eq : ∀ {offs : List Nat} {bs : List FnMachBlock},
    offsMatchBlocks offs bs = true → offs = bs.map (·.startOff)
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | o :: os, b :: bs, h => by
      unfold offsMatchBlocks at h
      simp only [Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1, offsMatchBlocks_eq h.2]; rfl

@[expose] def listNatContainsFast (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => match Nat.beq x y with | true => true | false => listNatContainsFast x ys

private theorem listNatContainsFast_eq (x : Nat) : ∀ (ys : List Nat),
    listNatContainsFast x ys = ys.contains x
  | [] => rfl
  | y :: ys => by
      unfold listNatContainsFast
      simp only [List.contains_cons, findBlockIdxByOffAux_map_helper]
      cases Nat.beq x y with
      | true => simp
      | false => simpa using listNatContainsFast_eq x ys

@[expose] def symSimdSigOfFast : List (SymId × Nat × Nat) → SymId → Nat × Nat
  | [], _ => (0, 0)
  | (sid, va, vr) :: rest, symId =>
      match Nat.beq sid symId with
      | true => (va, vr)
      | false => symSimdSigOfFast rest symId

private theorem symSimdSigOfFast_eq : ∀ (sigs : List (SymId × Nat × Nat)) (symId : SymId),
    symSimdSigOfFast sigs symId = symSimdSigOf sigs symId
  | [], _ => rfl
  | (sid, va, vr) :: rest, symId => by
      unfold symSimdSigOfFast symSimdSigOf
      rw [← findBlockIdxByOffAux_map_helper]
      cases (sid == symId) with
      | true => rfl
      | false => exact symSimdSigOfFast_eq rest symId

@[expose] def checkFnMachInstSymFast (symSigs : List (TargetRef × Nat × Nat)) (mi : FnMachInst)
    (sretSyms : List SymId) (selfAtomId? : Option AtomId)
    (symSimdSigs : List (SymId × Nat × Nat)) : Bool :=
  match mi.reloc with
  | .none => true
  | .call26 symId target argCount retCount _ addend vargCount vretCount =>
      match listNatContainsFast symId sretSyms with
      | true => false
      | false =>
          match listGetFast symSigs symId with
          | some (t, a, r) =>
              Nat.beq a argCount && Nat.beq r retCount &&
              (match symSimdSigOfFast symSimdSigs symId with
               | (va, vr) => Nat.beq va vargCount && Nat.beq vr vretCount) &&
              fastTargetRefBeq t (effectiveCallTargetFast target addend)
          | none => false
  | .call26Sret symId target argCount retCount _ addend vargCount vretCount =>
      match listNatContainsFast symId sretSyms with
      | false => false
      | true =>
          match listGetFast symSigs symId with
          | some (t, a, r) =>
              Nat.beq a argCount && Nat.beq r retCount &&
              (match symSimdSigOfFast symSimdSigs symId with
               | (va, vr) => Nat.beq va vargCount && Nat.beq vr vretCount) &&
              fastTargetRefBeq t (effectiveCallTargetFast target addend)
          | none => false
  | .jump26 symId target argCount addend vargCount =>
      match listNatContainsFast symId sretSyms with
      | true => false
      | false =>
          match symSimdSigOfFast symSimdSigs symId with
          | (vac, vrc) =>
              Nat.beq vac vargCount && Nat.ble vrc 8 &&
              match listGetFast symSigs symId with
              | some (t, a, r) =>
                  Nat.beq a argCount && Nat.ble r 2 &&
                  fastTargetRefBeq t (effectiveCallTargetFast target addend)
              | none => false
  | .jump26Sret symId target argCount addend vargCount =>
      match listNatContainsFast symId sretSyms with
      | false => false
      | true =>
          match symSimdSigOfFast symSimdSigs symId with
          | (vac, vrc) =>
              Nat.beq vac vargCount && Nat.ble vrc 8 &&
              match listGetFast symSigs symId with
              | some (t, a, r) =>
                  Nat.beq a argCount && Nat.ble r 2 &&
                  fastTargetRefBeq t (effectiveCallTargetFast target addend)
              | none => false
  | .adrpAdd symId target _ _
  | .adrpPage symId target _ _
  | .addLo12 symId target _ _ _
  | .ldstLo12 symId target _ _ =>
      match listGetFast symSigs symId with
      | some (t, 0, 0) => fastTargetRefBeq t target
      | _ => false
  | .gotPair symId target _
  | .adrGotPage symId target _
  | .ld64GotLo12 symId target _ _ =>
      match listGetFast symSigs symId with
      | some (t, _, _) => fastTargetRefBeq t target
      | none => false
  | .blr _ _ _ _ _ _ | .tailBr _ _ | .adrAnchor _ | .jumpTable _ | .stackProbeLoop _ _ _ => true
  | .selfCall symId argCount retCount isSret _ vargCount vretCount =>
      fastBoolBeq (listNatContainsFast symId sretSyms) isSret &&
      (match symSimdSigOfFast symSimdSigs symId with
       | (va, vr) => Nat.beq va vargCount && Nat.beq vr vretCount) &&
      match selfAtomId? with
      | some atomId =>
          match listGetFast symSigs symId with
          | some (t, a, r) => Nat.beq a argCount && Nat.beq r retCount && fastTargetRefBeq t (.atom atomId 0)
          | none => false
      | none => false
  | .selfTailCall symId argCount isSret vargCount =>
      fastBoolBeq (listNatContainsFast symId sretSyms) isSret &&
      (match symSimdSigOfFast symSimdSigs symId with
       | (vac, vrc) => Nat.beq vac vargCount && Nat.ble vrc 8) &&
      match selfAtomId? with
      | some atomId =>
          match listGetFast symSigs symId with
          | some (t, a, r) => Nat.beq a argCount && Nat.ble r 2 && fastTargetRefBeq t (.atom atomId 0)
          | none => false
      | none => false

@[expose] def checkFnMachInstsSymFast (symSigs : List (TargetRef × Nat × Nat))
    (insts : List FnMachInst) (sretSyms : List SymId)
    (selfAtomId? : Option AtomId) (symSimdSigs : List (SymId × Nat × Nat)) : Bool :=
  match insts with
  | [] => true
  | mi :: rest =>
      match checkFnMachInstSymFast symSigs mi sretSyms selfAtomId? symSimdSigs with
      | false => false
      | true => checkFnMachInstsSymFast symSigs rest sretSyms selfAtomId? symSimdSigs

@[expose] def checkFnMachBlocksSymFast (symSigs : List (TargetRef × Nat × Nat))
    (blocks : List FnMachBlock) (sretSyms : List SymId)
    (selfAtomId? : Option AtomId) (symSimdSigs : List (SymId × Nat × Nat)) : Bool :=
  match blocks with
  | [] => true
  | b :: rest =>
      match checkFnMachInstsSymFast symSigs b.insts sretSyms selfAtomId? symSimdSigs with
      | false => false
      | true =>
          match b.term with
          | none => checkFnMachBlocksSymFast symSigs rest sretSyms selfAtomId? symSimdSigs
          | some t =>
              match checkFnMachInstSymFast symSigs t sretSyms selfAtomId? symSimdSigs with
              | false => false
              | true => checkFnMachBlocksSymFast symSigs rest sretSyms selfAtomId? symSimdSigs

private theorem checkFnMachInstSymFast_eq (symSigs : List (TargetRef × Nat × Nat)) (mi : FnMachInst)
    (sretSyms : List SymId) (selfAtomId? : Option AtomId)
    (symSimdSigs : List (SymId × Nat × Nat)) :
    checkFnMachInstSymFast symSigs mi sretSyms selfAtomId? symSimdSigs =
      checkFnMachInstSym symSigs mi sretSyms selfAtomId? symSimdSigs := by
  unfold checkFnMachInstSymFast checkFnMachInstSym
  rcases mi with ⟨inst, rel⟩
  cases rel with
  | none | blr _ _ _ _ _ _ | tailBr _ _ | adrAnchor _ | jumpTable _ | stackProbeLoop _ _ _ => rfl
  | call26 symId target argCount retCount _ addend vargCount vretCount =>
      dsimp only []
      rw [listNatContainsFast_eq, listGetFast_eq, symSimdSigOfFast_eq, effectiveCallTargetFast_eq]
      cases sretSyms.contains symId with
      | true => simp
      | false =>
          cases symSigs[symId]? with
          | none => simp
          | some p =>
              rcases p with ⟨t, a, r⟩
              cases symSimdSigOf symSimdSigs symId with
              | mk va vr =>
                  simp only [fastTargetRefBeq_eq, ← findBlockIdxByOffAux_map_helper, Bool.not_false,
                    Bool.true_and]
                  change (a == argCount && r == retCount && (va == vargCount && vr == vretCount) &&
                    t == effectiveCallTarget target addend) =
                    (t == effectiveCallTarget target addend && (a == argCount && r == retCount) &&
                    (va == vargCount && vr == vretCount))
                  simp only [Bool.and_assoc]; ac_rfl
  | call26Sret symId target argCount retCount _ addend vargCount vretCount =>
      dsimp only []
      rw [listNatContainsFast_eq, listGetFast_eq, symSimdSigOfFast_eq, effectiveCallTargetFast_eq]
      cases sretSyms.contains symId with
      | false => simp
      | true =>
          cases symSigs[symId]? with
          | none => simp
          | some p =>
              rcases p with ⟨t, a, r⟩
              cases symSimdSigOf symSimdSigs symId with
              | mk va vr =>
                  simp only [fastTargetRefBeq_eq, ← findBlockIdxByOffAux_map_helper,
                    Bool.true_and]
                  change (a == argCount && r == retCount && (va == vargCount && vr == vretCount) &&
                    t == effectiveCallTarget target addend) =
                    (t == effectiveCallTarget target addend && (a == argCount && r == retCount) &&
                    (va == vargCount && vr == vretCount))
                  simp only [Bool.and_assoc]; ac_rfl
  | jump26 symId target argCount addend vargCount =>
      dsimp only []
      rw [listNatContainsFast_eq, listGetFast_eq, symSimdSigOfFast_eq, effectiveCallTargetFast_eq]
      cases sretSyms.contains symId with
      | true => simp
      | false =>
          cases symSimdSigOf symSimdSigs symId with
          | mk vac vrc =>
              cases symSigs[symId]? with
              | none => simp
              | some p =>
                  rcases p with ⟨t, a, r⟩
                  simp only [fastTargetRefBeq_eq, ← findBlockIdxByOffAux_map_helper, nat_ble_eq_decide,
                    Bool.not_false, Bool.true_and]
                  cases (vac == vargCount) <;> cases decide (vrc ≤ 8) <;>
                  cases (a == argCount) <;> cases decide (r ≤ 2) <;>
                  cases (t == effectiveCallTarget target addend) <;> rfl
  | jump26Sret symId target argCount addend vargCount =>
      dsimp only []
      rw [listNatContainsFast_eq, listGetFast_eq, symSimdSigOfFast_eq, effectiveCallTargetFast_eq]
      cases sretSyms.contains symId with
      | false => simp
      | true =>
          cases symSimdSigOf symSimdSigs symId with
          | mk vac vrc =>
              cases symSigs[symId]? with
              | none => simp
              | some p =>
                  rcases p with ⟨t, a, r⟩
                  simp only [fastTargetRefBeq_eq, ← findBlockIdxByOffAux_map_helper, nat_ble_eq_decide,
                    Bool.true_and]
                  cases (vac == vargCount) <;> cases decide (vrc ≤ 8) <;>
                  cases (a == argCount) <;> cases decide (r ≤ 2) <;>
                  cases (t == effectiveCallTarget target addend) <;> rfl
  | adrpAdd symId target _ _ | adrpPage symId target _ _
  | addLo12 symId target _ _ _ | ldstLo12 symId target _ _ =>
      dsimp only []
      rw [listGetFast_eq]
      cases symSigs[symId]? with
      | none => rfl
      | some p =>
          rcases p with ⟨t, a, r⟩
          cases a with
          | zero =>
              cases r with
              | zero =>
                  change fastTargetRefBeq t target = (t == target && (0 == 0 && 0 == 0))
                  rw [fastTargetRefBeq_eq]; simp
              | succ r' =>
                  have hr : (Nat.succ r' == 0) = false := beq_false_of_ne (Nat.succ_ne_zero r')
                  change false = (t == target && (0 == 0 && Nat.succ r' == 0))
                  simp [hr]
          | succ a' =>
              have ha : (Nat.succ a' == 0) = false := beq_false_of_ne (Nat.succ_ne_zero a')
              change false = (t == target && (Nat.succ a' == 0 && r == 0))
              simp [ha]
  | gotPair symId target _ | adrGotPage symId target _ | ld64GotLo12 symId target _ _ =>
      dsimp only []
      rw [listGetFast_eq]
      cases symSigs[symId]? with
      | none => rfl
      | some p => rcases p with ⟨t, _, _⟩; exact fastTargetRefBeq_eq t target
  | selfCall symId argCount retCount isSret _ vargCount vretCount =>
      dsimp only []
      rw [listNatContainsFast_eq, listGetFast_eq, symSimdSigOfFast_eq, fastBoolBeq_eq]
      cases symSimdSigOf symSimdSigs symId with
      | mk va vr =>
          cases selfAtomId? with
          | none => simp
          | some atomId =>
              cases symSigs[symId]? with
              | none => simp
              | some p =>
                  rcases p with ⟨t, a, r⟩
                  simp only [fastTargetRefBeq_eq, ← findBlockIdxByOffAux_map_helper]
                  change (sretSyms.contains symId == isSret && (va == vargCount && vr == vretCount) &&
                    (a == argCount && r == retCount && t == .atom atomId 0)) =
                    (sretSyms.contains symId == isSret && (va == vargCount && vr == vretCount) &&
                    (t == .atom atomId 0 && (a == argCount && r == retCount)))
                  simp only [Bool.and_assoc]; ac_rfl
  | selfTailCall symId argCount isSret vargCount =>
      dsimp only []
      rw [listNatContainsFast_eq, listGetFast_eq, symSimdSigOfFast_eq, fastBoolBeq_eq]
      cases symSimdSigOf symSimdSigs symId with
      | mk vac vrc =>
          cases selfAtomId? with
          | none => simp
          | some atomId =>
              cases symSigs[symId]? with
              | none => simp
              | some p =>
                  rcases p with ⟨t, a, r⟩
                  simp only [fastTargetRefBeq_eq, ← findBlockIdxByOffAux_map_helper, nat_ble_eq_decide]
                  cases (sretSyms.contains symId == isSret) <;>
                  cases (vac == vargCount) <;> cases decide (vrc ≤ 8) <;>
                  cases (a == argCount) <;> cases decide (r ≤ 2) <;>
                  cases (t == .atom atomId 0) <;> rfl

private theorem checkFnMachInstsSymFast_eq (symSigs : List (TargetRef × Nat × Nat))
    (sretSyms : List SymId) (selfAtomId? : Option AtomId)
    (symSimdSigs : List (SymId × Nat × Nat)) :
    ∀ insts : List FnMachInst,
      checkFnMachInstsSymFast symSigs insts sretSyms selfAtomId? symSimdSigs =
        checkFnMachInstsSym symSigs insts sretSyms selfAtomId? symSimdSigs
  | [] => rfl
  | mi :: rest => by
      unfold checkFnMachInstsSymFast checkFnMachInstsSym
      rw [checkFnMachInstSymFast_eq]
      cases checkFnMachInstSym symSigs mi sretSyms selfAtomId? symSimdSigs with
      | false => rfl
      | true => simpa using checkFnMachInstsSymFast_eq symSigs sretSyms selfAtomId? symSimdSigs rest

private theorem checkFnMachBlocksSymFast_eq (symSigs : List (TargetRef × Nat × Nat))
    (sretSyms : List SymId) (selfAtomId? : Option AtomId)
    (symSimdSigs : List (SymId × Nat × Nat)) :
    ∀ blocks : List FnMachBlock,
      checkFnMachBlocksSymFast symSigs blocks sretSyms selfAtomId? symSimdSigs =
        checkFnMachBlocksSym symSigs blocks sretSyms selfAtomId? symSimdSigs
  | [] => rfl
  | b :: rest => by
      unfold checkFnMachBlocksSymFast checkFnMachBlocksSym
      rw [checkFnMachInstsSymFast_eq]
      cases checkFnMachInstsSym symSigs b.insts sretSyms selfAtomId? symSimdSigs with
      | false => rfl
      | true =>
          cases b.term with
          | none => simpa using checkFnMachBlocksSymFast_eq symSigs sretSyms selfAtomId? symSimdSigs rest
          | some t =>
              dsimp only []
              rw [checkFnMachInstSymFast_eq]
              cases checkFnMachInstSym symSigs t sretSyms selfAtomId? symSimdSigs with
              | false => simp
              | true => simpa using checkFnMachBlocksSymFast_eq symSigs sretSyms selfAtomId? symSimdSigs rest

/-- Fast `checkFnTermJump26Sig` using `listGetFast`, `symSimdSigOfFast`, `fastTargetRefBeq`, and `Nat.beq`. -/
@[expose] def checkFnTermJump26SigFast (symSigs : List (TargetRef × Nat × Nat)) (retCount : Nat)
    (term? : Option FnMachInst)
    (symSimdSigs : List (SymId × Nat × Nat)) (vretCount : Nat) : Bool :=
  match term? with
  | some { reloc := .jump26 symId target argCount addend vargCount, .. }
  | some { reloc := .jump26Sret symId target argCount addend vargCount, .. } =>
      (match symSimdSigOfFast symSimdSigs symId with
       | (va, vr) => Nat.beq va vargCount && Nat.beq vr vretCount) &&
      match listGetFast symSigs symId with
      | some (t, a, r) =>
          Nat.beq a argCount && Nat.beq r retCount &&
          fastTargetRefBeq t (effectiveCallTargetFast target addend)
      | none => false
  | some { reloc := .selfTailCall symId argCount _ vargCount, .. } =>
      (match symSimdSigOfFast symSimdSigs symId with
       | (va, vr) => Nat.beq va vargCount && Nat.beq vr vretCount) &&
      match listGetFast symSigs symId with
      | some (_, ac, rc) => Nat.beq ac argCount && Nat.beq rc retCount
      | none => false
  | _ => true

@[expose] def checkFnBlocksJump26SigsFast (symSigs : List (TargetRef × Nat × Nat)) (retCount : Nat)
    (bs : List FnMachBlock) (symSimdSigs : List (SymId × Nat × Nat)) (vretCount : Nat) : Bool :=
  match bs with
  | [] => true
  | b :: rest =>
      match checkFnTermJump26SigFast symSigs retCount b.term symSimdSigs vretCount with
      | false => false
      | true => checkFnBlocksJump26SigsFast symSigs retCount rest symSimdSigs vretCount

private theorem checkFnTermJump26SigFast_eq (symSigs : List (TargetRef × Nat × Nat)) (retCount : Nat)
    (term? : Option FnMachInst) (symSimdSigs : List (SymId × Nat × Nat)) (vretCount : Nat) :
    checkFnTermJump26SigFast symSigs retCount term? symSimdSigs vretCount =
      checkFnTermJump26Sig symSigs retCount term? symSimdSigs vretCount := by
  unfold checkFnTermJump26SigFast checkFnTermJump26Sig
  cases term? with
  | none => rfl
  | some mi =>
      rcases mi with ⟨inst, rel⟩
      cases rel with
      | jump26 symId target argCount addend vargCount
      | jump26Sret symId target argCount addend vargCount =>
          dsimp only []
          rw [listGetFast_eq, symSimdSigOfFast_eq, effectiveCallTargetFast_eq]
          cases symSimdSigOf symSimdSigs symId with
          | mk va vr =>
              cases symSigs[symId]? with
              | none => simp
              | some p =>
                  rcases p with ⟨t, a, r⟩
                  simp only [fastTargetRefBeq_eq, ← findBlockIdxByOffAux_map_helper]
                  change ((va == vargCount && vr == vretCount) &&
                    (a == argCount && r == retCount && t == effectiveCallTarget target addend)) =
                    ((t == effectiveCallTarget target addend && (a == argCount && r == retCount)) &&
                    (va == vargCount && vr == vretCount))
                  simp only [Bool.and_assoc]; ac_rfl
      | selfTailCall symId argCount _ vargCount =>
          dsimp only []
          rw [listGetFast_eq, symSimdSigOfFast_eq]
          cases symSimdSigOf symSimdSigs symId with
          | mk va vr =>
              cases symSigs[symId]? with
              | none => simp
              | some p =>
                  rcases p with ⟨_, ac, rc⟩
                  simp only [← findBlockIdxByOffAux_map_helper]
                  rfl
      | none | call26 _ _ _ _ _ _ _ _ | call26Sret _ _ _ _ _ _ _ _
      | adrpAdd _ _ _ _ | adrpPage _ _ _ _ | addLo12 _ _ _ _ _
      | gotPair _ _ _ | adrGotPage _ _ _ | ld64GotLo12 _ _ _ _
      | ldstLo12 _ _ _ _ | blr _ _ _ _ _ _ | tailBr _ _ | adrAnchor _ | jumpTable _
      | selfCall _ _ _ _ _ _ _ | stackProbeLoop _ _ _ => rfl

private theorem checkFnBlocksJump26SigsFast_eq (symSigs : List (TargetRef × Nat × Nat)) (retCount : Nat)
    (symSimdSigs : List (SymId × Nat × Nat)) (vretCount : Nat) :
    ∀ bs : List FnMachBlock,
      checkFnBlocksJump26SigsFast symSigs retCount bs symSimdSigs vretCount =
        checkFnBlocksJump26Sigs symSigs retCount bs symSimdSigs vretCount
  | [] => rfl
  | b :: rest => by
      unfold checkFnBlocksJump26SigsFast checkFnBlocksJump26Sigs
      rw [checkFnTermJump26SigFast_eq]
      cases checkFnTermJump26Sig symSigs retCount b.term symSimdSigs vretCount with
      | false => rfl
      | true => simpa using checkFnBlocksJump26SigsFast_eq symSigs retCount symSimdSigs vretCount rest

/-- Cheap linear metadata check accompanying per-block `decide +kernel` certificates. -/
@[expose] def checkFnCertMeta (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (chunks : List (List (BitVec 8) × List (BitVec 8))) (tail : List (BitVec 8))
    (offs : List Nat) : Bool :=
  Nat.beq (Nat.max atom.align 4 % 4) 0 &&
  eqBytesGappedWithOffs 0 atom.bytes chunks tail m.blocks &&
  checkFnMachBlocksSymFast m.symSigs m.blocks m.sretSyms (some atom.id) m.symSimdSigs &&
  checkFnBlocksJump26SigsFast m.symSigs hints.retRegs.length m.blocks m.symSimdSigs hints.retVRegs.length &&
  checkFrameLayoutValidFast hints.layout &&
  Nat.beq hints.blockIns.length m.blocks.length &&
  offsMatchBlocks offs m.blocks &&
  (match listGetFast hints.blockIns m.entry, listGetFast m.blocks m.entry with
   | some entryBin, some entryMb =>
       Nat.beq entryMb.startOff m.entryOff &&
       checkEntryBin entryBin hints.layout.numStackArgs &&
       fastStrBeq fn.name "" &&
       Nat.beq fn.entry m.entry &&
       listBeq Ty.beq fn.params (entryBin.ssaLocs.map Prod.snd) &&
       listBeq Ty.beq fn.retTys (retTysOfHints hints) &&
       listNatBeq fn.allocas hints.layout.allocaSizes
   | _, _ => false)

/-- Assemble a full `checkFnDecompiledGotAt atom m hints fn flavor = true` certificate (allowing
    GOT-slot relocations and arbitrary `m.entryOff`) from:
    1. One linear `O(N)` metadata + byte-chunk equality check (`checkFnCertMeta`),
    2. Independent per-block `O(|b|)` machine-code certificates (`checkFnMachBlockBytes`), and
    3. Independent per-block `O(|b|)` lifting certificates (`liftFnBlockFast`). -/
theorem checkFnDecompiledGotAtFor_of_perBlock (flavor : AtomSep.AbiFlavor)
    {atom : CodeAtom} {m : FnMachCFG} {hints : FnHints} {fn : IRFn}
    (chunks : List (List (BitVec 8) × List (BitVec 8))) (tail : List (BitVec 8))
    (offs : List Nat)
    (hmeta : checkFnCertMeta atom m hints fn chunks tail offs = true)
    (hmach : ListForall2 (fun p b => checkFnMachBlockBytes atom.relocs p.2 b = true) chunks m.blocks)
    (hlift : ListForall2 (fun p ir => (liftFnBlockFast offs hints p.2 p.1 flavor == some ir) = true)
      (m.blocks.zipIdx 0) fn.blocks) :
    checkFnDecompiledGotAt atom m hints fn flavor = true := by
  unfold checkFnCertMeta at hmeta
  simp only [Bool.and_eq_true, listGetFast_eq, fastStrBeq_eq, checkFrameLayoutValidFast_eq,
    checkFnMachBlocksSymFast_eq, checkFnBlocksJump26SigsFast_eq] at hmeta
  obtain ⟨⟨⟨⟨⟨⟨⟨halign, hbytesOffs⟩, hsym⟩, hjump26⟩, hlay⟩, hblen⟩, hoffs_eq⟩, hentry⟩ := hmeta
  obtain ⟨hbytesRaw, hoffs_chk⟩ := eqBytesGappedWithOffs_eq hbytesOffs
  have halign' : Nat.max atom.align 4 % 4 = 0 := Nat.eq_of_beq_eq_true halign
  have hblen' : hints.blockIns.length = m.blocks.length := Nat.eq_of_beq_eq_true hblen
  have hoffs_eq' : offs = m.blocks.map (·.startOff) := offsMatchBlocks_eq hoffs_eq
  cases hbin : hints.blockIns[m.entry]? with
  | none => simp [hbin] at hentry
  | some entryBin =>
      cases hmb : m.blocks[m.entry]? with
      | none => simp [hbin, hmb] at hentry
      | some entryMb =>
          simp only [hbin, hmb, Bool.and_eq_true] at hentry
          obtain ⟨⟨⟨⟨⟨⟨hstart0, hchkEntry⟩, hname⟩, hent⟩, hparams⟩, hret⟩, halloc⟩ := hentry
          have hstart0' : entryMb.startOff = m.entryOff := Nat.eq_of_beq_eq_true hstart0
          have hname' : fn.name = "" := beq_iff_eq.mp hname
          have hent' : fn.entry = m.entry := Nat.eq_of_beq_eq_true hent
          have hparams' : fn.params = entryBin.ssaLocs.map Prod.snd := by
            have := eq_of_beq (α := BasicBlock) (a := { params := fn.params, ops := [], term := .unreachable })
              (b := { params := entryBin.ssaLocs.map Prod.snd, ops := [], term := .unreachable })
              (by simp [BEq.beq, BasicBlock.beq, hparams, listBeq, Term.beq, TermBeqAux.eqUnreachable])
            exact congrArg BasicBlock.params this
          have hret' : fn.retTys = retTysOfHints hints := by
            have := eq_of_beq (α := BasicBlock) (a := { params := fn.retTys, ops := [], term := .unreachable })
              (b := { params := retTysOfHints hints, ops := [], term := .unreachable })
              (by simp [BEq.beq, BasicBlock.beq, hret, listBeq, Term.beq, TermBeqAux.eqUnreachable])
            exact congrArg BasicBlock.params this
          have halloc' : fn.allocas = hints.layout.allocaSizes := by
            have := eq_of_beq (α := Term) (a := .ret fn.allocas) (b := .ret hints.layout.allocaSizes)
              (by simpa [BEq.beq, Term.beq, TermBeqAux.eqRet] using halloc)
            exact Term.ret.inj this
          have hbytes_eq : atom.bytes = [] ++ (chunks.flatMap fun p => p.1 ++ p.2) ++ tail := by
            simpa using hbytesRaw
          have hblks_ok : checkFnMachBlocks atom m.blocks true = true :=
            checkFnMachBlocks_of_gapped [] chunks tail m.blocks hbytes_eq hoffs_chk hmach
          have hmach_ok : checkFnMachAtom atom m true = true := by
            unfold checkFnMachAtom
            simp [halign', hblks_ok, hsym]
          have hlift_blks : liftFnBlocks m hints 0 m.blocks flavor = some fn.blocks :=
            liftFnBlocks_of_forall2 hoffs_eq' hjump26 hlift
          have hfn_eq : IRFn.mk "" m.entry (entryBin.ssaLocs.map Prod.snd)
              (retTysOfHints hints) hints.layout.allocaSizes fn.blocks = fn := by
            cases fn
            simp only [IRFn.mk.injEq] at *
            exact ⟨hname'.symm, hent'.symm, hparams'.symm, hret'.symm, halloc'.symm, trivial⟩
          have hlift_ok : liftFnAt m hints flavor = some fn := by
            unfold liftFnAt
            simp [hlay, hblen', hbin, hmb, hstart0', hchkEntry, hlift_blks, hfn_eq]
          unfold checkFnDecompiledGotAt
          simp [hmach_ok, hlift_ok]

/-- Assemble a full `checkFnDecompiledAt atom m hints fn flavor = true` certificate (arbitrary
    `m.entryOff`, no GOT-slot relocations). -/
theorem checkFnDecompiledAtFor_of_perBlock (flavor : AtomSep.AbiFlavor)
    {atom : CodeAtom} {m : FnMachCFG} {hints : FnHints} {fn : IRFn}
    (chunks : List (List (BitVec 8) × List (BitVec 8))) (tail : List (BitVec 8))
    (offs : List Nat)
    (hmeta : checkFnCertMeta atom m hints fn chunks tail offs = true)
    (hmach : ListForall2 (fun p b => checkFnMachBlockBytes atom.relocs p.2 b = true) chunks m.blocks)
    (hlift : ListForall2 (fun p ir => (liftFnBlockFast offs hints p.2 p.1 flavor == some ir) = true)
      (m.blocks.zipIdx 0) fn.blocks)
    (hnoGot : m.hasGotRelocs = false := by decide) :
    checkFnDecompiledAt atom m hints fn flavor = true := by
  have hgot := checkFnDecompiledGotAtFor_of_perBlock flavor chunks tail offs hmeta hmach hlift
  unfold checkFnDecompiledGotAt at hgot
  obtain ⟨hmachGot, hliftEq⟩ := Bool.and_eq_true _ _ |>.mp hgot
  unfold checkFnDecompiledAt
  exact Bool.and_eq_true _ _ |>.mpr ⟨checkFnMachAtom_of_got_noGot hmachGot hnoGot, hliftEq⟩

/-- Standard SysV wrapper for `checkFnDecompiledAtFor_of_perBlock` (arbitrary `m.entryOff`). -/
theorem checkFnDecompiledAt_of_perBlock {atom : CodeAtom} {m : FnMachCFG} {hints : FnHints} {fn : IRFn}
    (chunks : List (List (BitVec 8) × List (BitVec 8))) (tail : List (BitVec 8))
    (offs : List Nat)
    (hmeta : checkFnCertMeta atom m hints fn chunks tail offs = true)
    (hmach : ListForall2 (fun p b => checkFnMachBlockBytes atom.relocs p.2 b = true) chunks m.blocks)
    (hlift : ListForall2 (fun p ir => (liftFnBlockFast offs hints p.2 p.1 == some ir) = true)
      (m.blocks.zipIdx 0) fn.blocks)
    (hnoGot : m.hasGotRelocs = false := by decide) :
    checkFnDecompiledAt atom m hints fn = true :=
  checkFnDecompiledAtFor_of_perBlock .sysv chunks tail offs hmeta hmach hlift hnoGot

/-- Assemble a full `checkFnDecompiledGot atom m hints fn flavor = true` certificate (entry offset `0`,
    allowing GOT-slot relocations). -/
theorem checkFnDecompiledGotFor_of_perBlock (flavor : AtomSep.AbiFlavor)
    {atom : CodeAtom} {m : FnMachCFG} {hints : FnHints} {fn : IRFn}
    (chunks : List (List (BitVec 8) × List (BitVec 8))) (tail : List (BitVec 8))
    (offs : List Nat)
    (hmeta : checkFnCertMeta atom m hints fn chunks tail offs = true)
    (hmach : ListForall2 (fun p b => checkFnMachBlockBytes atom.relocs p.2 b = true) chunks m.blocks)
    (hlift : ListForall2 (fun p ir => (liftFnBlockFast offs hints p.2 p.1 flavor == some ir) = true)
      (m.blocks.zipIdx 0) fn.blocks)
    (hentryOff : m.entryOff = 0 := by rfl) :
    checkFnDecompiledGot atom m hints fn flavor = true := by
  have hAt := checkFnDecompiledGotAtFor_of_perBlock flavor chunks tail offs hmeta hmach hlift
  unfold checkFnDecompiledGotAt at hAt
  obtain ⟨hmach, hliftEq⟩ := Bool.and_eq_true _ _ |>.mp hAt
  have hlift_eq : liftFn m hints flavor = liftFnAt m hints flavor := by
    simp only [liftFn, liftFnAt, hentryOff]
  unfold checkFnDecompiledGot
  rw [hlift_eq]
  simp [hmach, hliftEq]

/-- Standard SysV wrapper for `checkFnDecompiledGotFor_of_perBlock` returning
    `checkFnDecompiledGot atom m hints fn = true` directly without metavariable unification. -/
theorem checkFnDecompiledGot_of_perBlock {atom : CodeAtom} {m : FnMachCFG} {hints : FnHints} {fn : IRFn}
    (chunks : List (List (BitVec 8) × List (BitVec 8))) (tail : List (BitVec 8))
    (offs : List Nat)
    (hmeta : checkFnCertMeta atom m hints fn chunks tail offs = true)
    (hmach : ListForall2 (fun p b => checkFnMachBlockBytes atom.relocs p.2 b = true) chunks m.blocks)
    (hlift : ListForall2 (fun p ir => (liftFnBlockFast offs hints p.2 p.1 == some ir) = true)
      (m.blocks.zipIdx 0) fn.blocks)
    (hentryOff : m.entryOff = 0 := by rfl) :
    checkFnDecompiledGot atom m hints fn = true :=
  checkFnDecompiledGotFor_of_perBlock .sysv chunks tail offs hmeta hmach hlift hentryOff

/-- Assemble a full `checkFnDecompiled atom m hints fn flavor = true` certificate (entry offset `0`,
    no GOT-slot relocations). -/
theorem checkFnDecompiledFor_of_perBlock (flavor : AtomSep.AbiFlavor)
    {atom : CodeAtom} {m : FnMachCFG} {hints : FnHints} {fn : IRFn}
    (chunks : List (List (BitVec 8) × List (BitVec 8))) (tail : List (BitVec 8))
    (offs : List Nat)
    (hmeta : checkFnCertMeta atom m hints fn chunks tail offs = true)
    (hmach : ListForall2 (fun p b => checkFnMachBlockBytes atom.relocs p.2 b = true) chunks m.blocks)
    (hlift : ListForall2 (fun p ir => (liftFnBlockFast offs hints p.2 p.1 flavor == some ir) = true)
      (m.blocks.zipIdx 0) fn.blocks)
    (hnoGot : m.hasGotRelocs = false := by decide)
    (hentryOff : m.entryOff = 0 := by rfl) :
    checkFnDecompiled atom m hints fn flavor = true := by
  have hAt := checkFnDecompiledAtFor_of_perBlock flavor chunks tail offs hmeta hmach hlift hnoGot
  unfold checkFnDecompiledAt at hAt
  obtain ⟨hmach, hliftEq⟩ := Bool.and_eq_true _ _ |>.mp hAt
  have hlift_eq : liftFn m hints flavor = liftFnAt m hints flavor := by
    simp only [liftFn, liftFnAt, hentryOff]
  unfold checkFnDecompiled
  rw [hlift_eq]
  simp [hmach, hliftEq]

/-- Standard SysV wrapper for `checkFnDecompiledFor_of_perBlock` returning
    `checkFnDecompiled atom m hints fn = true` directly without metavariable unification. -/
theorem checkFnDecompiled_of_perBlock {atom : CodeAtom} {m : FnMachCFG} {hints : FnHints} {fn : IRFn}
    (chunks : List (List (BitVec 8) × List (BitVec 8))) (tail : List (BitVec 8))
    (offs : List Nat)
    (hmeta : checkFnCertMeta atom m hints fn chunks tail offs = true)
    (hmach : ListForall2 (fun p b => checkFnMachBlockBytes atom.relocs p.2 b = true) chunks m.blocks)
    (hlift : ListForall2 (fun p ir => (liftFnBlockFast offs hints p.2 p.1 == some ir) = true)
      (m.blocks.zipIdx 0) fn.blocks)
    (hnoGot : m.hasGotRelocs = false := by decide)
    (hentryOff : m.entryOff = 0 := by rfl) :
    checkFnDecompiled atom m hints fn = true :=
  checkFnDecompiledFor_of_perBlock .sysv chunks tail offs hmeta hmach hlift hnoGot hentryOff

end VDec.Lift
