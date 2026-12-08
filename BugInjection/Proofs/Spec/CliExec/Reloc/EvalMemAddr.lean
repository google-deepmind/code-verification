/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import BugInjection.Proofs.Spec.CliExec.Reloc.Types

/-!
# Relocatable Memory Addressing, Tags & Register State (`Reloc.EvalMemAddr`)

Defines the `AddrLoc` spatial abstraction, `checkAccessLoc`, checked byte/register/SIMD tag
helpers, and register-update / addressing-mode combinators over `RelocState`.
-/

namespace BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemAddr

public section

set_option autoImplicit false

open Arm64 (AddrMode MemWidth Reg SimdMemSize State Width)
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux (
  FastRegs btGet btGet_btSet_ne btGet_btSet_same btGet_empty withForcedBinTree_eq
)
open Symbolic.BugInjection.Proofs.CliExec.RadixMem (FastMem)
open Symbolic.BugInjection.Proofs.CliExec.FastState (FastState)
open BugInjection.Proofs.Spec.CliExec.Reloc.Types

/-! ## `AddrLoc` Spatial Abstraction -/

@[expose] section

/-- Validated access location: either a base-space address below `BASE_VA_LIMIT` or a live
canonical non-fixed `SYS_mmap` region access at byte offset `off`. -/
inductive AddrLoc where
  | base (ea : BitVec 64)
  | region (r : Nat) (canonEa : BitVec 64) (off : Nat)
  deriving DecidableEq, Repr

end

@[expose] def AddrLoc.canonAddr : AddrLoc → BitVec 64
  | .base ea => ea
  | .region _ canonEa _ => canonEa

@[expose] def AddrLoc.realAddr (env : Nat → BitVec 64) : AddrLoc → BitVec 64
  | .base ea => ea
  | .region r _ off => env r + BitVec.ofNat 64 off

@[expose] def AddrLoc.shift (loc : AddrLoc) (k : Nat) : AddrLoc :=
  match loc with
  | .base ea => .base (ea + BitVec.ofNat 64 k)
  | .region r canonEa off => .region r (canonEa + BitVec.ofNat 64 k) (off + k)

@[expose] def AddrLoc.Valid (regions : List RegionInfo) (loc : AddrLoc) (n : Nat) : Prop :=
  match loc with
  | .base ea => ea.toNat + n ≤ BASE_VA_LIMIT
  | .region r canonEa off =>
    ∃ hr : r < regions.length,
      regions[r].live = true ∧
      canonEa = regions[r].canonBase + BitVec.ofNat 64 off ∧
      off + n ≤ regions[r].size

/-- Validate that an `n`-byte access at canonical `ea` with base-pointer provenance `bp` stays
either strictly within `[0, BASE_VA_LIMIT)` or within a single live `SYS_mmap` region. -/
@[expose] def checkAccessLoc (rm : RelocMeta) (bp : Option (Nat × BitVec 64))
    (ea : BitVec 64) (n : Nat) : Option AddrLoc :=
  match bp with
  | none =>
    if decide (ea.toNat + n ≤ BASE_VA_LIMIT) then some (.base ea) else none
  | some (r, ptrOff) =>
    match rm.regions[r]? with
    | some reg =>
      if reg.live && (reg.canonBase + ptrOff == ea) && decide (ptrOff.toNat + n ≤ reg.size) then
        some (.region r ea ptrOff.toNat)
      else none
    | none => none

theorem bv64_add_ofNat_toNat {a : BitVec 64} {k : Nat} (hlt : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem bv64_add_ofNat_add (a : BitVec 64) (n1 n2 : Nat) :
    (a + BitVec.ofNat 64 n1) + BitVec.ofNat 64 n2 = a + BitVec.ofNat 64 (n1 + n2) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]

theorem AddrLoc.Valid.mono {regions : List RegionInfo} {loc : AddrLoc} {n m : Nat}
    (h : loc.Valid regions n) (hle : m ≤ n) : loc.Valid regions m := by
  cases loc with
  | base ea => exact Nat.le_trans (Nat.add_le_add_left hle _) h
  | region r canonEa off => obtain ⟨hr, hlive, hca, hsz⟩ := h; exact ⟨hr, hlive, hca, by omega⟩

theorem AddrLoc.Valid.shift_valid {regions : List RegionInfo} {loc : AddrLoc} {n1 n2 : Nat}
    (h : loc.Valid regions (n1 + n2)) : (loc.shift n1).Valid regions n2 := by
  cases loc with
  | base ea =>
    have hbase : BASE_VA_LIMIT = 2 ^ 47 := rfl
    have h1 : ea.toNat + (n1 + n2) ≤ BASE_VA_LIMIT := h
    have hadd : (ea + BitVec.ofNat 64 n1).toNat = ea.toNat + n1 := bv64_add_ofNat_toNat (by omega)
    show (ea + BitVec.ofNat 64 n1).toNat + n2 ≤ BASE_VA_LIMIT; omega
  | region r canonEa off =>
    obtain ⟨hr, hlive, hca, hsz⟩ := h
    exact ⟨hr, hlive, by simp only [hca, bv64_add_ofNat_add], by omega⟩

theorem AddrLoc.canonAddr_shift (loc : AddrLoc) (k : Nat) :
    (loc.shift k).canonAddr = loc.canonAddr + BitVec.ofNat 64 k := by
  cases loc <;> rfl

theorem AddrLoc.realAddr_shift (env : Nat → BitVec 64) (loc : AddrLoc) (k : Nat) :
    (loc.shift k).realAddr env = loc.realAddr env + BitVec.ofNat 64 k := by
  cases loc with
  | base _ => rfl
  | region r _ off => exact (bv64_add_ofNat_add (env r) off k).symm

theorem lt_length_of_getElem?_some {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : ∃ hi : i < xs.length, xs[i] = x := by
  if hi : i < xs.length then
    rw [List.getElem?_eq_getElem hi] at h; exact ⟨hi, Option.some.inj h⟩
  else
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hi)] at h; cases h

theorem checkAccessLoc_sound {rm : RelocMeta} {env : Nat → BitVec 64}
    {bp : Option (Nat × BitVec 64)} {ea realEa : BitVec 64} {n : Nat} {loc : AddrLoc}
    (hbp : match bp with | none => realEa = ea | some (r, off) => realEa = env r + off)
    (hchk : checkAccessLoc rm bp ea n = some loc) :
    loc.canonAddr = ea ∧ loc.realAddr env = realEa ∧ loc.Valid rm.regions n := by
  cases bp with
  | none =>
    unfold checkAccessLoc at hchk; dsimp only at hchk
    cases hle : decide (ea.toNat + n ≤ BASE_VA_LIMIT)
    · rw [hle] at hchk; cases hchk
    · rw [hle] at hchk; injection hchk with hloc; subst hloc
      exact ⟨rfl, hbp.symm, show ea.toNat + n ≤ BASE_VA_LIMIT from of_decide_eq_true hle⟩
  | some p =>
    rcases p with ⟨r, ptrOff⟩
    unfold checkAccessLoc at hchk; dsimp only at hchk
    cases hreg : rm.regions[r]? with
    | none => rw [hreg] at hchk; cases hchk
    | some reg =>
      rw [hreg] at hchk; dsimp only at hchk
      cases hc : (reg.live && (reg.canonBase + ptrOff == ea) && decide (ptrOff.toNat + n ≤ reg.size))
      · rw [hc] at hchk; cases hchk
      · rw [hc] at hchk; injection hchk with hloc; subst hloc
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        obtain ⟨⟨hlive, hca⟩, hsz⟩ := hc
        obtain ⟨hr, hreg_eq⟩ := lt_length_of_getElem?_some hreg
        have hof : BitVec.ofNat 64 ptrOff.toNat = ptrOff :=
          BitVec.eq_of_toNat_eq (by simp)
        refine ⟨rfl, ?_, hr, hreg_eq ▸ hlive, ?_, hreg_eq ▸ hsz⟩
        · dsimp only [AddrLoc.realAddr]; rw [hof, hbp]
        · rw [hreg_eq, hof, hca]

/-! ## Checked Byte / Register / SIMD Tag Helpers -/

/-- Zero-truncate a `RegTag` to its low 32 bits (for `.W32` register writes). -/
@[expose] def trunc32RegTag (t : RegTag) : RegTag :=
  match t with
  | .concrete => .concrete
  | _ => RegTag.ofBytes (t.getByte 0) (t.getByte 1) (t.getByte 2) (t.getByte 3)
                        .concrete .concrete .concrete .concrete

theorem trunc32RegTag_agrees {env : Nat → BitVec 64} {vc vr : BitVec 64} {t : RegTag}
    (h : RegTag.Agrees env vc vr t) :
    RegTag.Agrees env ((vc.truncate 32).zeroExtend 64) ((vr.truncate 32).zeroExtend 64)
      (trunc32RegTag t) := by
  have hb : ∀ (v : BitVec 64) (j : Nat), j < 8 →
      bv64Byte ((v.truncate 32).zeroExtend 64) j = if j < 4 then bv64Byte v j else 0#8 := by
    intro v j hj; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [bv64Byte, BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight]
    split <;> rename_i hj4
    · simp [hi, show 8 * j + i < 32 by omega, show 8 * j + i < 64 by omega]
    · simp [hi, show ¬ (8 * j + i < 32) by omega]
  cases t with
  | concrete =>
    have heq := regTag_agrees_concrete_iff.mp h; subst heq
    exact regTag_agrees_concrete_iff.mpr rfl
  | ptr _ _ | bytes _ _ _ _ _ _ _ _ =>
    intro j hj
    dsimp only [trunc32RegTag]
    rw [regTag_ofBytes_getByte _ _ _ _ _ _ _ _ hj, hb vc j hj, hb vr j hj]
    match j with
    | 0 => simpa using h 0 (by decide)
    | 1 => simpa using h 1 (by decide)
    | 2 => simpa using h 2 (by decide)
    | 3 => simpa using h 3 (by decide)
    | 4 | 5 | 6 | 7 => simp [ByteTag.Agrees]

/-- Checked version of `readSub64ByteTag`: collapses `lane ≥ 6` of an in-bounds pointer byte
to `.concrete` only when `canonByte == 0#8`, ensuring soundness under `RelocAgrees`. -/
@[expose] def readSub64ByteTagChecked (regions : List RegionInfo) (mt : MemTags)
    (a : BitVec 64) (canonByte : BitVec 8) : ByteTag :=
  match getMemByteTag mt a with
  | .ptrByte r off lane =>
    if lane.val ≥ 6 && canonByte == 0#8 then
      match regions[r]? with
      | some reg => if decide (off.toNat < reg.size) then .concrete else .ptrByte r off lane
      | none => .ptrByte r off lane
    else .ptrByte r off lane
  | t => t

theorem readSub64ByteTagChecked_agrees {regions : List RegionInfo} {fm : FastMem}
    {env : Nat → BitVec 64} {mt : MemTags} {a : BitVec 64} {bc br : BitVec 8}
    (henv : EnvValid regions fm env)
    (hag : ByteTag.Agrees env bc br (getMemByteTag mt a)) :
    ByteTag.Agrees env bc br (readSub64ByteTagChecked regions mt a bc) := by
  unfold readSub64ByteTagChecked
  cases ht : getMemByteTag mt a with
  | concrete | masked _ => rw [ht] at hag; exact hag
  | ptrByte r off lane =>
    rw [ht] at hag; dsimp only; split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      cases hreg : regions[r]? with
      | none => exact hag
      | some reg =>
        dsimp only; split
        · rename_i hoff
          obtain ⟨hr, hreg_eq⟩ := lt_length_of_getElem?_some hreg
          have hoff_lt : off.toNat < regions[r].size := hreg_eq ▸ of_decide_eq_true hoff
          have hbnd := henv.bounds r hr; have hlim : Arm64.USER_VA_LIMIT = 2 ^ 48 := rfl
          have hsum_lt : (env r + off).toNat < 2 ^ 48 := by
            rw [BitVec.toNat_add, Nat.mod_eq_of_lt] <;> omega
          have hlane67 : lane.val = 6 ∨ lane.val = 7 := by have := lane.isLt; omega
          have hreal0 : br = 0#8 := hag.trans (bv64Byte_zero_hi_of_lt_2_48 hsum_lt hlane67)
          simp [ByteTag.Agrees, hreal0, hcond.2]
        · exact hag
    · exact hag

/-- Slow per-byte fallback for `readMemRegTagChecked`. -/
@[expose] def readMemRegTagCheckedSlow (regions : List RegionInfo) (mt : MemTags)
    (ea : BitVec 64) (n : Nat) (canonVal : BitVec 64) : RegTag :=
  match n with
  | 1 =>
    match readSub64ByteTagChecked regions mt ea (bv64Byte canonVal 0) with
    | .concrete => .concrete
    | b0 => .bytes b0 .concrete .concrete .concrete .concrete .concrete .concrete .concrete
  | 2 =>
    RegTag.ofBytes
      (readSub64ByteTagChecked regions mt ea (bv64Byte canonVal 0))
      (readSub64ByteTagChecked regions mt (ea + 1#64) (bv64Byte canonVal 1))
      .concrete .concrete .concrete .concrete .concrete .concrete
  | 4 =>
    RegTag.ofBytes
      (readSub64ByteTagChecked regions mt ea (bv64Byte canonVal 0))
      (readSub64ByteTagChecked regions mt (ea + 1#64) (bv64Byte canonVal 1))
      (readSub64ByteTagChecked regions mt (ea + 2#64) (bv64Byte canonVal 2))
      (readSub64ByteTagChecked regions mt (ea + 3#64) (bv64Byte canonVal 3))
      .concrete .concrete .concrete .concrete
  | 8 =>
    RegTag.ofBytes
      (getMemByteTag mt ea) (getMemByteTag mt (ea + 1#64))
      (getMemByteTag mt (ea + 2#64)) (getMemByteTag mt (ea + 3#64))
      (getMemByteTag mt (ea + 4#64)) (getMemByteTag mt (ea + 5#64))
      (getMemByteTag mt (ea + 6#64)) (getMemByteTag mt (ea + 7#64))
  | _ => .concrete

/-- Read `n` bytes (`1, 2, 4, 8`) of memory tags into a normalized `RegTag`, short-circuiting on
untagged single-cache-line accesses with a single `btGet 58` lookup. -/
@[expose] def readMemRegTagChecked (regions : List RegionInfo) (mt : MemTags)
    (ea : BitVec 64) (n : Nat) (canonVal : BitVec 64) : RegTag :=
  if Nat.ble (ea.toNat % 64 + n) 64 then
    match btGet 58 mt (ea.toNat / 64) with
    | none => .concrete
    | some _ => readMemRegTagCheckedSlow regions mt ea n canonVal
  else readMemRegTagCheckedSlow regions mt ea n canonVal

theorem readMemRegTagChecked_eq_slow (regions : List RegionInfo) (mt : MemTags)
    (ea : BitVec 64) (n : Nat) (canonVal : BitVec 64) :
    readMemRegTagChecked regions mt ea n canonVal =
      readMemRegTagCheckedSlow regions mt ea n canonVal := by
  unfold readMemRegTagChecked
  cases hble : Nat.ble (ea.toNat % 64 + n) 64
  · rfl
  · simp only [↓reduceIte]
    cases hget : btGet 58 mt (ea.toNat / 64) with
    | some _ => rfl
    | none =>
      have hle : ea.toNat % 64 + n ≤ 64 := Nat.le_of_ble_eq_true hble
      have hbyte : ∀ k : Nat, k < n → getMemByteTag mt (ea + BitVec.ofNat 64 k) = .concrete := by
        intro k hk
        have hea_lt : ea.toNat + k < 2 ^ 64 := by have := ea.isLt; omega
        have hadd : (ea + BitVec.ofNat 64 k).toNat = ea.toNat + k := bv64_add_ofNat_toNat hea_lt
        have hdiv : (ea + BitVec.ofNat 64 k).toNat / 64 = ea.toNat / 64 := by omega
        simp only [getMemByteTag, hdiv, hget]
      have hsub : ∀ (k : Nat) (b : BitVec 8), k < n →
          readSub64ByteTagChecked regions mt (ea + BitVec.ofNat 64 k) b = .concrete := by
        intro k b hk
        simp [readSub64ByteTagChecked, hbyte k hk]
      have hb0 : 0 < n → getMemByteTag mt ea = .concrete := fun h => by
        simpa using hbyte 0 h
      have hs0 : ∀ b, 0 < n → readSub64ByteTagChecked regions mt ea b = .concrete := fun b h => by
        simpa using hsub 0 b h
      unfold readMemRegTagCheckedSlow
      match n with
      | 1 => simp [hs0 _ (by omega)]
      | 2 => simp [hs0 _ (by omega), hsub 1 _ (by omega), RegTag.ofBytes]
      | 4 => simp [hs0 _ (by omega), hsub 1 _ (by omega), hsub 2 _ (by omega), hsub 3 _ (by omega), RegTag.ofBytes]
      | 8 =>
        simp [hb0 (by omega), hbyte 1 (by omega), hbyte 2 (by omega), hbyte 3 (by omega),
          hbyte 4 (by omega), hbyte 5 (by omega), hbyte 6 (by omega), hbyte 7 (by omega), RegTag.ofBytes]
      | 0 | 3 | 5 | 6 | 7 | _ + 9 => rfl

@[expose] def readSimdMemVRegTagChecked (regions : List RegionInfo) (mt : MemTags)
    (ea : BitVec 64) (sz : SimdMemSize) (canonVal : BitVec 128) : VRegTag :=
  match sz with
  | .B8   => VRegTag.mkNorm (readMemRegTagChecked regions mt ea 1 (canonVal.truncate 64)) .concrete
  | .H16  => VRegTag.mkNorm (readMemRegTagChecked regions mt ea 2 (canonVal.truncate 64)) .concrete
  | .S32  => VRegTag.mkNorm (readMemRegTagChecked regions mt ea 4 (canonVal.truncate 64)) .concrete
  | .D64  => VRegTag.mkNorm (readMemRegTagChecked regions mt ea 8 (canonVal.truncate 64)) .concrete
  | .Q128 =>
    VRegTag.mkNorm
      (readMemRegTagChecked regions mt ea 8 (canonVal.truncate 64))
      (readMemRegTagChecked regions mt (ea + 8#64) 8 ((canonVal >>> 64).truncate 64))

@[expose] def writeSimdMemVRegTag (mt : MemTags) (ea : BitVec 64) (sz : SimdMemSize)
    (vt : VRegTag) : MemTags :=
  match sz with
  | .B8   => writeMemRegTag mt ea 1 vt.lo
  | .H16  => writeMemRegTag mt ea 2 vt.lo
  | .S32  => writeMemRegTag mt ea 4 vt.lo
  | .D64  => writeMemRegTag mt ea 8 vt.lo
  | .Q128 => writeMemRegTag (writeMemRegTag mt ea 8 vt.lo) (ea + 8#64) 8 vt.hi

@[expose] def allConcreteVRegTags (rm : RelocMeta) : BitVec 5 → Nat → Bool
  | _, 0 => true
  | vt, k + 1 => (getVRegTag rm vt == .concrete) && allConcreteVRegTags rm (vt + 1#5) k

theorem allConcreteMemTags_get {mt : MemTags} {ea : BitVec 64} :
    ∀ {n : Nat}, allConcreteMemTags mt ea n = true →
      ∀ k < n, getMemByteTag mt (ea + BitVec.ofNat 64 k) = .concrete
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, hall, k, hk => by
    simp only [allConcreteMemTags, Bool.and_eq_true, beq_iff_eq] at hall
    cases k with
    | zero => simpa using hall.1
    | succ k' =>
      have h1 : ea + BitVec.ofNat 64 (k' + 1) = (ea + 1#64) + BitVec.ofNat 64 k' := by
        rw [bv64_add_ofNat_add, Nat.add_comm 1 k']
      rw [h1]; exact allConcreteMemTags_get hall.2 k' (by omega)

theorem allConcreteVRegTags_get {rm : RelocMeta} :
    ∀ {vt : BitVec 5} {n : Nat}, allConcreteVRegTags rm vt n = true →
      ∀ k < n, getVRegTag rm (vt + BitVec.ofNat 5 k) = .concrete
  | _, 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | vt, n + 1, hall, k, hk => by
    simp only [allConcreteVRegTags, Bool.and_eq_true, beq_iff_eq] at hall
    cases k with
    | zero => simpa using hall.1
    | succ k' =>
      have h1 : vt + BitVec.ofNat 5 (k' + 1) = (vt + 1#5) + BitVec.ofNat 5 k' := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [h1]; exact allConcreteVRegTags_get hall.2 k' (by omega)

theorem clearMemTagsLoop_add (mt : MemTags) (ea : BitVec 64) :
    ∀ (n1 n2 : Nat),
      clearMemTagsLoop (clearMemTagsLoop mt ea n1) (ea + BitVec.ofNat 64 n1) n2 =
        clearMemTagsLoop mt ea (n1 + n2)
  | 0, _ => by simp [clearMemTagsLoop]
  | n1 + 1, n2 => by
    have hadd : n1 + 1 + n2 = (n1 + n2) + 1 := by omega
    have hea : ea + BitVec.ofNat 64 (n1 + 1) = (ea + 1#64) + BitVec.ofNat 64 n1 := by
      rw [bv64_add_ofNat_add, Nat.add_comm 1 n1]
    rw [hadd, clearMemTagsLoop, clearMemTagsLoop, hea]
    exact clearMemTagsLoop_add (setMemByteTag mt ea .concrete) (ea + 1#64) n1 n2

theorem getMemByteTag_clearMemTagLine64 (mt : MemTags) (lineIdx : Nat) (hli : lineIdx < 2 ^ 58)
    (a : BitVec 64) :
    getMemByteTag (clearMemTagLine64 mt lineIdx) a =
      if a.toNat / 64 = lineIdx then .concrete else getMemByteTag mt a := by
  have hha : a.toNat / 64 < 2 ^ 58 := by have := a.isLt; omega
  unfold clearMemTagLine64
  cases hget : btGet 58 mt lineIdx with
  | none =>
    by_cases hidx : a.toNat / 64 = lineIdx
    · simp [getMemByteTag, hidx, hget]
    · simp [hidx]
  | some _ =>
    dsimp only; rw [withForcedBinTree_eq]
    by_cases hidx : a.toNat / 64 = lineIdx
    · simp [getMemByteTag, hidx, btGet_btSet_same 58 _ mt _ hli, btGet_empty]
    · simp [getMemByteTag, hidx, btGet_btSet_ne 58 lineIdx (a.toNat / 64) mt _ hli hha (Ne.symm hidx)]

/-! ## `RelocState` Register & Addressing-Mode Helpers -/

theorem readReg64_agrees {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) (r : Reg) :
    RegTag.Agrees env (st.fs.readReg64 r) (s.readReg64 r) (getGprTag st.rm r) := by
  cases r with
  | sp => exact regTag_agrees_concrete_iff.mpr hag.sp.symm
  | xzr => exact regTag_agrees_concrete_iff.mpr rfl
  | gpr idx =>
    by_cases h31 : idx = 31#5
    · subst h31; simp [FastState.readReg64, Arm64.CpuState.readReg64, getGprTag, regTag_agrees_concrete_iff]
    · have hb : (idx == 31#5) = false := beq_false_of_ne h31
      have h1 : st.fs.readReg64 (.gpr idx) = st.fs.regs.readGpr idx := by simp [FastState.readReg64, hb]
      rw [h1]; exact hag.gprAgrees idx h31

theorem readReg64_eq_of_concrete {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {r : Reg} (hc : getGprTag st.rm r = .concrete) :
    s.readReg64 r = st.fs.readReg64 r := by
  have h := readReg64_agrees hag r; rw [hc] at h; exact regTag_agrees_concrete_iff.mp h

theorem readVReg128_eq_of_concrete {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {idx : BitVec 5} (hc : getVRegTag st.rm idx = .concrete) :
    s.readVReg128 idx = st.fs.readVReg128 idx := by
  have h := hag.vregAgrees idx; rw [hc] at h; exact vregTag_agrees_concrete_iff.mp h

theorem checkRegSPAligned_eq {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) (r : Reg) :
    (match r with | .sp => (st.fs.sp &&& 0b1111#64) == 0#64 | _ => true) =
      Arm64.checkRegSPAligned s r := by
  cases r <;> simp [Arm64.checkRegSPAligned, Arm64.CpuState.spAligned, hag.sp]

theorem checkAddrSPAligned_eq {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) (addr : AddrMode) :
    (match addr.baseReg with | .sp => (st.fs.sp &&& 0b1111#64) == 0#64 | _ => true) =
      Arm64.checkAddrSPAligned s addr :=
  checkRegSPAligned_eq hag addr.baseReg

@[expose] def relocAdvancePC (st : RelocState) : RelocState :=
  { st with fs := st.fs.advancePC }

theorem relocAdvancePC_agrees {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) :
    RelocAgrees (relocAdvancePC st) env s.advancePC := by
  rcases st with ⟨⟨rg, sp, pc, ps, m, tp, fp, bs, bk, ph, ffs, ex, tr, sst, sg⟩, rm⟩
  have hpc : pc = s.pc := hag.pc
  dsimp only [relocAdvancePC, FastState.advancePC, FastState.setPC]
  cases h : (pc + 4#64).toNat with
  | zero =>
    have h0 : 0#64 = s.pc + 4#64 := (BitVec.eq_of_toNat_eq (hpc ▸ h)).symm
    exact { hag with pc := h0 }
  | succ k =>
    have hlt : k + 1 < 2 ^ 64 := by have := (pc + 4#64).isLt; omega
    have hk : BitVec.ofNat 64 (Nat.succ k) = s.pc + 4#64 :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, ← hpc, h])
    exact { hag with pc := hk }

private theorem memAgrees_of_rm_eq {rm1 rm2 : RelocMeta} {fm : FastMem} {env : Nat → BitVec 64}
    {m : Arm64.Memory} (hreg : rm2.regions = rm1.regions) (hmt : rm2.memTags = rm1.memTags)
    (hma : RelocMemAgrees rm1 fm env m) : RelocMemAgrees rm2 fm env m := by
  rcases rm1 with ⟨_, _, _, _, _⟩; rcases rm2 with ⟨_, _, _, _, _⟩
  dsimp only at hreg hmt; subst hreg hmt
  exact { live_region := hma.live_region, non_region_base := hma.non_region_base,
          non_region_upper := hma.non_region_upper }

@[expose] def relocWriteReg64 (st : RelocState) (r : Reg) (val : BitVec 64) (t : RegTag) :
    Option RelocState :=
  match r with
  | .sp => match t with | .concrete => some { fs := st.fs.writeReg64 .sp val, rm := st.rm } | _ => none
  | _ => some { fs := st.fs.writeReg64 r val, rm := setGprTag st.rm r t }

theorem relocWriteReg64_agrees {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) (r : Reg) {vc vr : BitVec 64} {t : RegTag}
    (ht : RegTag.Agrees env vc vr t) (hw : relocWriteReg64 st r vc t = some st') :
    RelocAgrees st' env (s.writeReg64 r vr) := by
  cases r with
  | xzr =>
    injection hw with hw; subst hw
    simpa [FastState.writeReg64, setGprTag, Arm64.CpuState.writeReg64] using hag
  | sp =>
    cases t with
    | ptr _ _ | bytes _ _ _ _ _ _ _ _ => cases hw
    | concrete =>
      injection hw with hw; subst hw
      have heq := regTag_agrees_concrete_iff.mp ht; subst heq
      rcases st with ⟨⟨rg, sp, pc, ps, m, tp, fp, bs, bk, ph, ffs, ex, tr, sst, sg⟩, rm⟩
      dsimp only [FastState.writeReg64]
      cases h : vr.toNat with
      | zero => exact { hag with sp := (BitVec.eq_of_toNat_eq h).symm }
      | succ k =>
        have hlt : k + 1 < 2 ^ 64 := by have := vr.isLt; omega
        exact { hag with sp := BitVec.eq_of_toNat_eq (by
          change (BitVec.ofNat 64 (k + 1)).toNat = vr.toNat
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, h]) }
  | gpr idx =>
    injection hw with hw; subst hw
    by_cases h31 : idx = 31#5
    · subst h31; simpa [FastState.writeReg64, setGprTag, Arm64.CpuState.writeReg64] using hag
    · have hb : (idx == 31#5) = false := beq_false_of_ne h31
      rcases st with ⟨⟨rg, sp, pc, ps, m, tp, fp, bs, bk, ph, ffs, ex, tr, sst, sg⟩, rm⟩
      have hrm : (setGprTag rm (.gpr idx) t).regions = rm.regions ∧
          (setGprTag rm (.gpr idx) t).nextCanonBase = rm.nextCanonBase ∧
          (setGprTag rm (.gpr idx) t).memTags = rm.memTags ∧
          (setGprTag rm (.gpr idx) t).vregTags = rm.vregTags := by
        unfold setGprTag; simp only [hb, Bool.false_eq_true, ↓reduceIte]
        cases t <;> (try cases btGet 5 rm.gprTags idx.toNat) <;>
          (try (rename_i x; cases x)) <;> simp
      obtain ⟨hreg, hncb, hmt, hvt⟩ := hrm
      have hfr : rg.Agrees ⟨rg.readGpr⟩ ⟨rg.readVReg⟩ := ⟨fun _ => rfl, fun _ => rfl⟩
      have hwg_ag := FastRegs.writeGpr_agrees hfr idx vc
      have hwg : FastState.writeReg64 ⟨rg, sp, pc, ps, m, tp, fp, bs, bk, ph, ffs, ex, tr, sst, sg⟩
          (.gpr idx) vc = ⟨rg.writeGpr idx vc, sp, pc, ps, m, tp, fp, bs, bk, ph, ffs, ex, tr, sst, sg⟩ := by
        simp [FastState.writeReg64, hb]
      rw [hwg]
      exact { hag with
        regionsValid := hreg ▸ hncb ▸ hag.regionsValid
        envValid := hreg ▸ hag.envValid, canonValid := hreg ▸ hag.canonValid
        memAgrees := memAgrees_of_rm_eq hreg hmt hag.memAgrees
        gprAgrees := fun j hj => by
          rw [FastRegs.readGpr_eq hwg_ag j]
          by_cases hjeq : j = idx
          · subst hjeq
            have htg : getGprTag (setGprTag rm (.gpr j) t) (.gpr j) = t := by
              rw [setGprTag_getGprTag_same]; simp [hb]
            rw [htg]; simpa [Arm64.RegFile.write, Arm64.RegFile.read, Arm64.CpuState.writeReg64,
              Arm64.CpuState.readReg64, hb] using ht
          · have hne : Reg.gpr idx ≠ Reg.gpr j := fun h => hjeq (Reg.gpr.inj h).symm
            rw [setGprTag_getGprTag_ne rm hne t]
            simpa [Arm64.RegFile.write, Arm64.RegFile.read, Arm64.CpuState.writeReg64,
              Arm64.CpuState.readReg64, hb, beq_false_of_ne hj, hjeq] using hag.gprAgrees j hj
        vregAgrees := fun j => by
          rw [FastRegs.readVReg_eq hwg_ag j]
          have htg : getVRegTag (setGprTag rm (.gpr idx) t) j = getVRegTag rm j := by
            simp [getVRegTag, hvt]
          rw [htg]; simpa [Arm64.VRegFile.read, Arm64.CpuState.writeReg64,
            Arm64.CpuState.readVReg128, hb] using hag.vregAgrees j }

@[expose] def relocWriteReg (st : RelocState) (w : Width) (r : Reg) (val : BitVec 64)
    (t : RegTag) : Option RelocState :=
  match w with
  | .W64 => relocWriteReg64 st r val t
  | .W32 => relocWriteReg64 st r ((val.truncate 32).zeroExtend 64) (trunc32RegTag t)

theorem relocWriteReg_agrees {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) (w : Width) (r : Reg) {vc vr : BitVec 64} {t : RegTag}
    (ht : RegTag.Agrees env vc vr t) (hw : relocWriteReg st w r vc t = some st') :
    RelocAgrees st' env (s.writeReg w r vr) := by
  cases w with
  | W64 => exact relocWriteReg64_agrees hag r ht hw
  | W32 => exact relocWriteReg64_agrees hag r (trunc32RegTag_agrees ht) hw

@[expose] def relocWriteVReg128 (st : RelocState) (idx : BitVec 5) (val : BitVec 128)
    (t : VRegTag) : RelocState :=
  { fs := st.fs.writeVReg128 idx val, rm := setVRegTag st.rm idx t }

theorem relocWriteVReg128_agrees {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) (idx : BitVec 5) {vc vr : BitVec 128} {t : VRegTag}
    (ht : VRegTag.Agrees env vc vr t) :
    RelocAgrees (relocWriteVReg128 st idx vc t) env (s.writeVReg128 idx vr) := by
  rcases st with ⟨⟨rg, sp, pc, ps, m, tp, fp, bs, bk, ph, ffs, ex, tr, sst, sg⟩, rm⟩
  have hrm : (setVRegTag rm idx t).regions = rm.regions ∧
      (setVRegTag rm idx t).nextCanonBase = rm.nextCanonBase ∧
      (setVRegTag rm idx t).memTags = rm.memTags ∧
      (setVRegTag rm idx t).gprTags = rm.gprTags := by
    unfold setVRegTag
    cases t <;> (try cases btGet 5 rm.vregTags idx.toNat) <;>
      (try (rename_i x; cases x)) <;> simp
  obtain ⟨hreg, hncb, hmt, hgt⟩ := hrm
  have hfr : rg.Agrees ⟨rg.readGpr⟩ ⟨rg.readVReg⟩ := ⟨fun _ => rfl, fun _ => rfl⟩
  have hwv_ag := FastRegs.writeVReg_agrees hfr idx vc
  exact { hag with
    regionsValid := hreg ▸ hncb ▸ hag.regionsValid
    envValid := hreg ▸ hag.envValid, canonValid := hreg ▸ hag.canonValid
    memAgrees := memAgrees_of_rm_eq hreg hmt hag.memAgrees
    gprAgrees := fun j hj => by
      have htg : getGprTag (setVRegTag rm idx t) (.gpr j) = getGprTag rm (.gpr j) := by
        simp [getGprTag, hgt]
      dsimp only [relocWriteVReg128, FastState.writeVReg128]
      rw [htg, FastRegs.readGpr_eq hwv_ag j]; exact hag.gprAgrees j hj
    vregAgrees := fun j => by
      dsimp only [relocWriteVReg128, FastState.writeVReg128]
      rw [FastRegs.readVReg_eq hwv_ag j]
      by_cases hjeq : j = idx
      · subst hjeq; rw [setVRegTag_getVRegTag_same]
        simpa [Arm64.VRegFile.write, Arm64.VRegFile.read, Arm64.CpuState.writeVReg128,
          Arm64.CpuState.readVReg128] using ht
      · rw [setVRegTag_getVRegTag_ne rm (Ne.symm hjeq) t]
        simpa [Arm64.VRegFile.write, Arm64.VRegFile.read, Arm64.CpuState.writeVReg128,
          Arm64.CpuState.readVReg128, hjeq] using hag.vregAgrees j }

@[expose] def WbAgrees (env : Nat → BitVec 64)
    (wb : Option (Reg × BitVec 64 × RegTag)) (wbS : Option (Reg × BitVec 64)) : Prop :=
  match wb, wbS with
  | none, none => True
  | some (b1, vc, t), some (b2, vr) => b1 = b2 ∧ RegTag.Agrees env vc vr t
  | _, _ => False

@[expose] def relocApplyWriteback (st : RelocState)
    (wb : Option (Reg × BitVec 64 × RegTag)) : Option RelocState :=
  match wb with
  | none => some st
  | some (base, newBase, wbTag) => relocWriteReg64 st base newBase wbTag

theorem relocApplyWriteback_agrees {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s)
    {wb : Option (Reg × BitVec 64 × RegTag)} {wbS : Option (Reg × BitVec 64)}
    (hwb : WbAgrees env wb wbS) (happ : relocApplyWriteback st wb = some st') :
    RelocAgrees st' env (match wbS with | some (b, nb) => s.writeReg64 b nb | none => s) := by
  cases wb with
  | none => cases wbS with | none => injection happ with h; subst h; exact hag | some _ => exact False.elim hwb
  | some p =>
    rcases p with ⟨b1, vc, t⟩
    cases wbS with
    | none => exact False.elim hwb
    | some q => rcases q with ⟨b2, vr⟩; obtain ⟨rfl, ht⟩ := hwb; exact relocWriteReg64_agrees hag b1 ht happ

@[expose] def relocRegPtr (st : RelocState) (rn : Reg) :
    Option (BitVec 64 × Option (Nat × BitVec 64)) :=
  let ea := st.fs.readReg64 rn
  match getGprTag st.rm rn with
  | .concrete => some (ea, none)
  | t => match RegTag.asWholePtr st.rm.regions ea t with | some ro => some (ea, some ro) | none => none

theorem relocRegPtr_sound {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {rn : Reg} {ea : BitVec 64} {bp : Option (Nat × BitVec 64)}
    (h : relocRegPtr st rn = some (ea, bp)) :
    ea = st.fs.readReg64 rn ∧
    (match bp with | none => s.readReg64 rn = ea | some (r, off) => s.readReg64 rn = env r + off) := by
  unfold relocRegPtr at h; dsimp only at h
  cases ht : getGprTag st.rm rn with
  | concrete =>
    rw [ht] at h; dsimp only at h; injection h with h; injection h with h1 h2; subst h1 h2
    exact ⟨rfl, readReg64_eq_of_concrete hag ht⟩
  | ptr _ _ | bytes _ _ _ _ _ _ _ _ =>
    rw [ht] at h; dsimp only at h
    cases hwp : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rn) (getGprTag st.rm rn) with
    | none => rw [ht] at hwp; rw [hwp] at h; cases h
    | some ro =>
      rw [ht] at hwp; rw [hwp] at h
      injection h with h; injection h with h1 h2; subst h1 h2
      have hrg := readReg64_agrees hag rn; rw [ht] at hrg
      exact ⟨rfl, asWholePtr_sound hag.envValid hrg hwp⟩

end

end BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemAddr
