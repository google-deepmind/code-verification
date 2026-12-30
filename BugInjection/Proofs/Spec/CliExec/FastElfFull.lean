/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Process.FastElf
public import ProofLib.Core.FastExec.FastSegRegion
public import BugInjection.Proofs.Spec.CliExec.FastElfSymtab
public meta import Lean
public meta import Arm64.Trusted.Process.Loader
public meta import Arm64.Trusted.Surface.IncludeBytes

/-!
# Descriptor-Based `ElfImage.parse` Fast Checker, `elf_image%`, and `elab_mutant_parse_certs`

Verifies `ElfImage.parse bytes = .ok img` via `AtomSep.Process.fastCheckElfDesc` (header, program
headers, well-formedness, and `.symtab`/`.strtab` bounds without materializing symbol strings)
paired with chunked zero-allocation monomorphic `BitVec 8` segment-byte matchers so Lean's kernel
destroys its `m_whnf` cache between independent 256 KiB certificate theorems (keeping peak RSS near
the single-pass import + drop floor, well below CI's `-M 16384` ceiling). Also provides the
untrusted `elf_image% "<relpath>"` term elaborator and `elab_mutant_parse_certs` command elaborator.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.CliExec.FastElfFull

open Arm64 Arm64.Process AtomSep.Process
open ProofLib.Core.FastExec (ByteTree Chunk8 FastRegion takeBytesTree takeBytesTree_matches)
open CryptoVerification.SignalSession (CliElfAddrs resolveCliElfAddrs)
open Symbolic.BugInjection.Proofs.CliExec.FastElfSymtab
  (parse_symbols_eq_of_parse fastCheckCliElfAddrsSymtab fastCheckCliElfAddrsSymtabAt
   fastCheckCliElfAddrsSymtabWith resolveCliElfAddrs_of_fastCheck
   resolveCliElfAddrs_of_fastCheckAt resolveCliElfAddrs_of_fastCheckWith)

/-! ## 1. Symbolic `.symtab` Projection (`parseSymbolsOrEmpty`) -/

/-- Extract the parsed `.symtab` symbol list of `bytes` (or `[]` on parse error).
Uses `Classical.choose` so Lean's kernel WHNF stops immediately at `Classical.choice` instead of
unfolding `parseSymtab` / `List.length` on `bytes` during definitional-equality checks (`rfl`). -/
def parseSymbolsOrEmpty (bytes : List (BitVec 8)) : List (String × BitVec 64) :=
  letI := Classical.propDecidable
  if h : ∃ syms : List (String × BitVec 64),
      parseSymtab bytes bytes.length (listReadU64LE bytes 40)
        (listReadU16LE bytes 58) (listReadU16LE bytes 60) = .ok syms then
    Classical.choose h
  else
    []

private theorem parseSymbolsOrEmpty_eq_of_ok {bytes : List (BitVec 8)}
    {syms : List (String × BitVec 64)}
    (h : parseSymtab bytes bytes.length (listReadU64LE bytes 40)
      (listReadU16LE bytes 58) (listReadU16LE bytes 60) = .ok syms) :
    parseSymbolsOrEmpty bytes = syms := by
  unfold parseSymbolsOrEmpty
  have hex : ∃ s : List (String × BitVec 64),
      parseSymtab bytes bytes.length (listReadU64LE bytes 40)
        (listReadU16LE bytes 58) (listReadU16LE bytes 60) = .ok s := ⟨syms, h⟩
  simp only [hex, ↓reduceDIte]
  exact Except.ok.inj ((Classical.choose_spec hex).symm.trans h)

/-! ## 2. Closed-Lambda Monomorphic `BitVec 8` Prefix & Zero-Padding Matchers -/

/-- Continuation-passing lockstep comparator on two `List (BitVec 8)` streams (`k` first so
`pairEqB step := fun k => step (step k)` allocates zero intermediate lambdas). -/
abbrev EqBytesStep :=
  (List (BitVec 8) → List (BitVec 8) → Bool) → List (BitVec 8) → List (BitVec 8) → Bool

/-- Continuation-passing zero-byte comparator on one `List (BitVec 8)` stream. -/
abbrev ZeroBytesStep :=
  (List (BitVec 8) → Bool) → List (BitVec 8) → Bool

/-- Closed-lambda 1-byte lockstep comparator (`has_loose_bvars() == false` in every `List.rec`). -/
def eq1B : EqBytesStep :=
  fun k rs fs =>
    @List.rec (BitVec 8)
      (fun _ => List (BitVec 8) → (List (BitVec 8) → List (BitVec 8) → Bool) → Bool)
      (fun _ _ => false)
      (fun b rs' _ fs k =>
        @List.rec (BitVec 8)
          (fun _ => BitVec 8 → List (BitVec 8) → (List (BitVec 8) → List (BitVec 8) → Bool) → Bool)
          (fun _ _ _ => false)
          (fun x fs' _ b rs' k =>
            @Bool.rec (fun _ => Bool) false (k rs' fs') (Nat.beq b.toFin.val x.toFin.val))
          fs b rs' k)
      rs fs k

def pairEqB (step : EqBytesStep) : EqBytesStep :=
  fun k => step (step k)

def eq2B     : EqBytesStep := pairEqB eq1B
def eq4B     : EqBytesStep := pairEqB eq2B
def eq8B     : EqBytesStep := pairEqB eq4B
def eq16B    : EqBytesStep := pairEqB eq8B
def eq32B    : EqBytesStep := pairEqB eq16B
def eq64B    : EqBytesStep := pairEqB eq32B
def eq128B   : EqBytesStep := pairEqB eq64B
def eq256B   : EqBytesStep := pairEqB eq128B
def eq512B   : EqBytesStep := pairEqB eq256B
def eq1024B  : EqBytesStep := pairEqB eq512B
def eq2048B  : EqBytesStep := pairEqB eq1024B
def eq4096B  : EqBytesStep := pairEqB eq2048B
def eq8192B  : EqBytesStep := pairEqB eq4096B
def eq16384B : EqBytesStep := pairEqB eq8192B
def eq32768B : EqBytesStep := pairEqB eq16384B
def eq65536B : EqBytesStep := pairEqB eq32768B

def iterEqB (step : EqBytesStep) : Nat → EqBytesStep :=
  @Nat.rec (fun _ => EqBytesStep)
    (fun k => k)
    (fun _ ih k => step (ih k))

/-- Closed-lambda 1-byte zero check (`has_loose_bvars() == false` in `List.rec`). -/
def zero1B : ZeroBytesStep :=
  fun k rs =>
    @List.rec (BitVec 8)
      (fun _ => (List (BitVec 8) → Bool) → Bool)
      (fun _ => false)
      (fun b rs' _ k =>
        @Bool.rec (fun _ => Bool) false (k rs') (Nat.beq b.toFin.val 0))
      rs k

def pairZeroB (step : ZeroBytesStep) : ZeroBytesStep :=
  fun k => step (step k)

def zero2B    : ZeroBytesStep := pairZeroB zero1B
def zero4B    : ZeroBytesStep := pairZeroB zero2B
def zero8B    : ZeroBytesStep := pairZeroB zero4B
def zero16B   : ZeroBytesStep := pairZeroB zero8B
def zero32B   : ZeroBytesStep := pairZeroB zero16B
def zero64B   : ZeroBytesStep := pairZeroB zero32B
def zero128B  : ZeroBytesStep := pairZeroB zero64B
def zero256B  : ZeroBytesStep := pairZeroB zero128B
def zero512B  : ZeroBytesStep := pairZeroB zero256B
def zero1024B : ZeroBytesStep := pairZeroB zero512B
def zero2048B : ZeroBytesStep := pairZeroB zero1024B
def zero4096B : ZeroBytesStep := pairZeroB zero2048B

def iterZeroB (step : ZeroBytesStep) : Nat → ZeroBytesStep :=
  @Nat.rec (fun _ => ZeroBytesStep)
    (fun k => k)
    (fun _ ih k => step (ih k))

def isNilBytes (xs : List (BitVec 8)) : Bool :=
  @List.rec (BitVec 8) (fun _ => Bool) true (fun _ _ _ => false) xs

/-- Verify `rs = List.replicate n 0#8` without allocating `List.replicate`. -/
def fastMatchZerosExact (n : Nat) (rs : List (BitVec 8)) : Bool :=
  iterZeroB zero4096B (n / 4096)
    (iterZeroB zero256B ((n % 4096) / 256)
      (iterZeroB zero16B (((n % 4096) % 256) / 16)
        (iterZeroB zero1B (((n % 4096) % 256) % 16) isNilBytes))) rs

/-- Verify `rBytes.take len = fileRem.take len` and invoke `k` on the tails. -/
def fastEqPrefixCont (len : Nat) (k : List (BitVec 8) → List (BitVec 8) → Bool)
    (rBytes fileRem : List (BitVec 8)) : Bool :=
  iterEqB eq65536B (len / 65536)
    (iterEqB eq4096B ((len % 65536) / 4096)
      (iterEqB eq256B (((len % 65536) % 4096) / 256)
        (iterEqB eq16B ((((len % 65536) % 4096) % 256) / 16)
          (iterEqB eq1B ((((len % 65536) % 4096) % 256) % 16) k)))) rBytes fileRem

/-- Verify `rBytes = fileRem.take fileLen ++ List.replicate padLen 0#8` in one lockstep pass. -/
def fastMatchSegBytes (fileRem rBytes : List (BitVec 8)) (fileLen padLen : Nat) : Bool :=
  fastEqPrefixCont fileLen (fun rTail _ => fastMatchZerosExact padLen rTail) rBytes fileRem

/-- Verify one slice `[segOff, segOff + len)` of `rBytes` equals `[fileOff, fileOff + len)` of
`bytes` (used by independent chunk theorems so Lean frees `m_whnf` between 256 KiB slices). -/
def fastMatchSliceAt (bytes rBytes : List (BitVec 8)) (fileOff segOff len : Nat) : Bool :=
  withList (fastDropBytes fileOff bytes) fun fRem =>
  withList (fastDropBytes segOff rBytes) fun rRem =>
  fastEqPrefixCont len (fun _ _ => true) rRem fRem

/-- Verify the final slice `[segOff, segOff + len)` of `rBytes` equals `[fileOff, fileOff + len)`
of `bytes` followed by `padLen` trailing zero bytes and end-of-list. -/
def fastMatchSliceAndPadAt (bytes rBytes : List (BitVec 8))
    (fileOff segOff len padLen : Nat) : Bool :=
  withList (fastDropBytes fileOff bytes) fun fRem =>
  withList (fastDropBytes segOff rBytes) fun rRem =>
  fastMatchSegBytes fRem rRem len padLen

/-- Project the byte list of the `i`-th region in `rs` (reduces in `i + 2` steps without touching
other segments). -/
def segBytesAt : Nat → List Snapshot.Region → List (BitVec 8)
  | 0, r :: _ => r.bytes
  | n + 1, _ :: rs => segBytesAt n rs
  | _, [] => []

/-- Check scalar metadata (`start`, `perm`, `nonAnonLen`) of the `i`-th region against `d`. -/
def segMetaEqAt (i : Nat) (rs : List Snapshot.Region) (d : FastSegDesc) : Bool :=
  match rs.drop i with
  | r :: _ => r.start == d.start && r.perm == d.perm && r.nonAnonLen == d.nonAnonLen
  | [] => false

/-- Check scalar header fields of `img` against `desc` (never inspects `img.segments` or `img.symbols`). -/
def headerMetaEq (img : ElfImage) (desc : FastElfDesc) : Bool :=
  img.entry == desc.entry &&
  img.phdrVaddr == desc.phdrVaddr &&
  img.phent == desc.phent &&
  img.phnum == desc.phnum &&
  img.brkStart == desc.brkStart

/-! ## 3. Soundness Proofs for Prefix Matchers, Chunk Combinators & Descriptor Parse -/

private theorem take_add_eq {α : Type} {xs ys : List α} {a b : Nat}
    (h1 : xs.take a = ys.take a) (h2 : (xs.drop a).take b = (ys.drop a).take b) :
    xs.take (a + b) = ys.take (a + b) := by
  rw [← List.take_append_drop a (xs.take (a + b)),
      ← List.take_append_drop a (ys.take (a + b)),
      List.take_take, List.take_take,
      Nat.min_eq_left (Nat.le_add_right a b),
      List.drop_take, List.drop_take,
      Nat.add_sub_cancel_left, h1, h2]

private theorem take_add_replicate {α : Type} {xs : List α} {a b : Nat} {v : α}
    (h1 : xs.take a = List.replicate a v) (h2 : (xs.drop a).take b = List.replicate b v) :
    xs.take (a + b) = List.replicate (a + b) v := by
  rw [← List.take_append_drop a (xs.take (a + b)),
      List.take_take, Nat.min_eq_left (Nat.le_add_right a b),
      List.drop_take, Nat.add_sub_cancel_left, h1, h2, List.replicate_add]

private def EqStepSound (m : Nat) (step : EqBytesStep) : Prop :=
  ∀ (k : List (BitVec 8) → List (BitVec 8) → Bool) (rs fs : List (BitVec 8)),
    step k rs fs = true →
    m ≤ rs.length ∧ m ≤ fs.length ∧ rs.take m = fs.take m ∧ k (rs.drop m) (fs.drop m) = true

private theorem eqStep_compose {m n : Nat} {s1 s2 : EqBytesStep}
    (h1 : EqStepSound m s1) (h2 : EqStepSound n s2) :
    EqStepSound (m + n) (fun k => s1 (s2 k)) := by
  intro k rs fs h
  rcases h1 (s2 k) rs fs h with ⟨hr1, hf1, ht1, hk1⟩
  rcases h2 k (rs.drop m) (fs.drop m) hk1 with ⟨hr2, hf2, ht2, hk2⟩
  rw [List.length_drop] at hr2 hf2
  rw [List.drop_drop, List.drop_drop] at hk2
  exact ⟨by omega, by omega, take_add_eq ht1 ht2, hk2⟩

private theorem eq1B_sound : EqStepSound 1 eq1B := by
  intro k rs fs h
  cases rs with
  | nil => cases h
  | cons b rs' =>
    cases fs with
    | nil => cases h
    | cons x fs' =>
      dsimp only [eq1B] at h
      cases hbeq : Nat.beq b.toFin.val x.toFin.val
      · rw [hbeq] at h; cases h
      · rw [hbeq] at h
        have hbx : b = x := BitVec.eq_of_toFin_eq (Fin.ext (Nat.eq_of_beq_eq_true hbeq))
        subst hbx
        exact ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_succ (Nat.zero_le _), rfl, h⟩

private theorem pairEqB_sound {m : Nat} {step : EqBytesStep} (h : EqStepSound m step) :
    EqStepSound (2 * m) (pairEqB step) := by
  intro k rs fs h'
  rw [Nat.two_mul]
  exact eqStep_compose h h k rs fs h'

private theorem eq2B_sound     : EqStepSound 2     eq2B     := pairEqB_sound eq1B_sound
private theorem eq4B_sound     : EqStepSound 4     eq4B     := pairEqB_sound eq2B_sound
private theorem eq8B_sound     : EqStepSound 8     eq8B     := pairEqB_sound eq4B_sound
private theorem eq16B_sound    : EqStepSound 16    eq16B    := pairEqB_sound eq8B_sound
private theorem eq32B_sound    : EqStepSound 32    eq32B    := pairEqB_sound eq16B_sound
private theorem eq64B_sound    : EqStepSound 64    eq64B    := pairEqB_sound eq32B_sound
private theorem eq128B_sound   : EqStepSound 128   eq128B   := pairEqB_sound eq64B_sound
private theorem eq256B_sound   : EqStepSound 256   eq256B   := pairEqB_sound eq128B_sound
private theorem eq512B_sound   : EqStepSound 512   eq512B   := pairEqB_sound eq256B_sound
private theorem eq1024B_sound  : EqStepSound 1024  eq1024B  := pairEqB_sound eq512B_sound
private theorem eq2048B_sound  : EqStepSound 2048  eq2048B  := pairEqB_sound eq1024B_sound
private theorem eq4096B_sound  : EqStepSound 4096  eq4096B  := pairEqB_sound eq2048B_sound
private theorem eq8192B_sound  : EqStepSound 8192  eq8192B  := pairEqB_sound eq4096B_sound
private theorem eq16384B_sound : EqStepSound 16384 eq16384B := pairEqB_sound eq8192B_sound
private theorem eq32768B_sound : EqStepSound 32768 eq32768B := pairEqB_sound eq16384B_sound
private theorem eq65536B_sound : EqStepSound 65536 eq65536B := pairEqB_sound eq32768B_sound

private theorem iterEqB_sound {m : Nat} {step : EqBytesStep} (hstep : EqStepSound m step) :
    ∀ q : Nat, EqStepSound (q * m) (iterEqB step q)
  | 0 => by
    intro k rs fs h
    rw [Nat.zero_mul]
    exact ⟨Nat.zero_le _, Nat.zero_le _, rfl, h⟩
  | q + 1 => by
    intro k rs fs h
    rw [Nat.succ_mul, Nat.add_comm]
    exact eqStep_compose hstep (iterEqB_sound hstep q) k rs fs h

private def ZeroStepSound (m : Nat) (step : ZeroBytesStep) : Prop :=
  ∀ (k : List (BitVec 8) → Bool) (rs : List (BitVec 8)),
    step k rs = true →
    m ≤ rs.length ∧ rs.take m = List.replicate m 0#8 ∧ k (rs.drop m) = true

private theorem zeroStep_compose {m n : Nat} {s1 s2 : ZeroBytesStep}
    (h1 : ZeroStepSound m s1) (h2 : ZeroStepSound n s2) :
    ZeroStepSound (m + n) (fun k => s1 (s2 k)) := by
  intro k rs h
  rcases h1 (s2 k) rs h with ⟨hr1, ht1, hk1⟩
  rcases h2 k (rs.drop m) hk1 with ⟨hr2, ht2, hk2⟩
  rw [List.length_drop] at hr2
  rw [List.drop_drop] at hk2
  exact ⟨by omega, take_add_replicate ht1 ht2, hk2⟩

private theorem zero1B_sound : ZeroStepSound 1 zero1B := by
  intro k rs h
  cases rs with
  | nil => cases h
  | cons b rs' =>
    dsimp only [zero1B] at h
    cases hbeq : Nat.beq b.toFin.val 0
    · rw [hbeq] at h; cases h
    · rw [hbeq] at h
      have hb0 : b = 0#8 := BitVec.eq_of_toFin_eq (Fin.ext (Nat.eq_of_beq_eq_true hbeq))
      subst hb0
      exact ⟨Nat.succ_le_succ (Nat.zero_le _), rfl, h⟩

private theorem pairZeroB_sound {m : Nat} {step : ZeroBytesStep} (h : ZeroStepSound m step) :
    ZeroStepSound (2 * m) (pairZeroB step) := by
  intro k rs h'
  rw [Nat.two_mul]
  exact zeroStep_compose h h k rs h'

private theorem zero2B_sound    : ZeroStepSound 2    zero2B    := pairZeroB_sound zero1B_sound
private theorem zero4B_sound    : ZeroStepSound 4    zero4B    := pairZeroB_sound zero2B_sound
private theorem zero8B_sound    : ZeroStepSound 8    zero8B    := pairZeroB_sound zero4B_sound
private theorem zero16B_sound   : ZeroStepSound 16   zero16B   := pairZeroB_sound zero8B_sound
private theorem zero32B_sound   : ZeroStepSound 32   zero32B   := pairZeroB_sound zero16B_sound
private theorem zero64B_sound   : ZeroStepSound 64   zero64B   := pairZeroB_sound zero32B_sound
private theorem zero128B_sound  : ZeroStepSound 128  zero128B  := pairZeroB_sound zero64B_sound
private theorem zero256B_sound  : ZeroStepSound 256  zero256B  := pairZeroB_sound zero128B_sound
private theorem zero512B_sound  : ZeroStepSound 512  zero512B  := pairZeroB_sound zero256B_sound
private theorem zero1024B_sound : ZeroStepSound 1024 zero1024B := pairZeroB_sound zero512B_sound
private theorem zero2048B_sound : ZeroStepSound 2048 zero2048B := pairZeroB_sound zero1024B_sound
private theorem zero4096B_sound : ZeroStepSound 4096 zero4096B := pairZeroB_sound zero2048B_sound

private theorem iterZeroB_sound {m : Nat} {step : ZeroBytesStep} (hstep : ZeroStepSound m step) :
    ∀ q : Nat, ZeroStepSound (q * m) (iterZeroB step q)
  | 0 => by
    intro k rs h
    rw [Nat.zero_mul]
    exact ⟨Nat.zero_le _, rfl, h⟩
  | q + 1 => by
    intro k rs h
    rw [Nat.succ_mul, Nat.add_comm]
    exact zeroStep_compose hstep (iterZeroB_sound hstep q) k rs h

theorem fastMatchZerosExact_sound {n : Nat} {rs : List (BitVec 8)}
    (h : fastMatchZerosExact n rs = true) :
    rs = List.replicate n 0#8 := by
  have hcomp :=
    zeroStep_compose (iterZeroB_sound zero4096B_sound (n / 4096))
      (zeroStep_compose (iterZeroB_sound zero256B_sound ((n % 4096) / 256))
        (zeroStep_compose (iterZeroB_sound zero16B_sound (((n % 4096) % 256) / 16))
          (iterZeroB_sound zero1B_sound (((n % 4096) % 256) % 16))))
  have hsum : n / 4096 * 4096 + (n % 4096 / 256 * 256 +
      (n % 4096 % 256 / 16 * 16 + n % 4096 % 256 % 16 * 1)) = n := by omega
  rcases hcomp isNilBytes rs h with ⟨_, htake, hend⟩
  rw [hsum] at htake hend
  have hdrop : rs.drop n = [] := by
    cases hd : rs.drop n with
    | nil => rfl
    | cons _ _ => rw [hd] at hend; cases hend
  rw [← List.take_append_drop n rs, htake, hdrop, List.append_nil]

private theorem fastEqPrefixCont_sound {len : Nat}
    {k : List (BitVec 8) → List (BitVec 8) → Bool} {rBytes fileRem : List (BitVec 8)}
    (h : fastEqPrefixCont len k rBytes fileRem = true) :
    len ≤ rBytes.length ∧ len ≤ fileRem.length ∧
      rBytes.take len = fileRem.take len ∧ k (rBytes.drop len) (fileRem.drop len) = true := by
  have hcomp :=
    eqStep_compose (iterEqB_sound eq65536B_sound (len / 65536))
      (eqStep_compose (iterEqB_sound eq4096B_sound ((len % 65536) / 4096))
        (eqStep_compose (iterEqB_sound eq256B_sound (((len % 65536) % 4096) / 256))
          (eqStep_compose (iterEqB_sound eq16B_sound ((((len % 65536) % 4096) % 256) / 16))
            (iterEqB_sound eq1B_sound ((((len % 65536) % 4096) % 256) % 16)))))
  have hsum : len / 65536 * 65536 + (len % 65536 / 4096 * 4096 +
      (len % 65536 % 4096 / 256 * 256 +
        (len % 65536 % 4096 % 256 / 16 * 16 +
          len % 65536 % 4096 % 256 % 16 * 1))) = len := by omega
  rcases hcomp k rBytes fileRem h with ⟨hr, hf, htake, hk⟩
  rw [hsum] at hr hf htake hk
  exact ⟨hr, hf, htake, hk⟩

private theorem fastMatchSegBytes_sound {fileRem rBytes : List (BitVec 8)} {fileLen padLen : Nat}
    (h : fastMatchSegBytes fileRem rBytes fileLen padLen = true) :
    rBytes = fileRem.take fileLen ++ List.replicate padLen 0#8 := by
  rcases fastEqPrefixCont_sound h with ⟨_, _, htake, hpad⟩
  have hzeros := fastMatchZerosExact_sound hpad
  rw [← List.take_append_drop fileLen rBytes, htake, hzeros]

/-- Extend a verified segment prefix `rBytes.take off = (bytes.drop fileStart).take off` by one
independent chunk `fastMatchSliceAt bytes rBytes (fileStart + off) off len = true`. -/
theorem take_append_slice_of_match {bytes rBytes : List (BitVec 8)} {fileStart off len : Nat}
    (hprev : rBytes.take off = (bytes.drop fileStart).take off)
    (hchunk : fastMatchSliceAt bytes rBytes (fileStart + off) off len = true) :
    rBytes.take (off + len) = (bytes.drop fileStart).take (off + len) := by
  unfold fastMatchSliceAt at hchunk
  simp only [withList_eq, fastDropBytes_eq_drop] at hchunk
  rcases fastEqPrefixCont_sound hchunk with ⟨_, _, htake, _⟩
  rw [← List.drop_drop] at htake
  exact take_add_eq hprev htake

/-- Finish a segment equality `rBytes = d.toBytes bytes` from a verified prefix `[0, off)` and a
verified final chunk + zero padding `[off, d.fileLen)` (with `off + len = d.fileLen`). -/
theorem segBytes_eq_of_take_and_tail {bytes rBytes : List (BitVec 8)} {d : FastSegDesc}
    {off len : Nat}
    (hlen : off + len = d.fileLen)
    (hprev : rBytes.take off = (bytes.drop d.fileStart).take off)
    (htail : fastMatchSliceAndPadAt bytes rBytes (d.fileStart + off) off len d.padLen = true) :
    rBytes = d.toBytes bytes := by
  unfold fastMatchSliceAndPadAt fastMatchSegBytes at htail
  simp only [withList_eq, fastDropBytes_eq_drop] at htail
  rcases fastEqPrefixCont_sound htail with ⟨_, _, htake, hpad⟩
  rw [← List.drop_drop] at htake
  have hfull_take : rBytes.take d.fileLen = (bytes.drop d.fileStart).take d.fileLen := by
    rw [← hlen]
    exact take_add_eq hprev htake
  have hfull_drop : rBytes.drop d.fileLen = List.replicate d.padLen 0#8 := by
    rw [← hlen, ← List.drop_drop]
    exact fastMatchZerosExact_sound hpad
  rw [FastSegDesc.toBytes_eq_append, ← List.take_append_drop d.fileLen rBytes, hfull_take, hfull_drop]

/-- Pure-BSS (`d.fileLen = 0`) segment equality from `fastMatchZerosExact`. -/
theorem segBytes_eq_of_zeros {bytes rBytes : List (BitVec 8)} {d : FastSegDesc}
    (hfl0 : d.fileLen = 0)
    (hz : fastMatchZerosExact d.padLen rBytes = true) :
    rBytes = d.toBytes bytes := by
  rw [FastSegDesc.toBytes_eq_append, hfl0, List.take_zero, List.nil_append]
  exact fastMatchZerosExact_sound hz

private theorem segBytesAt_eq_head {i : Nat} {rs : List Snapshot.Region} {r : Snapshot.Region}
    {rest : List Snapshot.Region} (h : rs.drop i = r :: rest) :
    segBytesAt i rs = r.bytes := by
  induction i generalizing rs with
  | zero =>
    simp only [List.drop_zero] at h
    subst h
    rfl
  | succ n ih =>
    cases rs with
    | nil => simp at h
    | cons _ tl =>
      simp only [List.drop_succ_cons] at h
      exact ih h

theorem segs_eq_nil_at {bytes : List (BitVec 8)} {rs : List Snapshot.Region} {i : Nat}
    (h : (rs.drop i).isEmpty = true) :
    ([] : List FastSegDesc).map (FastSegDesc.toRegion bytes) = rs.drop i := by
  cases hd : rs.drop i with
  | nil => rfl
  | cons _ _ => rw [hd] at h; cases h

theorem segs_eq_cons_at {bytes : List (BitVec 8)} {d : FastSegDesc} {ds : List FastSegDesc}
    {rs : List Snapshot.Region} {i : Nat}
    (hmeta : segMetaEqAt i rs d = true)
    (hbytes : segBytesAt i rs = d.toBytes bytes)
    (htail : ds.map (FastSegDesc.toRegion bytes) = rs.drop (i + 1)) :
    (d :: ds).map (FastSegDesc.toRegion bytes) = rs.drop i := by
  unfold segMetaEqAt at hmeta
  cases hd : rs.drop i with
  | nil => rw [hd] at hmeta; cases hmeta
  | cons r rest =>
    rw [hd] at hmeta
    simp only [Bool.and_eq_true, beq_iff_eq] at hmeta
    rcases hmeta with ⟨⟨hstart, hperm⟩, hna⟩
    have hb : r.bytes = d.toBytes bytes := (segBytesAt_eq_head hd).symm.trans hbytes
    have hr : d.toRegion bytes = r := by
      cases r
      simp only [FastSegDesc.toRegion] at *
      subst hstart hperm hna hb
      rfl
    have hrest : rs.drop (i + 1) = rest := by
      have h1 : (rs.drop i).drop 1 = rs.drop (i + 1) := by rw [List.drop_drop]
      rw [hd] at h1
      exact h1.symm
    rw [hrest] at htail
    simp [hr, htail]

/-- Assemble `ElfImage.parse bytes = .ok img` from a verified descriptor `fastCheckElfDesc`,
scalar header metadata match, symbolic `.symtab` match, and verified segment list equality. -/
theorem parse_of_desc_and_segs {bytes : List (BitVec 8)} {desc : FastElfDesc} {img : ElfImage}
    (hdesc : fastCheckElfDesc bytes desc = true)
    (hmeta : headerMetaEq img desc = true)
    (hsyms : img.symbols = parseSymbolsOrEmpty bytes)
    (hsegs : desc.segments.map (FastSegDesc.toRegion bytes) = img.segments) :
    ElfImage.parse bytes = .ok img := by
  unfold headerMetaEq at hmeta
  simp only [Bool.and_eq_true, beq_iff_eq] at hmeta
  rcases hmeta with ⟨⟨⟨⟨he, hph⟩, hphent⟩, hphnum⟩, hbrk⟩
  obtain ⟨syms, hparse⟩ := ElfImage.exists_parse_of_fastCheckDesc hdesc
  have hps := parse_symbols_eq_of_parse hparse
  have hsyms_eq : parseSymbolsOrEmpty bytes = syms := parseSymbolsOrEmpty_eq_of_ok hps
  cases img
  simp only [FastElfDesc.toElfImage] at *
  subst he hph hphent hphnum hbrk hsegs
  rw [hsyms, hsyms_eq]
  exact hparse

/-- Transparent `ElfImage` constructed from a `FastElfDesc` and raw ELF bytes without
elaborating a 1.5 MB `List (BitVec 8)` via `elf_image%`. -/
def mkElfImageFromDesc (desc : FastElfDesc) (bytes : List (BitVec 8)) : ElfImage :=
  { desc.toElfImage bytes with symbols := parseSymbolsOrEmpty bytes }

/-- Direct `ElfImage.parse` assembly when `img` is defined via `mkElfImageFromDesc desc bytes`
(avoids per-segment byte comparison). -/
theorem parse_of_desc_eq {bytes : List (BitVec 8)} {desc : FastElfDesc}
    (hdesc : fastCheckElfDesc bytes desc = true) :
    ElfImage.parse bytes = .ok (mkElfImageFromDesc desc bytes) := by
  obtain ⟨syms, hparse⟩ := ElfImage.exists_parse_of_fastCheckDesc hdesc
  have hps := parse_symbols_eq_of_parse hparse
  have hsyms_eq : parseSymbolsOrEmpty bytes = syms := parseSymbolsOrEmpty_eq_of_ok hps
  unfold mkElfImageFromDesc
  rw [hsyms_eq]
  exact hparse

/-! ## 3b. Lazy 4 KiB `natToByteTree4096` Builders & Zero-Unpack `FastRegion` Verification -/

/-- Unpack 8 little-endian bytes from `v : Nat` into a `ByteTree.oct` leaf using kernel primitive
`Nat.shiftRight` (no `List.cons` allocation; lazy per-byte under WHNF). -/
def natToByteTree8 (v : Nat) : ProofLib.Core.FastExec.ByteTree :=
  .oct
    ⟨BitVec.ofNat 8 v,
     BitVec.ofNat 8 (Nat.shiftRight v 8),
     BitVec.ofNat 8 (Nat.shiftRight v 16),
     BitVec.ofNat 8 (Nat.shiftRight v 24),
     BitVec.ofNat 8 (Nat.shiftRight v 32),
     BitVec.ofNat 8 (Nat.shiftRight v 40),
     BitVec.ofNat 8 (Nat.shiftRight v 48),
     BitVec.ofNat 8 (Nat.shiftRight v 56)⟩

/-- Lazily split a `2 * halfLen`-byte little-endian `Nat` (`bits = halfLen * 8`) into low and high
`ByteTree` children using kernel-primitive `Nat.shiftRight`/`Nat.shiftLeft`/`Nat.sub`. Only the
traversed root-to-leaf path is evaluated on access, avoiding unpacking untouched bytes. -/
def natToByteTreePair (halfLen bits : Nat) (f : Nat → ProofLib.Core.FastExec.ByteTree) (v : Nat) :
    ProofLib.Core.FastExec.ByteTree :=
  let hi := Nat.shiftRight v bits
  .node halfLen (f (Nat.sub v (Nat.shiftLeft hi bits))) (f hi)

def natToByteTree16   : Nat → ProofLib.Core.FastExec.ByteTree := natToByteTreePair 8    64    natToByteTree8
def natToByteTree32   : Nat → ProofLib.Core.FastExec.ByteTree := natToByteTreePair 16   128   natToByteTree16
def natToByteTree64   : Nat → ProofLib.Core.FastExec.ByteTree := natToByteTreePair 32   256   natToByteTree32
def natToByteTree128  : Nat → ProofLib.Core.FastExec.ByteTree := natToByteTreePair 64   512   natToByteTree64
def natToByteTree256  : Nat → ProofLib.Core.FastExec.ByteTree := natToByteTreePair 128  1024  natToByteTree128
def natToByteTree512  : Nat → ProofLib.Core.FastExec.ByteTree := natToByteTreePair 256  2048  natToByteTree256
def natToByteTree1024 : Nat → ProofLib.Core.FastExec.ByteTree := natToByteTreePair 512  4096  natToByteTree512
def natToByteTree2048 : Nat → ProofLib.Core.FastExec.ByteTree := natToByteTreePair 1024 8192  natToByteTree1024
def natToByteTree4096 : Nat → ProofLib.Core.FastExec.ByteTree := natToByteTreePair 2048 16384 natToByteTree2048

private theorem base_mul_pow2 {a b m n : Nat} (ha : a = 2 ^ m) (hb : b = 2 ^ m) (hmn : m + m = n) :
    Nat.mul a b = 2 ^ n := by
  change a * b = 2 ^ n
  rw [ha, hb, ← Nat.pow_add, hmn]

private theorem fb_base8_pow2    : AsmCore.Process.FileBytes.base8    = 2 ^ 64    := rfl
private theorem fb_base16_pow2   : AsmCore.Process.FileBytes.base16   = 2 ^ 128   := base_mul_pow2 fb_base8_pow2    fb_base8_pow2    rfl
private theorem fb_base32_pow2   : AsmCore.Process.FileBytes.base32   = 2 ^ 256   := base_mul_pow2 fb_base16_pow2   fb_base16_pow2   rfl
private theorem fb_base64_pow2   : AsmCore.Process.FileBytes.base64   = 2 ^ 512   := base_mul_pow2 fb_base32_pow2   fb_base32_pow2   rfl
private theorem fb_base128_pow2  : AsmCore.Process.FileBytes.base128  = 2 ^ 1024  := base_mul_pow2 fb_base64_pow2   fb_base64_pow2   rfl
private theorem fb_base256_pow2  : AsmCore.Process.FileBytes.base256  = 2 ^ 2048  := base_mul_pow2 fb_base128_pow2  fb_base128_pow2  rfl
private theorem fb_base512_pow2  : AsmCore.Process.FileBytes.base512  = 2 ^ 4096  := base_mul_pow2 fb_base256_pow2  fb_base256_pow2  rfl
private theorem fb_base1024_pow2 : AsmCore.Process.FileBytes.base1024 = 2 ^ 8192  := base_mul_pow2 fb_base512_pow2  fb_base512_pow2  rfl
private theorem fb_base2048_pow2 : AsmCore.Process.FileBytes.base2048 = 2 ^ 16384 := base_mul_pow2 fb_base1024_pow2 fb_base1024_pow2 rfl

private theorem natToByteTree8_matches (v : Nat) :
    (natToByteTree8 v).Matches (AsmCore.Process.FileBytes.unpack8 v []) := by
  have h1 : Nat.shiftRight v 8 = Nat.div v 0x1_00 := by
    change v >>> 8 = v / 0x1_00; rw [Nat.shiftRight_eq_div_pow]
  have h2 : Nat.shiftRight v 16 = Nat.div v 0x1_00_00 := by
    change v >>> 16 = v / 0x1_00_00; rw [Nat.shiftRight_eq_div_pow]
  have h3 : Nat.shiftRight v 24 = Nat.div v 0x1_00_00_00 := by
    change v >>> 24 = v / 0x1_00_00_00; rw [Nat.shiftRight_eq_div_pow]
  have h4 : Nat.shiftRight v 32 = Nat.div v 0x1_00_00_00_00 := by
    change v >>> 32 = v / 0x1_00_00_00_00; rw [Nat.shiftRight_eq_div_pow]
  have h5 : Nat.shiftRight v 40 = Nat.div v 0x1_00_00_00_00_00 := by
    change v >>> 40 = v / 0x1_00_00_00_00_00; rw [Nat.shiftRight_eq_div_pow]
  have h6 : Nat.shiftRight v 48 = Nat.div v 0x1_00_00_00_00_00_00 := by
    change v >>> 48 = v / 0x1_00_00_00_00_00_00; rw [Nat.shiftRight_eq_div_pow]
  have h7 : Nat.shiftRight v 56 = Nat.div v 0x1_00_00_00_00_00_00_00 := by
    change v >>> 56 = v / 0x1_00_00_00_00_00_00_00; rw [Nat.shiftRight_eq_div_pow]
  unfold natToByteTree8 AsmCore.Process.FileBytes.unpack8
  rw [h1, h2, h3, h4, h5, h6, h7]
  exact ProofLib.Core.FastExec.ByteTree.matches_oct _

private def LocalChunk (n : Nat) (f : List (BitVec 8) → List (BitVec 8)) : Prop :=
  (f []).length = n ∧ ∀ tail, f tail = f [] ++ tail

private theorem localChunk_unpack8 (v : Nat) :
    LocalChunk 8 (AsmCore.Process.FileBytes.unpack8 v) :=
  ⟨rfl, fun _ => rfl⟩

private theorem localChunk_unpackPair {n : Nat} {f : Nat → List (BitVec 8) → List (BitVec 8)}
    {base : Nat} (hf : ∀ w, LocalChunk n (f w)) (v : Nat) :
    LocalChunk (n + n) (AsmCore.Process.FileBytes.unpackPair f base v) := by
  obtain ⟨h1l, h1a⟩ := hf (Nat.mod v base)
  obtain ⟨h2l, h2a⟩ := hf (Nat.div v base)
  refine ⟨?_, ?_⟩
  · change (f (Nat.mod v base) (f (Nat.div v base) [])).length = n + n
    rw [h1a, List.length_append, h1l, h2l]
  · intro tail
    change f (Nat.mod v base) (f (Nat.div v base) tail) =
      f (Nat.mod v base) (f (Nat.div v base) []) ++ tail
    rw [h1a (f (Nat.div v base) tail), h2a tail, h1a (f (Nat.div v base) []), List.append_assoc]

private theorem localChunk_unpack16   (v : Nat) : LocalChunk 16   (AsmCore.Process.FileBytes.unpack16 v)   := localChunk_unpackPair localChunk_unpack8 v
private theorem localChunk_unpack32   (v : Nat) : LocalChunk 32   (AsmCore.Process.FileBytes.unpack32 v)   := localChunk_unpackPair localChunk_unpack16 v
private theorem localChunk_unpack64   (v : Nat) : LocalChunk 64   (AsmCore.Process.FileBytes.unpack64 v)   := localChunk_unpackPair localChunk_unpack32 v
private theorem localChunk_unpack128  (v : Nat) : LocalChunk 128  (AsmCore.Process.FileBytes.unpack128 v)  := localChunk_unpackPair localChunk_unpack64 v
private theorem localChunk_unpack256  (v : Nat) : LocalChunk 256  (AsmCore.Process.FileBytes.unpack256 v)  := localChunk_unpackPair localChunk_unpack128 v
private theorem localChunk_unpack512  (v : Nat) : LocalChunk 512  (AsmCore.Process.FileBytes.unpack512 v)  := localChunk_unpackPair localChunk_unpack256 v
private theorem localChunk_unpack1024 (v : Nat) : LocalChunk 1024 (AsmCore.Process.FileBytes.unpack1024 v) := localChunk_unpackPair localChunk_unpack512 v
private theorem localChunk_unpack2048 (v : Nat) : LocalChunk 2048 (AsmCore.Process.FileBytes.unpack2048 v) := localChunk_unpackPair localChunk_unpack1024 v
private theorem localChunk_unpack4096 (v : Nat) : LocalChunk 4096 (AsmCore.Process.FileBytes.unpack4096 v) := localChunk_unpackPair localChunk_unpack2048 v

private theorem natToByteTreePair_matches {n bits : Nat}
    {f : Nat → List (BitVec 8) → List (BitVec 8)} {g : Nat → ProofLib.Core.FastExec.ByteTree}
    {base : Nat} (hbase : base = 2 ^ bits)
    (hchunk : ∀ w, LocalChunk n (f w))
    (hg : ∀ w, (g w).Matches (f w []))
    (v : Nat) :
    (natToByteTreePair n bits g v).Matches (AsmCore.Process.FileBytes.unpackPair f base v []) := by
  unfold natToByteTreePair AsmCore.Process.FileBytes.unpackPair
  have hhi : Nat.shiftRight v bits = Nat.div v base := by
    change v >>> bits = v / base
    rw [hbase, Nat.shiftRight_eq_div_pow]
  have hlo : Nat.sub v (Nat.shiftLeft (Nat.shiftRight v bits) bits) = Nat.mod v base := by
    change v - ((v >>> bits) <<< bits) = v % base
    rw [hbase, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    have hdm := Nat.div_add_mod v (2 ^ bits)
    rw [Nat.mul_comm] at hdm
    omega
  obtain ⟨hc1, hc2⟩ := hchunk (Nat.mod v base)
  dsimp only
  rw [hlo, hhi, hc2]
  have hnode := ProofLib.Core.FastExec.ByteTree.matches_node (hg (Nat.mod v base)) (hg (Nat.div v base))
  rwa [hc1] at hnode

private theorem natToByteTree16_matches   (v : Nat) : (natToByteTree16 v).Matches   (AsmCore.Process.FileBytes.unpack16 v [])   := natToByteTreePair_matches fb_base8_pow2    localChunk_unpack8    natToByteTree8_matches    v
private theorem natToByteTree32_matches   (v : Nat) : (natToByteTree32 v).Matches   (AsmCore.Process.FileBytes.unpack32 v [])   := natToByteTreePair_matches fb_base16_pow2   localChunk_unpack16   natToByteTree16_matches   v
private theorem natToByteTree64_matches   (v : Nat) : (natToByteTree64 v).Matches   (AsmCore.Process.FileBytes.unpack64 v [])   := natToByteTreePair_matches fb_base32_pow2   localChunk_unpack32   natToByteTree32_matches   v
private theorem natToByteTree128_matches  (v : Nat) : (natToByteTree128 v).Matches  (AsmCore.Process.FileBytes.unpack128 v [])  := natToByteTreePair_matches fb_base64_pow2   localChunk_unpack64   natToByteTree64_matches   v
private theorem natToByteTree256_matches  (v : Nat) : (natToByteTree256 v).Matches  (AsmCore.Process.FileBytes.unpack256 v [])  := natToByteTreePair_matches fb_base128_pow2  localChunk_unpack128  natToByteTree128_matches  v
private theorem natToByteTree512_matches  (v : Nat) : (natToByteTree512 v).Matches  (AsmCore.Process.FileBytes.unpack512 v [])  := natToByteTreePair_matches fb_base256_pow2  localChunk_unpack256  natToByteTree256_matches  v
private theorem natToByteTree1024_matches (v : Nat) : (natToByteTree1024 v).Matches (AsmCore.Process.FileBytes.unpack1024 v []) := natToByteTreePair_matches fb_base512_pow2  localChunk_unpack512  natToByteTree512_matches  v
private theorem natToByteTree2048_matches (v : Nat) : (natToByteTree2048 v).Matches (AsmCore.Process.FileBytes.unpack2048 v []) := natToByteTreePair_matches fb_base1024_pow2 localChunk_unpack1024 natToByteTree1024_matches v
theorem natToByteTree4096_matches         (v : Nat) : (natToByteTree4096 v).Matches (AsmCore.Process.FileBytes.unpack4096 v []) := natToByteTreePair_matches fb_base2048_pow2 localChunk_unpack2048 natToByteTree2048_matches v

private theorem unpack8_zero : AsmCore.Process.FileBytes.unpack8 0 [] = List.replicate 8 0#8 := rfl

private theorem unpackPair_zero {n m : Nat} (hm : n + n = m)
    {f : Nat → List (BitVec 8) → List (BitVec 8)} {base : Nat}
    (hchunk : ∀ w, LocalChunk n (f w))
    (hf0 : f 0 [] = List.replicate n 0#8) :
    AsmCore.Process.FileBytes.unpackPair f base 0 [] = List.replicate m 0#8 := by
  subst hm
  unfold AsmCore.Process.FileBytes.unpackPair
  have hmod : Nat.mod 0 base = 0 := Nat.zero_mod base
  have hdiv : Nat.div 0 base = 0 := Nat.zero_div base
  obtain ⟨_, hc2⟩ := hchunk 0
  rw [hmod, hdiv, hc2, hf0, List.replicate_add]

private theorem unpack16_zero   : AsmCore.Process.FileBytes.unpack16 0 []   = List.replicate 16 0#8   := unpackPair_zero rfl localChunk_unpack8    unpack8_zero
private theorem unpack32_zero   : AsmCore.Process.FileBytes.unpack32 0 []   = List.replicate 32 0#8   := unpackPair_zero rfl localChunk_unpack16   unpack16_zero
private theorem unpack64_zero   : AsmCore.Process.FileBytes.unpack64 0 []   = List.replicate 64 0#8   := unpackPair_zero rfl localChunk_unpack32   unpack32_zero
private theorem unpack128_zero  : AsmCore.Process.FileBytes.unpack128 0 []  = List.replicate 128 0#8  := unpackPair_zero rfl localChunk_unpack64   unpack64_zero
private theorem unpack256_zero  : AsmCore.Process.FileBytes.unpack256 0 []  = List.replicate 256 0#8  := unpackPair_zero rfl localChunk_unpack128  unpack128_zero
private theorem unpack512_zero  : AsmCore.Process.FileBytes.unpack512 0 []  = List.replicate 512 0#8  := unpackPair_zero rfl localChunk_unpack256  unpack256_zero
private theorem unpack1024_zero : AsmCore.Process.FileBytes.unpack1024 0 [] = List.replicate 1024 0#8 := unpackPair_zero rfl localChunk_unpack512  unpack512_zero
private theorem unpack2048_zero : AsmCore.Process.FileBytes.unpack2048 0 [] = List.replicate 2048 0#8 := unpackPair_zero rfl localChunk_unpack1024 unpack1024_zero
private theorem unpack4096_zero : AsmCore.Process.FileBytes.unpack4096 0 [] = List.replicate 4096 0#8 := unpackPair_zero rfl localChunk_unpack2048 unpack2048_zero

private theorem take4096_unpack4096 (v : Nat) (rest : List (BitVec 8)) :
    (AsmCore.Process.FileBytes.unpack4096 v rest).take 4096 =
      AsmCore.Process.FileBytes.unpack4096 v [] := by
  obtain ⟨hc1, hc2⟩ := localChunk_unpack4096 v
  rw [hc2, List.take_append_of_le_length (by rw [hc1]), List.take_of_length_le (by rw [hc1])]

theorem natToByteTree4096_matches_drop {bytes rest : List (BitVec 8)} {off v : Nat}
    (hdrop : bytes.drop off = AsmCore.Process.FileBytes.unpack4096 v rest) :
    (natToByteTree4096 v).Matches ((bytes.drop off).take 4096) := by
  rw [hdrop, take4096_unpack4096]
  exact natToByteTree4096_matches v

theorem zeroTree4096_matches_drop {bytes rest : List (BitVec 8)} {off : Nat}
    (hdrop : bytes.drop off = AsmCore.Process.FileBytes.unpack4096 0 rest) :
    (ProofLib.Core.FastExec.ByteTree.zeroTree 4096).Matches ((bytes.drop off).take 4096) := by
  rw [hdrop, take4096_unpack4096, unpack4096_zero]
  exact ProofLib.Core.FastExec.ByteTree.zeroTree_matches 4096

theorem takeBytesTree_matches_drop {bytes rest : List (BitVec 8)} {off len fileSize : Nat}
    (hLen : bytes.length = fileSize)
    (hbound : Nat.ble (off + len) fileSize = true)
    (hdrop : bytes.drop off = rest) :
    (ProofLib.Core.FastExec.takeBytesTree len rest).Matches ((bytes.drop off).take len) := by
  have hle : len ≤ rest.length := by
    rw [← hdrop, List.length_drop, hLen]
    have hb := Nat.le_of_ble_eq_true hbound
    omega
  rw [hdrop]
  exact ProofLib.Core.FastExec.takeBytesTree_matches hle

theorem matches_node_take_at {l r : ProofLib.Core.FastExec.ByteTree} {bytes : List (BitVec 8)}
    {off a b fileSize : Nat}
    (hLen : bytes.length = fileSize)
    (ha : Nat.ble (off + a) fileSize = true)
    (hl : l.Matches ((bytes.drop off).take a))
    (hr : r.Matches ((bytes.drop (off + a)).take b)) :
    (ProofLib.Core.FastExec.ByteTree.node a l r).Matches ((bytes.drop off).take (a + b)) := by
  have hale : a ≤ (bytes.drop off).length := by
    rw [List.length_drop, hLen]
    have hb := Nat.le_of_ble_eq_true ha
    omega
  have hlen : ((bytes.drop off).take a).length = a := by rw [List.length_take]; omega
  have hr' : r.Matches (((bytes.drop off).drop a).take b) := by
    rw [List.drop_drop]
    exact hr
  have hn := ProofLib.Core.FastExec.ByteTree.matches_node hl hr'
  rw [hlen] at hn
  rwa [← List.take_append_drop a ((bytes.drop off).take (a + b)),
    List.take_take, Nat.min_eq_left (Nat.le_add_right a b),
    List.drop_take, Nat.add_sub_cancel_left]

theorem matches_seg_bss {bytes : List (BitVec 8)} {d : FastSegDesc}
    (hfl0 : d.fileLen = 0) :
    (ProofLib.Core.FastExec.ByteTree.zeroTree d.padLen).Matches (d.toBytes bytes) := by
  rw [FastSegDesc.toBytes_eq_append, hfl0, List.take_zero, List.nil_append]
  exact ProofLib.Core.FastExec.ByteTree.zeroTree_matches d.padLen

theorem matches_seg_no_pad {t : ProofLib.Core.FastExec.ByteTree} {bytes : List (BitVec 8)}
    {d : FastSegDesc}
    (hpad0 : d.padLen = 0)
    (ht : t.Matches ((bytes.drop d.fileStart).take d.fileLen)) :
    t.Matches (d.toBytes bytes) := by
  rw [FastSegDesc.toBytes_eq_append, hpad0, List.replicate_zero, List.append_nil]
  exact ht

theorem matches_seg_with_pad {t : ProofLib.Core.FastExec.ByteTree} {bytes : List (BitVec 8)}
    {d : FastSegDesc} {fileSize : Nat}
    (hLen : bytes.length = fileSize)
    (hbound : Nat.ble (d.fileStart + d.fileLen) fileSize = true)
    (ht : t.Matches ((bytes.drop d.fileStart).take d.fileLen)) :
    (ProofLib.Core.FastExec.ByteTree.node d.fileLen t (ProofLib.Core.FastExec.ByteTree.zeroTree d.padLen)).Matches (d.toBytes bytes) := by
  have hle : d.fileLen ≤ (bytes.drop d.fileStart).length := by
    rw [List.length_drop, hLen]
    have hb := Nat.le_of_ble_eq_true hbound
    omega
  have hlen : ((bytes.drop d.fileStart).take d.fileLen).length = d.fileLen := by
    rw [List.length_take]; omega
  have hn := ProofLib.Core.FastExec.ByteTree.matches_node ht (ProofLib.Core.FastExec.ByteTree.zeroTree_matches d.padLen)
  rw [hlen, ← FastSegDesc.toBytes_eq_append] at hn
  exact hn

theorem fastRegion_lookup_nil (bytes : List (BitVec 8)) :
    ∀ a : BitVec 64,
      FastRegion.lookup [] a = AsmCore.Snapshot.loadCellAt (([] : List FastSegDesc).map (FastSegDesc.toRegion bytes)) a :=
  fun _ => rfl

theorem fastRegion_lookup_cons_desc {d : FastSegDesc} {ds : List FastSegDesc}
    {bytes : List (BitVec 8)} {t : ProofLib.Core.FastExec.ByteTree} {rs : List FastRegion}
    (hbound : FastElfCore.FastSegDesc.BoundsOk bytes.length d)
    (hmatch : t.Matches (d.toBytes bytes))
    (htail : ∀ a : BitVec 64,
      FastRegion.lookup rs a = AsmCore.Snapshot.loadCellAt (ds.map (FastSegDesc.toRegion bytes)) a) :
    ∀ a : BitVec 64,
      FastRegion.lookup ({ start := d.start, len := d.regionSize, perm := d.perm, nonAnonLen := d.nonAnonLen, tree := t } :: rs) a =
        AsmCore.Snapshot.loadCellAt ((d :: ds).map (FastSegDesc.toRegion bytes)) a := by
  intro a
  have hblen : (d.toBytes bytes).length = d.regionSize :=
    FastElfCore.FastSegDesc.toBytes_length_of_boundsOk hbound
  simp only [List.map_cons, FastRegion.lookup, FastRegion.vmetaAt, FastSegDesc.toRegion,
    AsmCore.Snapshot.loadCellAt, List.findSome?_cons, hblen]
  by_cases hi : (a - d.start).toNat < d.regionSize
  · have hi' : (a - d.start).toNat < (d.toBytes bytes).length := by omega
    have hg : t.get? (a - d.start).toNat = some ((d.toBytes bytes)[(a - d.start).toNat]'hi') := by
      rw [hmatch.2, List.getElem?_eq_getElem hi']
    simp only [hi, ↓reduceIte, ↓reduceDIte, hg, ProofLib.Core.FastExec.optByteZero]
    congr 2; split <;> simp_all
  · simp only [hi, ↓reduceIte, ↓reduceDIte]
    exact htail a

theorem fastRegion_lookup_of_parse {bytes : List (BitVec 8)} {desc : FastElfDesc}
    {img : ElfImage} {rs : List FastRegion}
    (hdesc : FastElfCore.fastCheckElfDescFor Arm64.Process.arm64ElfCfg bytes desc = true)
    (hparse : ElfImage.parse bytes = .ok img)
    (h : ∀ a : BitVec 64,
      FastRegion.lookup rs a = AsmCore.Snapshot.loadCellAt (desc.segments.map (FastSegDesc.toRegion bytes)) a) :
    ∀ a : BitVec 64, FastRegion.lookup rs a = AsmCore.Snapshot.loadCellAt img.segments a := by
  have hsegs := (desc.fields_eq_of_parseFor hdesc hparse).2.2.2.2.2
  intro a
  rw [hsegs]
  exact h a

theorem boundsOk_at_idx {bytes : List (BitVec 8)} {desc : FastElfDesc} {d : FastSegDesc} {i : Nat}
    (hdesc : FastElfCore.fastCheckElfDescFor Arm64.Process.arm64ElfCfg bytes desc = true)
    (hget : desc.segments[i]? = some d) :
    FastElfCore.FastSegDesc.BoundsOk bytes.length d :=
  FastElfCore.FastElfDesc.boundsOk_of_fastCheckElfDescFor hdesc d (List.mem_of_getElem? hget)

end Symbolic.BugInjection.Proofs.CliExec.FastElfFull

public meta section

namespace Symbolic.BugInjection.Proofs.CliExec.FastElfFull

open Lean Elab Term Command
open Symbolic.BugInjection.Proofs.CliExec.FastElfSymtab
  (fastCheckCliElfAddrsSymtab fastCheckCliElfAddrsSymtabAt fastCheckCliElfAddrsSymtabWith
   resolveCliElfAddrs_of_fastCheck resolveCliElfAddrs_of_fastCheckAt
   resolveCliElfAddrs_of_fastCheckWith)

def permToExpr (p : Arm64.Perm) : Expr :=
  mkAppN (Lean.mkConst ``AsmCore.Perm.mk)
    #[toExpr p.r, toExpr p.w, toExpr p.x]

def regionToExpr (r : Arm64.Snapshot.Region) : TermElabM Expr := do
  let ba := Id.run do
    let mut acc := ByteArray.emptyWithCapacity r.bytes.length
    for b in r.bytes do
      acc := acc.push (UInt8.ofNat b.toNat)
    return acc
  let bytesExpr ← Arm64.IncludeBytes.elabBytes ba
  return mkAppN (Lean.mkConst ``AsmCore.Snapshot.Region.mk)
    #[Arm64.IncludeBytes.bv64Expr r.start.toNat,
      permToExpr r.perm,
      bytesExpr,
      mkNatLit r.nonAnonLen]

def symPairToExpr (p : String × BitVec 64) : Expr :=
  let bv64Ty := mkApp (Lean.mkConst ``BitVec) (mkNatLit 64)
  mkAppN (Lean.mkConst ``Prod.mk [Level.zero, Level.zero])
    #[Lean.mkConst ``String, bv64Ty, toExpr p.1, Arm64.IncludeBytes.bv64Expr p.2.toNat]

def elfImageToExpr (img : Arm64.Process.ElfImage)
    (symsExprOverride : Option Expr := none) : TermElabM Expr := do
  let regTy := Lean.mkConst ``Arm64.Snapshot.Region
  let bv64Ty := mkApp (Lean.mkConst ``BitVec) (mkNatLit 64)
  let symTy := mkApp2 (Lean.mkConst ``Prod [Level.zero, Level.zero]) (Lean.mkConst ``String) bv64Ty
  let segExprs ← img.segments.mapM regionToExpr
  let segsExpr := Arm64.IncludeBytes.listExpr regTy segExprs
  let symsExpr := match symsExprOverride with
    | some e => e
    | none => Arm64.IncludeBytes.listExpr symTy (img.symbols.map symPairToExpr)
  return mkAppN (Lean.mkConst ``AsmCore.Process.ElfImage.mk)
    #[Arm64.IncludeBytes.bv64Expr img.entry.toNat,
      Arm64.IncludeBytes.bv64Expr img.phdrVaddr.toNat,
      mkNatLit img.phent,
      mkNatLit img.phnum,
      segsExpr,
      Arm64.IncludeBytes.bv64Expr img.brkStart.toNat,
      symsExpr]

/-- Unpack `len` little-endian bytes of `v : Nat` onto `acc` using divide-and-conquer shifts
(`O(len log len)`), inverting `AsmCore.Process.FileBytes.encodeNatLE`. -/
partial def pushNatLE (v len : Nat) (acc : ByteArray) : ByteArray :=
  if len ≤ 8 then Id.run do
    let mut out := acc
    let mut x := v
    for _ in [0:len] do
      out := out.push (UInt8.ofNat (x &&& 0xff))
      x := x >>> 8
    return out
  else
    let half := len / 2
    let shift := half * 8
    let hi := v >>> shift
    let lo := v - (hi <<< shift)
    let out := pushNatLE lo half acc
    pushNatLE hi (len - half) out

/-- Extract a raw `ByteArray` from a `List (BitVec 8)` definition expression iteratively
(handles `file_bytes%` compact `FileBytes.{concat,unpack*}` trees, flat `List.cons`,
`IncludeBytes.cons16`, and chunked `_includeBytes` defs). -/
def extractByteArrayFromExpr (env : Environment) (e0 : Expr) : Except String ByteArray := do
  let mut cur := e0
  let mut acc := ByteArray.emptyWithCapacity (1536 * 1024)
  let parseNatLit (arg : Expr) : Except String Nat :=
    match arg with
    | .lit (.natVal n) => .ok n
    | _ =>
      if arg.isAppOfArity ``OfNat.ofNat 3 then
        match arg.appFn!.appArg! with
        | .lit (.natVal n) => .ok n
        | _ => .error s!"extractByteArrayFromExpr: non-literal OfNat nat {arg}"
      else
        .error s!"extractByteArrayFromExpr: non-literal nat {arg}"
  let parseBv8 (be : Expr) : Except String UInt8 :=
    if be.isAppOfArity ``BitVec.ofNat 2 then
      match parseNatLit be.appArg! with
      | .ok n => .ok (UInt8.ofNat n)
      | .error err => .error err
    else
      .error s!"extractByteArrayFromExpr: unexpected byte expr {be}"
  let unpackSize? (nm : Name) : Option Nat :=
    match nm with
    | `AsmCore.Process.FileBytes.unpack8 => some 8
    | `AsmCore.Process.FileBytes.unpack16 => some 16
    | `AsmCore.Process.FileBytes.unpack32 => some 32
    | `AsmCore.Process.FileBytes.unpack64 => some 64
    | `AsmCore.Process.FileBytes.unpack128 => some 128
    | `AsmCore.Process.FileBytes.unpack256 => some 256
    | `AsmCore.Process.FileBytes.unpack512 => some 512
    | `AsmCore.Process.FileBytes.unpack1024 => some 1024
    | `AsmCore.Process.FileBytes.unpack2048 => some 2048
    | `AsmCore.Process.FileBytes.unpack4096 => some 4096
    | _ => none
  let decodeBuilders (initStack : Array Expr) (a0 : ByteArray) : Except String ByteArray := do
    let mut stack := initStack
    let mut out := a0
    let mut bsteps : Nat := 0
    while !stack.isEmpty do
      bsteps := bsteps + 1
      if bsteps ≥ 2000000 then
        throw "extractByteArrayFromExpr: exceeded FileBytes builder step bound"
      let b := stack.back!
      stack := stack.pop
      match b with
      | .const nm _ =>
        match env.find? nm with
        | some (.defnInfo val) => stack := stack.push val.value
        | _ => throw s!"extractByteArrayFromExpr: cannot unfold FileBytes builder {nm}"
      | _ =>
        if b.isAppOfArity `AsmCore.Process.FileBytes.concat 2 then
          let args := b.getAppArgs
          stack := stack.push args[1]!
          stack := stack.push args[0]!
        else
          match b.getAppFn with
          | .const nm _ =>
            match unpackSize? nm with
            | some sz =>
              let args := b.getAppArgs
              if args.size == 1 then
                let v ← parseNatLit args[0]!
                out := pushNatLE v sz out
              else
                throw s!"extractByteArrayFromExpr: unexpected unpack arity {args.size} for {nm}"
            | none => throw s!"extractByteArrayFromExpr: unexpected FileBytes builder {nm}"
          | fn => throw s!"extractByteArrayFromExpr: unexpected FileBytes builder fn {fn}"
    return out
  let mut steps : Nat := 0
  while steps < 20000000 do
    steps := steps + 1
    match cur with
    | .const nm _ =>
      match env.find? nm with
      | some (.defnInfo val) => cur := val.value
      | _ => throw s!"extractByteArrayFromExpr: cannot unfold constant {nm}"
    | _ =>
      if cur.isAppOfArity ``List.nil 1 then
        return acc
      else if cur.isAppOfArity ``List.cons 3 then
        let b ← parseBv8 cur.appFn!.appArg!
        acc := acc.push b
        cur := cur.appArg!
      else if cur.isAppOfArity ``Arm64.IncludeBytes.cons16 17 then
        let args := cur.getAppArgs
        for i in [0:16] do
          let b ← parseBv8 args[i]!
          acc := acc.push b
        cur := args[16]!
      else if cur.isAppOfArity `AsmCore.Process.FileBytes.concat 3 then
        let args := cur.getAppArgs
        acc ← decodeBuilders #[args[1]!, args[0]!] acc
        cur := args[2]!
      else
        match cur.getAppFn with
        | .const nm _ =>
          match unpackSize? nm with
          | some sz =>
            let args := cur.getAppArgs
            if args.size == 2 then
              let v ← parseNatLit args[0]!
              acc := pushNatLE v sz acc
              cur := args[1]!
            else
              throw s!"extractByteArrayFromExpr: unexpected list node {cur.getAppFn}"
          | none =>
            throw s!"extractByteArrayFromExpr: unexpected list node {cur.getAppFn}"
        | _ =>
          throw s!"extractByteArrayFromExpr: unexpected list node {cur.getAppFn}"
  throw "extractByteArrayFromExpr: exceeded step bound"

/-- If `CryptoVerification.BugInjection.mutantCliElfBytes` is already in the environment and its
raw bytes match `ba` byte-for-byte, emit `parseSymbolsOrEmpty mutantCliElfBytes` for the `symbols`
field instead of materializing hundreds of `String` literals. -/
def matchingMutantSymbolsExpr? (ba : ByteArray) : TermElabM (Option Expr) := do
  let mutantBytesName : Name := `CryptoVerification.BugInjection.mutantCliElfBytes
  let env ← getEnv
  match env.find? mutantBytesName with
  | some (.defnInfo val) =>
    match extractByteArrayFromExpr env val.value with
    | .ok mutantBa =>
      if ba.data == mutantBa.data then
        return some (mkApp (Lean.mkConst ``parseSymbolsOrEmpty) (Lean.mkConst mutantBytesName))
      else
        return none
    | .error err => throwError "elf_image%: failed to decode {mutantBytesName}: {err}"
  | _ => return none

syntax (name := bugInjectionElfImageTerm) "elf_image% " str : term

@[term_elab bugInjectionElfImageTerm]
def elabBugInjectionElfImage : TermElab := fun stx _ => do
  match stx with
  | `(elf_image% $relStx:str) =>
    let fileName ← getFileName
    let baseDir := (System.FilePath.mk fileName).parent.getD (System.FilePath.mk ".")
    let targetPath := baseDir / relStx.getString
    let (ba : ByteArray) ← IO.FS.readBinFile targetPath
    let mut bytesRev : List (BitVec 8) := []
    for i in [0:ba.size] do
      bytesRev := BitVec.ofNat 8 (ba.get! i).toNat :: bytesRev
    let bytes := bytesRev.reverse
    match Arm64.Process.ElfImage.parse bytes with
    | .error err => throwError s!"elf_image%: failed to parse {targetPath}: {err}"
    | .ok img =>
      let symsOverride ← matchingMutantSymbolsExpr? ba
      elfImageToExpr img symsOverride
  | _ => throwUnsupportedSyntax

/-! ## 4. Chunked Certificate Command Elaborator (`elab_mutant_parse_certs`) -/

structure MetaSegDesc where
  start      : Nat
  permR      : Bool
  permW      : Bool
  permX      : Bool
  regionSize : Nat
  fileStart  : Nat
  fileLen    : Nat
  padLen     : Nat
  nonAnonLen : Nat
  deriving Inhabited

structure MetaElfSummary where
  fileSize  : Nat
  entry     : Nat
  phdrVaddr : Nat
  phent     : Nat
  phnum     : Nat
  segments  : List MetaSegDesc
  brkStart  : Nat
  eShoff    : Nat
  symStart? : Option Nat
  strLast?  : Option Nat

def baGetByte (ba : ByteArray) (off : Nat) : Nat :=
  if h : off < ba.size then (ba.get off h).toNat else 0

def baReadU16LE (ba : ByteArray) (off : Nat) : Nat :=
  baGetByte ba off ||| (baGetByte ba (off + 1) <<< 8)

def baReadU32LE (ba : ByteArray) (off : Nat) : Nat :=
  baReadU16LE ba off ||| (baReadU16LE ba (off + 2) <<< 16)

def baReadU64LE (ba : ByteArray) (off : Nat) : Nat :=
  baReadU32LE ba off ||| (baReadU32LE ba (off + 4) <<< 32)

def metaPageAlignDown (x : Nat) : Nat := (x / 4096) * 4096

def metaPageAlignUp (x : Nat) : Nat := ((x + 4095) / 4096) * 4096

def insertMetaSegSorted (s : MetaSegDesc) : List MetaSegDesc → List MetaSegDesc
  | [] => [s]
  | q :: qs => if s.start ≤ q.start then s :: q :: qs else q :: insertMetaSegSorted s qs

/-- Parse ELF64 header, `PT_LOAD` descriptors, and `SHT_SYMTAB` global start offset from `ba`. -/
def parseMetaElfSummary (ba : ByteArray) : Except String MetaElfSummary := do
  let fileSize := ba.size
  if fileSize < 64 then
    throw "parseMetaElfSummary: file shorter than 64 bytes"
  let eEntry     := baReadU64LE ba 24
  let ePhoff     := baReadU64LE ba 32
  let eShoff     := baReadU64LE ba 40
  let ePhentsize := baReadU16LE ba 54
  let ePhnum     := baReadU16LE ba 56
  let eShentsize := baReadU16LE ba 58
  let eShnum     := baReadU16LE ba 60
  let ePhBytes   := ePhnum * 56
  if ePhentsize != 56 || ePhnum == 0 || ePhoff + ePhBytes > fileSize then
    throw "parseMetaElfSummary: invalid program header table"
  let mut segs : List MetaSegDesc := []
  let mut phdrVaddr : Nat := 0
  let mut maxEnd : Nat := 0
  for i in [0:ePhnum] do
    let phOff   := ePhoff + i * 56
    let pType   := baReadU32LE ba phOff
    let pFlags  := baReadU32LE ba (phOff + 4)
    let pOffset := baReadU64LE ba (phOff + 8)
    let pVaddr  := baReadU64LE ba (phOff + 16)
    let pFilesz := baReadU64LE ba (phOff + 32)
    let pMemsz  := baReadU64LE ba (phOff + 40)
    if pType == 6 then
      phdrVaddr := pVaddr
    else if pType == 1 && pMemsz > 0 then
      let pageStart  := metaPageAlignDown pVaddr
      let lead       := pVaddr - pageStart
      let pageEnd    := metaPageAlignUp (pVaddr + pMemsz)
      let regionSize := pageEnd - pageStart
      let (fileStart, fileLen, padLen) :=
        if pFilesz == pMemsz then
          let fs := pOffset - lead
          let avail := Nat.min regionSize (fileSize - fs)
          (fs, avail, regionSize - avail)
        else if pFilesz > 0 then
          let fs := pOffset - lead
          let fl := (pOffset + pFilesz) - fs
          (fs, fl, pageEnd - (pVaddr + pFilesz))
        else
          (0, 0, regionSize)
      let nonAnonLen := if pFilesz > 0 then metaPageAlignUp (pVaddr + pFilesz) - pageStart else 0
      let seg : MetaSegDesc :=
        { start      := pageStart
          permR      := (pFlags &&& 4) != 0
          permW      := (pFlags &&& 2) != 0
          permX      := (pFlags &&& 1) != 0
          regionSize := regionSize
          fileStart  := fileStart
          fileLen    := fileLen
          padLen     := padLen
          nonAnonLen := nonAnonLen }
      segs := insertMetaSegSorted seg segs
      let fileMapStart := if pOffset ≥ lead && pFilesz > 0 then pOffset - lead else pOffset
      let fileMapEnd   := pOffset + pFilesz
      if phdrVaddr == 0 && fileMapStart ≤ ePhoff && ePhoff + ePhBytes ≤ fileMapEnd then
        phdrVaddr := pageStart + (ePhoff - fileMapStart) +
          (if fileMapStart == pOffset then lead else 0)
      maxEnd := Nat.max maxEnd pageEnd
  let mut symStart? : Option Nat := none
  let mut strLast? : Option Nat := none
  if eShnum > 0 && eShentsize == 64 && eShoff + eShnum * 64 ≤ fileSize then
    for i in [0:eShnum] do
      if symStart?.isNone then
        let shOff := eShoff + i * 64
        if baReadU32LE ba (shOff + 4) == 2 then
          let shOffset := baReadU64LE ba (shOff + 24)
          let shLink   := baReadU32LE ba (shOff + 40)
          symStart? := some shOffset
          if shLink < eShnum then
            let strShOff := eShoff + shLink * 64
            let strOffset := baReadU64LE ba (strShOff + 24)
            let strSize   := baReadU64LE ba (strShOff + 32)
            if strSize > 0 && strOffset + strSize ≤ fileSize then
              strLast? := some (strOffset + (strSize - 1))
  return {
    fileSize  := fileSize
    entry     := eEntry
    phdrVaddr := phdrVaddr
    phent     := 56
    phnum     := ePhnum
    segments  := segs
    brkStart  := maxEnd
    eShoff    := eShoff
    symStart? := symStart?
    strLast?  := strLast?
  }

def metaSegToExpr (s : MetaSegDesc) : Expr :=
  let permE := mkAppN (Lean.mkConst ``AsmCore.Perm.mk)
    #[toExpr s.permR, toExpr s.permW, toExpr s.permX]
  mkAppN (Lean.mkConst ``AtomSep.Process.FastSegDesc.mk)
    #[Arm64.IncludeBytes.bv64Expr s.start,
      permE,
      mkNatLit s.regionSize,
      mkNatLit s.fileStart,
      mkNatLit s.fileLen,
      mkNatLit s.padLen,
      mkNatLit s.nonAnonLen]

def metaSummaryToDescExpr (s : MetaElfSummary) : Expr :=
  let segTy := Lean.mkConst ``AtomSep.Process.FastSegDesc
  let segsE := Arm64.IncludeBytes.listExpr segTy (s.segments.map metaSegToExpr)
  mkAppN (Lean.mkConst ``AtomSep.Process.FastElfDesc.mk)
    #[Arm64.IncludeBytes.bv64Expr s.entry,
      Arm64.IncludeBytes.bv64Expr s.phdrVaddr,
      mkNatLit s.phent,
      mkNatLit s.phnum,
      segsE,
      Arm64.IncludeBytes.bv64Expr s.brkStart]

def mkBoolEqTrue (lhs : Expr) : Expr :=
  mkApp3 (Lean.mkConst ``Eq [Level.one]) (Lean.mkConst ``Bool) lhs (Lean.mkConst ``Bool.true)

def mkEqReflTrue : Expr :=
  mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)

def mkNatEqRefl (n : Nat) : Expr :=
  mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) (Lean.mkConst ``Nat) (mkNatLit n)

/-- Parsed `AsmCore.Process.FileBytes` balanced builder tree with pre-built `FileBytesChunk` proofs. -/
inductive FbNode where
  | leaf (size : Nat) (fnExpr : Expr) (val : Nat) (is4096 : Bool) (chunkPrf : Expr)
  | concat (size : Nat) (left right : FbNode) (fnExpr : Expr) (chunkPrf : Expr)

def FbNode.size : FbNode → Nat
  | .leaf sz _ _ _ _ => sz
  | .concat sz _ _ _ _ => sz

def FbNode.fnExpr : FbNode → Expr
  | .leaf _ e _ _ _ => e
  | .concat _ _ _ e _ => e

def FbNode.chunkPrf : FbNode → Expr
  | .leaf _ _ _ _ p => p
  | .concat _ _ _ _ p => p

def parseNatLitMeta (arg : Expr) : Except String Nat :=
  match arg with
  | .lit (.natVal n) => .ok n
  | _ =>
    if arg.isAppOfArity ``OfNat.ofNat 3 then
      match arg.appFn!.appArg! with
      | .lit (.natVal n) => .ok n
      | _ => .error s!"parseFbNode: non-literal OfNat nat"
    else
      .error s!"parseFbNode: non-literal nat"

def unpackChunkMeta? (nm : Name) : Option (Nat × Name × Bool) :=
  match nm with
  | `AsmCore.Process.FileBytes.unpack8    => some (8,    ``FastElfCore.fileBytesChunk_unpack8,    false)
  | `AsmCore.Process.FileBytes.unpack16   => some (16,   ``FastElfCore.fileBytesChunk_unpack16,   false)
  | `AsmCore.Process.FileBytes.unpack32   => some (32,   ``FastElfCore.fileBytesChunk_unpack32,   false)
  | `AsmCore.Process.FileBytes.unpack64   => some (64,   ``FastElfCore.fileBytesChunk_unpack64,   false)
  | `AsmCore.Process.FileBytes.unpack128  => some (128,  ``FastElfCore.fileBytesChunk_unpack128,  false)
  | `AsmCore.Process.FileBytes.unpack256  => some (256,  ``FastElfCore.fileBytesChunk_unpack256,  false)
  | `AsmCore.Process.FileBytes.unpack512  => some (512,  ``FastElfCore.fileBytesChunk_unpack512,  false)
  | `AsmCore.Process.FileBytes.unpack1024 => some (1024, ``FastElfCore.fileBytesChunk_unpack1024, false)
  | `AsmCore.Process.FileBytes.unpack2048 => some (2048, ``FastElfCore.fileBytesChunk_unpack2048, false)
  | `AsmCore.Process.FileBytes.unpack4096 => some (4096, ``FastElfCore.fileBytesChunk_unpack4096, true)
  | _ => none

partial def parseFbNode (env : Environment) (e : Expr) : Except String FbNode := do
  match e with
  | .const nm _ =>
    match env.find? nm with
    | some (.defnInfo val) => parseFbNode env val.value
    | _ => throw s!"parseFbNode: cannot unfold {nm}"
  | _ =>
    if e.isAppOfArity `AsmCore.Process.FileBytes.concat 2 then
      let args := e.getAppArgs
      let l ← parseFbNode env args[0]!
      let r ← parseFbNode env args[1]!
      let prf := mkAppN (Lean.mkConst ``FastElfCore.fileBytesChunk_concat)
        #[mkNatLit l.size, mkNatLit r.size, l.fnExpr, r.fnExpr, l.chunkPrf, r.chunkPrf]
      return .concat (l.size + r.size) l r e prf
    else
      match e.getAppFn with
      | .const nm _ =>
        match unpackChunkMeta? nm with
        | some (sz, thmName, is4096) =>
          let args := e.getAppArgs
          if args.size == 1 then
            let v ← parseNatLitMeta args[0]!
            let prf := mkApp (Lean.mkConst thmName) args[0]!
            return .leaf sz e v is4096 prf
          else
            throw s!"parseFbNode: unexpected arity {args.size} for {nm}"
        | none => throw s!"parseFbNode: unexpected builder {nm}"
      | _ => throw "parseFbNode: unexpected builder expr"

partial def countConsTail (e : Expr) : Option Nat :=
  if e.isAppOfArity ``List.nil 1 then some 0
  else if e.isAppOfArity ``List.cons 3 then
    (countConsTail e.appArg!).map (· + 1)
  else none

/-- Parse a `FileBytes` root expression `f tail` into `(node, tailExpr, tailLen, full4096Bytes)`. -/
def parseFileBytesRoot (env : Environment) (e : Expr) :
    Option (FbNode × Expr × Nat × Nat) := do
  let (fnE, tailE) ←
    if e.isAppOfArity `AsmCore.Process.FileBytes.concat 3 then
      let args := e.getAppArgs
      some (mkApp2 (Lean.mkConst `AsmCore.Process.FileBytes.concat) args[0]! args[1]!, args[2]!)
    else
      match e.getAppFn with
      | .const nm _ =>
        match unpackChunkMeta? nm with
        | some _ =>
          let args := e.getAppArgs
          if args.size == 2 then some (mkApp e.getAppFn args[0]!, args[1]!) else none
        | none => none
      | _ => none
  let tailLen ← countConsTail tailE
  let node ← (parseFbNode env fnE).toOption
  -- Count the leading contiguous 4096-byte leaf prefix.
  let rec leading4096 : FbNode → Nat × Bool
    | .leaf sz _ _ is4096 _ => if is4096 && sz == 4096 then (4096, true) else (0, false)
    | .concat _ l r _ _ =>
      let (nl, allL) := leading4096 l
      if allL then
        let (nr, allR) := leading4096 r
        (nl + nr, allR)
      else
        (nl, false)
  let (full4096Bytes, _) := leading4096 node
  some (node, tailE, tailLen, full4096Bytes)

/-- Build `(chunkExpr, hDrop : (node.fnExpr tailE).drop k = chunkExpr)` in `O(log N)` proof nodes
for any `k ≤ node.size` aligned to internal `FileBytes` chunk boundaries (every multiple of `4096`
within `full4096Bytes`, plus `k = node.size`). When `k < full4096Bytes` and `k % 4096 = 0`, also
returns `some (v, restE)` with `chunkExpr = FileBytes.unpack4096 v restE`. -/
partial def mkFbDropProof (node : FbNode) (tailE : Expr) (k : Nat) :
    Except String (Expr × Expr × Option (Nat × Expr)) := do
  let bv8ListTy := mkApp (Lean.mkConst ``List [Level.zero]) (mkApp (Lean.mkConst ``BitVec) (mkNatLit 8))
  if k == 0 then
    match node with
    | .leaf sz fnE v is4096 _ =>
      let cur := mkApp fnE tailE
      let hRefl := mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) bv8ListTy cur
      return (cur, hRefl, if is4096 && sz == 4096 then some (v, tailE) else none)
    | .concat _ l r _ _ =>
      let (res, hSub, page?) ← mkFbDropProof l (mkApp r.fnExpr tailE) 0
      let hWrap := mkAppN (Lean.mkConst ``FastElfCore.fileBytesChunk_concat_drop_lt)
        #[l.fnExpr, r.fnExpr, tailE, mkNatLit 0, res, hSub]
      return (res, hWrap, page?)
  else if k == node.size then
    let hExact := mkAppN (Lean.mkConst ``FastElfCore.fileBytesChunk_drop_exact)
      #[mkNatLit node.size, node.fnExpr, node.chunkPrf, tailE]
    return (tailE, hExact, none)
  else
    match node with
    | .leaf sz _ _ _ _ =>
      throw s!"mkFbDropProof: unaligned offset {k} inside {sz}-byte leaf"
    | .concat _ l r _ _ =>
      if k ≥ l.size then
        let rem := k - l.size
        let (res, hSub, page?) ← mkFbDropProof r tailE rem
        let hGe := mkAppN (Lean.mkConst ``FastElfCore.fileBytesChunk_concat_drop_ge)
          #[mkNatLit l.size, l.fnExpr, r.fnExpr, l.chunkPrf, tailE, mkNatLit k, mkNatLit rem,
            mkNatEqRefl k]
        let cur := mkApp (mkApp2 (Lean.mkConst `AsmCore.Process.FileBytes.concat) l.fnExpr r.fnExpr) tailE
        let lhs := mkApp3 (Lean.mkConst ``List.drop [Level.zero])
          (mkApp (Lean.mkConst ``BitVec) (mkNatLit 8)) (mkNatLit k) cur
        let mid := mkApp3 (Lean.mkConst ``List.drop [Level.zero])
          (mkApp (Lean.mkConst ``BitVec) (mkNatLit 8)) (mkNatLit rem) (mkApp r.fnExpr tailE)
        let hTrans := mkAppN (Lean.mkConst ``Eq.trans [Level.one]) #[bv8ListTy, lhs, mid, res, hGe, hSub]
        return (res, hTrans, page?)
      else
        let (res, hSub, page?) ← mkFbDropProof l (mkApp r.fnExpr tailE) k
        let hWrap := mkAppN (Lean.mkConst ``FastElfCore.fileBytesChunk_concat_drop_lt)
          #[l.fnExpr, r.fnExpr, tailE, mkNatLit k, res, hSub]
        return (res, hWrap, page?)

/-- Build a balanced lazy 4 KiB `ByteTree` over `nPages` pages starting at byte offset `off`
(`off % 4096 == 0`, `off + nPages * 4096 ≤ full4096Bytes`), returning `(treeExpr, matchesPrf)`
where `matchesPrf : treeExpr.Matches ((bytesE.drop off).take (nPages * 4096))`. -/
partial def mkBalancedPagesTreeAndProof (bytesE : Expr) (node : FbNode) (tailE : Expr)
    (fileSize : Nat) (hLen : Expr) (off nPages : Nat) : Except String (Expr × Expr) := do
  if nPages == 0 then
    throw "mkBalancedPagesTreeAndProof: nPages = 0"
  else if nPages == 1 then
    let (_, hDrop, page?) ← mkFbDropProof node tailE off
    let some (v, restE) := page?
      | throw s!"mkBalancedPagesTreeAndProof: expected 4096-byte leaf at offset {off}"
    if v == 0 then
      let treeE := mkApp (Lean.mkConst ``ProofLib.Core.FastExec.ByteTree.zeroTree) (mkNatLit 4096)
      let prf := mkAppN (Lean.mkConst ``zeroTree4096_matches_drop)
        #[bytesE, restE, mkNatLit off, hDrop]
      return (treeE, prf)
    else
      let treeE := mkApp (Lean.mkConst ``natToByteTree4096) (mkNatLit v)
      let prf := mkAppN (Lean.mkConst ``natToByteTree4096_matches_drop)
        #[bytesE, restE, mkNatLit off, mkNatLit v, hDrop]
      return (treeE, prf)
  else
    let leftPages := nPages / 2
    let rightPages := nPages - leftPages
    let leftBytes := leftPages * 4096
    let rightBytes := rightPages * 4096
    let (lTree, lPrf) ← mkBalancedPagesTreeAndProof bytesE node tailE fileSize hLen off leftPages
    let (rTree, rPrf) ← mkBalancedPagesTreeAndProof bytesE node tailE fileSize hLen (off + leftBytes) rightPages
    let treeE := mkAppN (Lean.mkConst ``ProofLib.Core.FastExec.ByteTree.node)
      #[mkNatLit leftBytes, lTree, rTree]
    let prf := mkAppN (Lean.mkConst ``matches_node_take_at)
      #[lTree, rTree, bytesE, mkNatLit off, mkNatLit leftBytes, mkNatLit rightBytes,
        mkNatLit fileSize, hLen, mkEqReflTrue, lPrf, rPrf]
    return (treeE, prf)

/-- `elab_mutant_parse_certs <stem> from <bytesId> <imgId> <addrsId>`:
Synthesizes the public compiled ELF descriptor `<stem>_desc : FastElfCore.FastElfDesc`,
pre-built lazy 4 KiB `<stem>_baseSegs : List FastRegion`, and zero-full-scan kernel-checked
certificate theorems (`<stem>_desc_ok`, `<stem>_parse`, `<stem>_baseSegs_lookup`, and
`<stem>_resolveAddrs`). -/
syntax (name := elabMutantParseCertsCmd)
  "elab_mutant_parse_certs " ident " from " ident ident ident : command

@[command_elab elabMutantParseCertsCmd]
def elabMutantParseCerts : CommandElab := fun stx => do
  match stx with
  | `(elab_mutant_parse_certs $stemStx:ident from $bytesId:ident $imgId:ident $addrsId:ident) =>
    let stem := stemStx.getId
    let currNs ← getCurrNamespace
    let mkDeclName (suffix : String) : Name :=
      currNs ++ Name.mkSimple s!"{stem}_{suffix}"
    let (bytesName, imgName, addrsName) ← liftTermElabM do
      let b ← resolveGlobalConstNoOverload bytesId
      let i ← resolveGlobalConstNoOverload imgId
      let a ← resolveGlobalConstNoOverload addrsId
      return (b, i, a)
    let env ← getEnv
    let bytesVal ← match env.find? bytesName with
      | some (.defnInfo val) => pure val.value
      | _ => throwError "elab_mutant_parse_certs: {bytesName} is not a definition"
    let ba ← match extractByteArrayFromExpr env bytesVal with
      | .ok ba => pure ba
      | .error err => throwError "elab_mutant_parse_certs: {err}"
    let summary ← match parseMetaElfSummary ba with
      | .ok s => pure s
      | .error err => throwError "elab_mutant_parse_certs: {err}"
    let bytesE := Lean.mkConst bytesName
    let imgE := Lean.mkConst imgName
    let addrsE := Lean.mkConst addrsName
    let imgSegsE := mkApp (Lean.mkConst ``AsmCore.Process.ElfImage.segments) imgE
    let descE := metaSummaryToDescExpr summary
    let eqTrue := mkEqReflTrue
    let bv8ListTy := mkApp (Lean.mkConst ``List [Level.zero]) (mkApp (Lean.mkConst ``BitVec) (mkNatLit 8))
    let symListTy :=
      mkApp (Lean.mkConst ``List [Level.zero])
        (mkApp2 (Lean.mkConst ``Prod [Level.zero, Level.zero])
          (Lean.mkConst ``String) (mkApp (Lean.mkConst ``BitVec) (mkNatLit 64)))
    let fbRoot? := parseFileBytesRoot env bytesVal

    -- 1. Public descriptor (`<stem>_desc : FastElfCore.FastElfDesc`) and parse certificate
    --    (`fastCheckElfDesc bytes <stem>_desc = true`). Uses zero-full-scan `fastCheckElfDescFor_of_with`
    --    whenever `bytes` has the standard `file_bytes%` `FileBytes.unpack4096` tree shape.
    let descName := mkDeclName "desc"
    let descTy := Lean.mkConst ``AtomSep.Process.FastElfDesc
    liftTermElabM <| Lean.withExporting (isExporting := true) do
      Lean.addAndCompile (.defnDecl (Lean.mkDefinitionValEx descName [] descTy descE
        (.regular 0) .safe [descName]))
    let descRef := Lean.mkConst descName
    let descOkName := mkDeclName "desc_ok"
    let descOkTy := mkBoolEqTrue (mkApp2 (Lean.mkConst ``AtomSep.Process.fastCheckElfDesc) bytesE descRef)

    let mut lenThm? : Option Expr := none
    if let some (fbNode, fbTailE, fbTailLen, full4096Bytes) := fbRoot? then
      if fbNode.size + fbTailLen == summary.fileSize then
        let lenName := mkDeclName "bytes_len"
        let lenTy := mkApp3 (Lean.mkConst ``Eq [Level.one]) (Lean.mkConst ``Nat)
          (mkApp2 (Lean.mkConst ``List.length [Level.zero]) (mkApp (Lean.mkConst ``BitVec) (mkNatLit 8)) bytesE)
          (mkNatLit summary.fileSize)
        let lenPrf := mkAppN (Lean.mkConst ``FastElfCore.fileBytesChunk_length)
          #[mkNatLit fbNode.size, mkNatLit fbTailLen, mkNatLit summary.fileSize,
            fbNode.fnExpr, fbNode.chunkPrf, fbTailE, mkNatEqRefl fbTailLen, mkNatEqRefl summary.fileSize]
        liftTermElabM <| addDecl (.thmDecl {
          name := lenName
          levelParams := []
          type := lenTy
          value := lenPrf
        })
        lenThm? := some (Lean.mkConst lenName)

        let align4096 (off : Nat) : Nat := Nat.min ((off / 4096) * 4096) full4096Bytes
        let shBase := align4096 summary.eShoff
        let symBase := align4096 (summary.symStart?.getD summary.eShoff)
        let strLastBase := align4096 (summary.strLast?.getD summary.eShoff)
        match (mkFbDropProof fbNode fbTailE shBase,
               mkFbDropProof fbNode fbTailE symBase,
               mkFbDropProof fbNode fbTailE strLastBase) with
        | (.ok (shChunk, hSh, _), .ok (symChunk, hSym, _), .ok (strChunk, hStr, _)) =>
          let descWithName := mkDeclName "desc_with_ok"
          let descWithTy := mkBoolEqTrue <| mkAppN (Lean.mkConst ``FastElfCore.fastCheckElfDescForWith)
            #[Lean.mkConst ``Arm64.Process.arm64ElfCfg, bytesE, mkNatLit summary.fileSize,
              mkNatLit shBase, shChunk, mkNatLit symBase, symChunk,
              mkNatLit strLastBase, strChunk, descRef]
          liftTermElabM <| addDecl (.thmDecl {
            name := descWithName
            levelParams := []
            type := descWithTy
            value := eqTrue
          })
          let descOkPrf := mkAppN (Lean.mkConst ``FastElfCore.fastCheckElfDescFor_of_with)
            #[Lean.mkConst ``Arm64.Process.arm64ElfCfg, bytesE, shChunk, symChunk, strChunk,
              mkNatLit summary.fileSize, mkNatLit shBase, mkNatLit symBase, mkNatLit strLastBase,
              descRef, Lean.mkConst lenName, hSh, hSym, hStr, Lean.mkConst descWithName]
          liftTermElabM <| addDecl (.thmDecl {
            name := descOkName
            levelParams := []
            type := descOkTy
            value := descOkPrf
          })
        | _ =>
          liftTermElabM <| addDecl (.thmDecl {
            name := descOkName
            levelParams := []
            type := descOkTy
            value := eqTrue
          })
      else
        liftTermElabM <| addDecl (.thmDecl {
          name := descOkName
          levelParams := []
          type := descOkTy
          value := eqTrue
        })
    else
      liftTermElabM <| addDecl (.thmDecl {
        name := descOkName
        levelParams := []
        type := descOkTy
        value := eqTrue
      })

    -- 2. Assemble `<stem>_parse : ElfImage.parse bytes = .ok img`.
    --    Fast O(1) path when `img` is defined via `desc.toElfImage bytes` and `parseSymbolsOrEmpty`;
    --    falls back to per-256-KiB chunk certificates for legacy `elf_image%` witnesses.
    let parseName := mkDeclName "parse"
    let parseTy :=
      mkApp3 (Lean.mkConst ``Eq [Level.one])
        (mkApp2 (Lean.mkConst ``Except [Level.zero, Level.zero])
          (Lean.mkConst ``String) (Lean.mkConst ``Arm64.Process.ElfImage))
        (mkApp (Lean.mkConst ``Arm64.Process.ElfImage.parse) bytesE)
        (mkApp3 (Lean.mkConst ``Except.ok [Level.zero, Level.zero])
          (Lean.mkConst ``String) (Lean.mkConst ``Arm64.Process.ElfImage) imgE)

    let fastImgMatch : Bool ← liftTermElabM do
      let expectedImg := mkApp2 (Lean.mkConst ``mkElfImageFromDesc) descRef bytesE
      -- Fast structural check on `val.value`: avoid expensive WHNF on `elf_image%` literals.
      match (← getEnv).find? imgName with
      | some (.defnInfo val) =>
        if val.value.isAppOf ``mkElfImageFromDesc then
          Lean.Meta.isDefEq imgE expectedImg
        else
          pure false
      | _ => pure false

    let segsArr := summary.segments.toArray
    if fastImgMatch then
      let parsePrf := mkAppN (Lean.mkConst ``parse_of_desc_eq)
        #[bytesE, descRef, Lean.mkConst descOkName]
      liftTermElabM <| addDecl (.thmDecl {
        name := parseName
        levelParams := []
        type := parseTy
        value := parsePrf
      })
    else
      -- Legacy 256 KiB chunk certificates per segment
      let chunkSize : Nat := 262144
      let mut segBytesPrfs : Array (Expr × Expr) := #[]
      for segIdx in [0:segsArr.size] do
        let seg := segsArr[segIdx]!
        let segDescE := metaSegToExpr seg
        let rBytesE := mkApp2 (Lean.mkConst ``segBytesAt) (mkNatLit segIdx) imgSegsE
        let segBytesOkName := mkDeclName s!"seg{segIdx}_bytes_eq"
        let segBytesEqTy :=
          mkApp3 (Lean.mkConst ``Eq [Level.one]) bv8ListTy rBytesE
            (mkApp2 (Lean.mkConst ``AtomSep.Process.FastSegDesc.toBytes) bytesE segDescE)
        let segBytesPrf : Expr ← do
          if seg.fileLen == 0 then
            let zName := mkDeclName s!"seg{segIdx}_zeros_ok"
            let zTy := mkBoolEqTrue (mkApp2 (Lean.mkConst ``fastMatchZerosExact) (mkNatLit seg.padLen) rBytesE)
            liftTermElabM <| addDecl (.thmDecl {
              name := zName
              levelParams := []
              type := zTy
              value := eqTrue
            })
            pure <| mkAppN (Lean.mkConst ``segBytes_eq_of_zeros)
              #[bytesE, rBytesE, segDescE, mkNatEqRefl 0, Lean.mkConst zName]
          else
            let mut off : Nat := 0
            let mut chunkIdx : Nat := 0
            let mut prevTakePrf : Expr :=
              mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) bv8ListTy
                (mkApp (Lean.mkConst ``List.nil [Level.zero]) (mkApp (Lean.mkConst ``BitVec) (mkNatLit 8)))
            while off + chunkSize < seg.fileLen do
              let cName := mkDeclName s!"seg{segIdx}_c{chunkIdx}_ok"
              let cTy := mkBoolEqTrue <| mkAppN (Lean.mkConst ``fastMatchSliceAt)
                #[bytesE, rBytesE, mkNatLit (seg.fileStart + off), mkNatLit off, mkNatLit chunkSize]
              liftTermElabM <| addDecl (.thmDecl {
                name := cName
                levelParams := []
                type := cTy
                value := eqTrue
              })
              prevTakePrf := mkAppN (Lean.mkConst ``take_append_slice_of_match)
                #[bytesE, rBytesE, mkNatLit seg.fileStart, mkNatLit off, mkNatLit chunkSize,
                  prevTakePrf, Lean.mkConst cName]
              off := off + chunkSize
              chunkIdx := chunkIdx + 1
            let remLen := seg.fileLen - off
            let tailName := mkDeclName s!"seg{segIdx}_c{chunkIdx}_ok"
            let tailTy := mkBoolEqTrue <| mkAppN (Lean.mkConst ``fastMatchSliceAndPadAt)
              #[bytesE, rBytesE, mkNatLit (seg.fileStart + off), mkNatLit off,
                mkNatLit remLen, mkNatLit seg.padLen]
            liftTermElabM <| addDecl (.thmDecl {
              name := tailName
              levelParams := []
              type := tailTy
              value := eqTrue
            })
            pure <| mkAppN (Lean.mkConst ``segBytes_eq_of_take_and_tail)
              #[bytesE, rBytesE, segDescE, mkNatLit off, mkNatLit remLen,
                mkNatEqRefl seg.fileLen, prevTakePrf, Lean.mkConst tailName]
        liftTermElabM <| addDecl (.thmDecl {
          name := segBytesOkName
          levelParams := []
          type := segBytesEqTy
          value := segBytesPrf
        })
        segBytesPrfs := segBytesPrfs.push (segDescE, Lean.mkConst segBytesOkName)

      let segTy := Lean.mkConst ``AtomSep.Process.FastSegDesc
      let mut dsTailE := mkApp (Lean.mkConst ``List.nil [Level.zero]) segTy
      let mut segsEqPrf : Expr :=
        mkAppN (Lean.mkConst ``segs_eq_nil_at) #[bytesE, imgSegsE, mkNatLit segsArr.size, eqTrue]
      for revIdx in [0:segsArr.size] do
        let segIdx := segsArr.size - 1 - revIdx
        let (segDescE, hBytesE) := segBytesPrfs[segIdx]!
        segsEqPrf := mkAppN (Lean.mkConst ``segs_eq_cons_at)
          #[bytesE, segDescE, dsTailE, imgSegsE, mkNatLit segIdx, eqTrue, hBytesE, segsEqPrf]
        dsTailE := mkApp3 (Lean.mkConst ``List.cons [Level.zero]) segTy segDescE dsTailE

      let hSymsRefl :=
        mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) symListTy
          (mkApp (Lean.mkConst ``parseSymbolsOrEmpty) bytesE)
      let parsePrf := mkAppN (Lean.mkConst ``parse_of_desc_and_segs)
        #[bytesE, descRef, imgE, Lean.mkConst descOkName, eqTrue, hSymsRefl, segsEqPrf]
      liftTermElabM <| addDecl (.thmDecl {
        name := parseName
        levelParams := []
        type := parseTy
        value := parsePrf
      })

    -- 3. Pre-built lazy 4 KiB `<stem>_baseSegs : List FastRegion` and exact cell-level lookup
    --    certificate `<stem>_baseSegs_lookup : ∀ a, FastRegion.lookup <stem>_baseSegs a = Snapshot.loadCellAt img.segments a`.
    let baseSegsName := mkDeclName "baseSegs"
    let baseSegsLookupName := mkDeclName "baseSegs_lookup"
    let fastRegTy := Lean.mkConst ``ProofLib.Core.FastExec.FastRegion
    let fastRegListTy := mkApp (Lean.mkConst ``List [Level.zero]) fastRegTy
    let segTy := Lean.mkConst ``AtomSep.Process.FastSegDesc
    let mut builtFastBaseSegs := false

    if let (some (fbNode, fbTailE, _, full4096Bytes), some hLenE) := (fbRoot?, lenThm?) then
      let allAligned := segsArr.all fun seg =>
        seg.fileLen == 0 || (seg.fileStart % 4096 == 0 && seg.fileStart ≤ full4096Bytes)
      if allAligned then
        let mut segTreeItems : Array (MetaSegDesc × Expr × Expr × Expr) := #[]
        let mut okAll := true
        for segIdx in [0:segsArr.size] do
          let seg := segsArr[segIdx]!
          let segDescE := metaSegToExpr seg
          let buildSeg : Except String (Expr × Expr) := do
            if seg.fileLen == 0 then
              let tE := mkApp (Lean.mkConst ``ProofLib.Core.FastExec.ByteTree.zeroTree) (mkNatLit seg.padLen)
              let pE := mkAppN (Lean.mkConst ``matches_seg_bss) #[bytesE, segDescE, mkNatEqRefl 0]
              return (tE, pE)
            else
              let avail4096 := (full4096Bytes - seg.fileStart) / 4096
              let nFull := Nat.min (seg.fileLen / 4096) avail4096
              let fullBytes := nFull * 4096
              let remLen := seg.fileLen - fullBytes
              let (fileTreeE, filePrfE) ← do
                if nFull == 0 then
                  let (remChunk, hRemDrop, _) ← mkFbDropProof fbNode fbTailE seg.fileStart
                  let tE := mkApp2 (Lean.mkConst ``ProofLib.Core.FastExec.takeBytesTree) (mkNatLit remLen) remChunk
                  let pE := mkAppN (Lean.mkConst ``takeBytesTree_matches_drop)
                    #[bytesE, remChunk, mkNatLit seg.fileStart, mkNatLit remLen,
                      mkNatLit summary.fileSize, hLenE, eqTrue, hRemDrop]
                  pure (tE, pE)
                else if remLen == 0 then
                  mkBalancedPagesTreeAndProof bytesE fbNode fbTailE summary.fileSize hLenE seg.fileStart nFull
                else
                  let (fullTree, fullPrf) ←
                    mkBalancedPagesTreeAndProof bytesE fbNode fbTailE summary.fileSize hLenE seg.fileStart nFull
                  let remOff := seg.fileStart + fullBytes
                  let (remChunk, hRemDrop, _) ← mkFbDropProof fbNode fbTailE remOff
                  let remTree := mkApp2 (Lean.mkConst ``ProofLib.Core.FastExec.takeBytesTree) (mkNatLit remLen) remChunk
                  let remPrf := mkAppN (Lean.mkConst ``takeBytesTree_matches_drop)
                    #[bytesE, remChunk, mkNatLit remOff, mkNatLit remLen,
                      mkNatLit summary.fileSize, hLenE, eqTrue, hRemDrop]
                  let combTree := mkAppN (Lean.mkConst ``ProofLib.Core.FastExec.ByteTree.node)
                    #[mkNatLit fullBytes, fullTree, remTree]
                  let combPrf := mkAppN (Lean.mkConst ``matches_node_take_at)
                    #[fullTree, remTree, bytesE, mkNatLit seg.fileStart, mkNatLit fullBytes,
                      mkNatLit remLen, mkNatLit summary.fileSize, hLenE, eqTrue, fullPrf, remPrf]
                  pure (combTree, combPrf)
              if seg.padLen == 0 then
                let pE := mkAppN (Lean.mkConst ``matches_seg_no_pad)
                  #[fileTreeE, bytesE, segDescE, mkNatEqRefl 0, filePrfE]
                return (fileTreeE, pE)
              else
                let padTree := mkApp (Lean.mkConst ``ProofLib.Core.FastExec.ByteTree.zeroTree) (mkNatLit seg.padLen)
                let totTree := mkAppN (Lean.mkConst ``ProofLib.Core.FastExec.ByteTree.node)
                  #[mkNatLit seg.fileLen, fileTreeE, padTree]
                let pE := mkAppN (Lean.mkConst ``matches_seg_with_pad)
                  #[fileTreeE, bytesE, segDescE, mkNatLit summary.fileSize, hLenE, eqTrue, filePrfE]
                return (totTree, pE)
          match buildSeg with
          | .ok (tE, pE) => segTreeItems := segTreeItems.push (seg, segDescE, tE, pE)
          | .error _ => okAll := false
        if okAll then
          -- Define each segment's `ByteTree` as an independent `@[expose]` def so Lean's kernel
          -- and external checkers share subtrees cleanly and keep each decl small.
          let mut fastRegExprs : Array (Expr × Expr × Expr × Expr) := #[]
          for segIdx in [0:segTreeItems.size] do
            let (seg, segDescE, treeE, matchPrfE) := segTreeItems[segIdx]!
            let treeDefName := mkDeclName s!"seg{segIdx}_tree"
            liftTermElabM <| Lean.withExporting (isExporting := true) do
              Lean.addDecl (.defnDecl (Lean.mkDefinitionValEx treeDefName []
                (Lean.mkConst ``ProofLib.Core.FastExec.ByteTree) treeE
                (.regular 0) .safe [treeDefName]))
            let treeRef := Lean.mkConst treeDefName
            let matchThmName := mkDeclName s!"seg{segIdx}_tree_matches"
            let matchThmTy := mkApp2 (Lean.mkConst ``ProofLib.Core.FastExec.ByteTree.Matches)
              treeRef (mkApp2 (Lean.mkConst ``AtomSep.Process.FastSegDesc.toBytes) bytesE segDescE)
            liftTermElabM <| addDecl (.thmDecl {
              name := matchThmName
              levelParams := []
              type := matchThmTy
              value := matchPrfE
            })
            let permE := mkAppN (Lean.mkConst ``AsmCore.Perm.mk)
              #[toExpr seg.permR, toExpr seg.permW, toExpr seg.permX]
            let frE := mkAppN (Lean.mkConst ``ProofLib.Core.FastExec.FastRegion.mk)
              #[Arm64.IncludeBytes.bv64Expr seg.start,
                mkNatLit seg.regionSize,
                permE,
                mkNatLit seg.nonAnonLen,
                treeRef]
            fastRegExprs := fastRegExprs.push (segDescE, treeRef, frE, Lean.mkConst matchThmName)

          let baseSegsE := Arm64.IncludeBytes.listExpr fastRegTy (fastRegExprs.toList.map (·.2.2.1))
          liftTermElabM <| Lean.withExporting (isExporting := true) do
            Lean.addDecl (.defnDecl (Lean.mkDefinitionValEx baseSegsName [] fastRegListTy baseSegsE
              (.regular 0) .safe [baseSegsName]))

          let mut dsTailE := mkApp (Lean.mkConst ``List.nil [Level.zero]) segTy
          let mut rsTailE := mkApp (Lean.mkConst ``List.nil [Level.zero]) fastRegTy
          let mut lookupPrf : Expr := mkApp (Lean.mkConst ``fastRegion_lookup_nil) bytesE
          for revIdx in [0:fastRegExprs.size] do
            let segIdx := fastRegExprs.size - 1 - revIdx
            let (segDescE, treeRef, frE, hMatchE) := fastRegExprs[segIdx]!
            let optSegTy := mkApp (Lean.mkConst ``Option [Level.zero]) segTy
            let someSegE := mkApp2 (Lean.mkConst ``Option.some [Level.zero]) segTy segDescE
            let hGetRefl := mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) optSegTy someSegE
            let hBound := mkAppN (Lean.mkConst ``boundsOk_at_idx)
              #[bytesE, descRef, segDescE, mkNatLit segIdx, Lean.mkConst descOkName, hGetRefl]
            lookupPrf := mkAppN (Lean.mkConst ``fastRegion_lookup_cons_desc)
              #[segDescE, dsTailE, bytesE, treeRef, rsTailE, hBound, hMatchE, lookupPrf]
            dsTailE := mkApp3 (Lean.mkConst ``List.cons [Level.zero]) segTy segDescE dsTailE
            rsTailE := mkApp3 (Lean.mkConst ``List.cons [Level.zero]) fastRegTy frE rsTailE

          let fullLookupPrf := mkAppN (Lean.mkConst ``fastRegion_lookup_of_parse)
            #[bytesE, descRef, imgE, Lean.mkConst baseSegsName,
              Lean.mkConst descOkName, Lean.mkConst parseName, lookupPrf]
          let bv64Ty := mkApp (Lean.mkConst ``BitVec) (mkNatLit 64)
          let cellTy := Lean.mkConst ``ProofLib.Core.FastExec.Cell
          let lookupTy := Expr.forallE `a bv64Ty
            (mkApp3 (Lean.mkConst ``Eq [Level.one]) cellTy
              (mkApp2 (Lean.mkConst ``ProofLib.Core.FastExec.FastRegion.lookup)
                (Lean.mkConst baseSegsName) (Expr.bvar 0))
              (mkApp2 (Lean.mkConst ``AsmCore.Snapshot.loadCellAt) imgSegsE (Expr.bvar 0)))
            .default
          liftTermElabM <| addDecl (.thmDecl {
            name := baseSegsLookupName
            levelParams := []
            type := lookupTy
            value := fullLookupPrf
          })
          builtFastBaseSegs := true

    if !builtFastBaseSegs then
      let fallbackSegsE := mkApp2 (Lean.mkConst ``ProofLib.Core.FastExec.FastElfDesc.toFastRegions) descRef bytesE
      liftTermElabM <| Lean.withExporting (isExporting := true) do
        Lean.addDecl (.defnDecl (Lean.mkDefinitionValEx baseSegsName [] fastRegListTy fallbackSegsE
          (.regular 0) .safe [baseSegsName]))
      let bv64Ty := mkApp (Lean.mkConst ``BitVec) (mkNatLit 64)
      let cellTy := Lean.mkConst ``ProofLib.Core.FastExec.Cell
      let lookupTy := Expr.forallE `a bv64Ty
        (mkApp3 (Lean.mkConst ``Eq [Level.one]) cellTy
          (mkApp2 (Lean.mkConst ``ProofLib.Core.FastExec.FastRegion.lookup)
            (Lean.mkConst baseSegsName) (Expr.bvar 0))
          (mkApp2 (Lean.mkConst ``AsmCore.Snapshot.loadCellAt) imgSegsE (Expr.bvar 0)))
        .default
      let fallbackPrf := mkAppN (Lean.mkConst ``ProofLib.Core.FastExec.FastElfDesc.lookup_toFastRegions_eq_parseFor)
        #[Lean.mkConst ``Arm64.Process.arm64ElfCfg, descRef, bytesE, imgE,
          Lean.mkConst descOkName, Lean.mkConst parseName]
      liftTermElabM <| addDecl (.thmDecl {
        name := baseSegsLookupName
        levelParams := []
        type := lookupTy
        value := fallbackPrf
      })

    -- 4. Single-pass `.symtab` + `.strtab` certificate & `<stem>_resolveAddrs`
    --    (uses zero-prefix-scan `fastCheckCliElfAddrsSymtabWith` when `FileBytes` drop proof is available)
    let symtabOkName := mkDeclName "symtab_ok"
    let resolveName := mkDeclName "resolveAddrs"
    let resolveTy :=
      mkApp3 (Lean.mkConst ``Eq [Level.one])
        (mkApp2 (Lean.mkConst ``Except [Level.zero, Level.zero])
          (Lean.mkConst ``String) (Lean.mkConst ``CryptoVerification.SignalSession.CliElfAddrs))
        (mkApp2 (Lean.mkConst ``CryptoVerification.SignalSession.resolveCliElfAddrs) bytesE imgE)
        (mkApp3 (Lean.mkConst ``Except.ok [Level.zero, Level.zero])
          (Lean.mkConst ``String) (Lean.mkConst ``CryptoVerification.SignalSession.CliElfAddrs) addrsE)
    let resolvePrf ← match summary.symStart? with
      | some symStart =>
        if symStart ≤ summary.eShoff then
          let mut usedFastSym := false
          let mut resExpr := eqTrue
          if let (some (fbNode, fbTailE, _, full4096Bytes), some hLenE) := (fbRoot?, lenThm?) then
            let symBase := Nat.min ((symStart / 4096) * 4096) full4096Bytes
            if let .ok (symChunk, hSymDrop, _) := mkFbDropProof fbNode fbTailE symBase then
              let symTy := mkBoolEqTrue <| mkAppN (Lean.mkConst ``fastCheckCliElfAddrsSymtabWith)
                #[bytesE, symChunk, mkNatLit summary.fileSize, mkNatLit symBase, mkNatLit symStart, addrsE]
              liftTermElabM <| addDecl (.thmDecl {
                name := symtabOkName
                levelParams := []
                type := symTy
                value := eqTrue
              })
              let hBaseLe := mkAppN (Lean.mkConst ``Nat.le_of_ble_eq_true)
                #[mkNatLit symBase, mkNatLit symStart, eqTrue]
              resExpr := mkAppN (Lean.mkConst ``resolveCliElfAddrs_of_fastCheckWith)
                #[bytesE, symChunk, imgE, mkNatLit summary.fileSize, mkNatLit symBase,
                  mkNatLit symStart, addrsE, Lean.mkConst parseName, hLenE, hBaseLe, hSymDrop,
                  Lean.mkConst symtabOkName]
              usedFastSym := true
          if usedFastSym then
            pure resExpr
          else
            let symTy := mkBoolEqTrue <| mkAppN (Lean.mkConst ``fastCheckCliElfAddrsSymtabAt)
              #[bytesE, mkNatLit summary.fileSize, mkNatLit symStart, addrsE]
            liftTermElabM <| addDecl (.thmDecl {
              name := symtabOkName
              levelParams := []
              type := symTy
              value := eqTrue
            })
            pure <| mkAppN (Lean.mkConst ``resolveCliElfAddrs_of_fastCheckAt)
              #[bytesE, imgE, mkNatLit summary.fileSize, mkNatLit symStart, addrsE,
                Lean.mkConst parseName, Lean.mkConst symtabOkName]
        else
          let symTy := mkBoolEqTrue <| mkApp2 (Lean.mkConst ``fastCheckCliElfAddrsSymtab) bytesE addrsE
          liftTermElabM <| addDecl (.thmDecl {
            name := symtabOkName
            levelParams := []
            type := symTy
            value := eqTrue
          })
          pure <| mkAppN (Lean.mkConst ``resolveCliElfAddrs_of_fastCheck)
            #[bytesE, imgE, addrsE, Lean.mkConst parseName, Lean.mkConst symtabOkName]
      | none =>
        let symTy := mkBoolEqTrue <| mkApp2 (Lean.mkConst ``fastCheckCliElfAddrsSymtab) bytesE addrsE
        liftTermElabM <| addDecl (.thmDecl {
          name := symtabOkName
          levelParams := []
          type := symTy
          value := eqTrue
        })
        pure <| mkAppN (Lean.mkConst ``resolveCliElfAddrs_of_fastCheck)
          #[bytesE, imgE, addrsE, Lean.mkConst parseName, Lean.mkConst symtabOkName]
    liftTermElabM <| addDecl (.thmDecl {
      name := resolveName
      levelParams := []
      type := resolveTy
      value := resolvePrf
    })
  | _ => throwUnsupportedSyntax

end Symbolic.BugInjection.Proofs.CliExec.FastElfFull
end
