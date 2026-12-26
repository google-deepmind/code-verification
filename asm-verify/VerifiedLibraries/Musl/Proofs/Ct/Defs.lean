/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Effects.ABI
import ProofLib.Arm64.Sep.Tactics

/-!
# Shared Constant-Time Definitions & Canonical Musl/Zig Memop Word Tables (`VerifiedLibraries.Musl.Proofs.Ct.Defs`)

Position-independent constant-time (`ReachesEffAt` / `ctTraceOwn`) vocabulary, `CodeAtomLoaded`
transport bridges, and canonical zero-relocation machine-word tables for:
- musl 1.2.5 AArch64 assembly `memset` (`memsetWords`, 65 words = 260 B) and its small-buffer
  prefix (`memsetSmallWords`, 32 words = 128 B, `n ≤ 96`);
- musl 1.2.5 AArch64 assembly `memcpy` (`memcpyWords`, 99 words = 396 B) and its small-buffer
  prefixes (`memcpySmallWords`, 64 words = 256 B, `n ≤ 128`; `memcpyLe32Words`, 35 words = 140 B,
  `n ≤ 32`);
- Zig 0.17.1 `compiler_rt` AArch64 `memmove` (`memmoveWords`, 95 words = 380 B) and its
  small-buffer prefix (`memmoveSmallWords`, 49 words = 196 B, `n ≤ 63`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Ct

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Effects AtomSep.ABI.V2

/-! ## 1. Word-List Code Encoding & Persistent CT Code Context -/

/-- Little-endian byte encoding of a list of 32-bit AArch64 instruction words. -/
@[expose] public def codeWords : List (BitVec 32) → List (BitVec 8)
  | [] => []
  | w :: ws => leBytes32 w ++ codeWords ws

public theorem codeWords_length (ws : List (BitVec 32)) :
    (codeWords ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [codeWords, List.length_append, leBytes32, List.length_cons, List.length_nil, ih]
    omega

public theorem codeWords_append (ws1 ws2 : List (BitVec 32)) :
    codeWords (ws1 ++ ws2) = codeWords ws1 ++ codeWords ws2 := by
  induction ws1 with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.cons_append, codeWords, ih, List.append_assoc]

public theorem codeWords_take_append_drop (ws : List (BitVec 32)) (k : Nat) :
    codeWords ws = codeWords (ws.take k) ++ codeWords (ws.drop k) := by
  rw [← codeWords_append, List.take_append_drop]

public theorem codeWords_slice_word (ws : List (BitVec 32)) (idx : Nat) (h : idx < ws.length) :
    ((codeWords ws).drop (4 * idx)).take 4 = leBytes32 (ws[idx]'h) := by
  induction ws generalizing idx with
  | nil => cases h
  | cons w rest ih =>
    cases idx with
    | zero => simp [codeWords, leBytes32]
    | succ j =>
      have h4 : 4 * (j + 1) = (leBytes32 w).length + 4 * j := by simp [leBytes32]; omega
      simp only [codeWords, h4, List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.nil_append, List.getElem_cons_succ]
      exact ih j (Nat.lt_of_succ_lt_succ h)

public theorem pc_add_4_idx_align {base : BitVec 64} (hbase : base.toNat % 4 = 0) (idx : Nat) :
    (base + BitVec.ofNat 64 (4 * idx)).toNat % 4 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hpow : 4 ∣ 2 ^ 64 := ⟨2 ^ 62, by decide⟩
  have hm1 : (4 * idx) % 2 ^ 64 % 4 = 0 := by
    rw [Nat.mod_mod_of_dvd _ hpow]
    omega
  rw [Nat.mod_mod_of_dvd _ hpow]
  omega

public theorem pc_add_4_succ (base : BitVec 64) (idx : Nat) :
    (base + BitVec.ofNat 64 (4 * idx)) + 4#64 = base + BitVec.ofNat 64 (4 * (idx + 1)) := by
  rw [BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
  congr 2

/-- Persistent CT-mode code and resource bundle for a function stored as `ws` at `base`. -/
@[expose] public def ctCodeCtx (base : BitVec 64) (ws : List (BitVec 32)) : SepProp :=
  codeAt base (codeWords ws) ∗ effectsIgnored ∗ ditOwn .discarded true ∗ memCreditsUnbounded

public instance instSepPersistentCtCodeCtx (base : BitVec 64) (ws : List (BitVec 32)) :
    SepPersistent (ctCodeCtx base ws) := by
  unfold ctCodeCtx; infer_instance

/-- Weaken `ctCodeCtx base ws` to any prefix `ws.take k`. -/
public theorem ctCodeCtx_take {base : BitVec 64} {ws : List (BitVec 32)} {k : Nat}
    (hlen : 4 * ws.length ≤ 2 ^ 64) :
    ctCodeCtx base ws ⊢ ctCodeCtx base (ws.take k) := by
  unfold ctCodeCtx
  have hsplit : codeWords ws = codeWords (ws.take k) ++ codeWords (ws.drop k) :=
    codeWords_take_append_drop ws k
  have hlen' : (codeWords (ws.take k)).length + (codeWords (ws.drop k)).length ≤ 2 ^ 64 := by
    rw [← List.length_append, ← hsplit, codeWords_length]
    exact hlen
  have hca : codeAt base (codeWords ws) ⊢ codeAt base (codeWords (ws.take k)) := by
    rw [hsplit, codeAt_append hlen']
    exact sepConj_elim_left _ _
  exact sepConj_mono_left _ hca

/-- Extract a contiguous subslice `(ws.drop off).take len` from `ctCodeCtx base ws`. -/
public theorem ctCodeCtx_subslice {base : BitVec 64} {ws : List (BitVec 32)} {off len : Nat}
    (hlen : 4 * ws.length ≤ 2 ^ 64) (hbnd : off + len ≤ ws.length) :
    ctCodeCtx base ws ⊢ ctCodeCtx (base + BitVec.ofNat 64 (4 * off)) ((ws.drop off).take len) := by
  unfold ctCodeCtx
  have h1 : codeWords ws = codeWords (ws.take off) ++ codeWords (ws.drop off) :=
    codeWords_take_append_drop ws off
  have h1len : (codeWords (ws.take off)).length + (codeWords (ws.drop off)).length ≤ 2 ^ 64 := by
    rw [← List.length_append, ← h1, codeWords_length]; exact hlen
  have htk : (codeWords (ws.take off)).length = 4 * off := by
    rw [codeWords_length, List.length_take, Nat.min_eq_left (by omega)]
  have h2 : codeWords (ws.drop off) =
      codeWords ((ws.drop off).take len) ++ codeWords ((ws.drop off).drop len) :=
    codeWords_take_append_drop (ws.drop off) len
  have h2len : (codeWords ((ws.drop off).take len)).length +
      (codeWords ((ws.drop off).drop len)).length ≤ 2 ^ 64 := by
    rw [← List.length_append, ← h2, codeWords_length, List.length_drop]; omega
  have hca : codeAt base (codeWords ws) ⊢
      codeAt (base + BitVec.ofNat 64 (4 * off)) (codeWords ((ws.drop off).take len)) := by
    rw [h1, codeAt_append h1len, htk, h2, codeAt_append h2len]
    exact Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)
  exact sepConj_mono_left _ hca

/-! ## 2. Zero-Relocation `CodeAtomLoaded` Transport -/

/-- Decidable check that a zero-relocation `CodeAtom` has exact machine bytes `codeWords ws`
    and effective 4-byte alignment. -/
@[expose] public def matchesCtWords (ws : List (BitVec 32)) (atom : CodeAtom) : Bool :=
  atom.bytes == codeWords ws && atom.relocs.isEmpty && (Nat.max atom.align 4 % 4 == 0)

private theorem list_eq_of_chunks4_eq :
    ∀ (n : Nat) (a b : List (BitVec 8)),
      a.length = 4 * n → b.length = 4 * n →
      (∀ k, k < n → (a.drop (4 * k)).take 4 = (b.drop (4 * k)).take 4) →
      a = b
  | 0, a, b, ha, hb, _ => by
    cases a <;> cases b <;> simp at ha hb ⊢
  | n + 1, a, b, ha, hb, h => by
    have h0 := h 0 (Nat.zero_lt_succ n)
    simp only [Nat.mul_zero, List.drop_zero] at h0
    have hrest : a.drop 4 = b.drop 4 := by
      refine list_eq_of_chunks4_eq n (a.drop 4) (b.drop 4) (by simp [ha]; omega)
        (by simp [hb]; omega) (fun k hk => ?_)
      have hk' := h (k + 1) (Nat.succ_lt_succ hk)
      have h4 : 4 * (k + 1) = 4 + 4 * k := by omega
      rw [h4, ← List.drop_drop, ← List.drop_drop] at hk'
      simpa [Nat.add_comm] using hk'
    rw [← List.take_append_drop 4 a, ← List.take_append_drop 4 b, h0, hrest]

/-- Transport any zero-relocation `CodeAtomLoaded atom pl` matching `codeWords ws` directly to
    `codeAt (pl.atomAddr atom.id) (codeWords ws)` plus 4-byte base alignment. -/
public theorem codeAt_of_codeAtomLoaded_noReloc
    {atom : CodeAtom} {pl : LinkPlacement} {ws : List (BitVec 32)}
    (hMatch : matchesCtWords ws atom = true) :
    CodeAtomLoaded atom pl ⊢
      ⌜(pl.atomAddr atom.id).toNat % 4 = 0⌝ ∗ codeAt (pl.atomAddr atom.id) (codeWords ws) := by
  unfold matchesCtWords at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hMatch
  obtain ⟨⟨hBytes, hRelocs⟩, hAlign4⟩ := hMatch
  unfold CodeAtomLoaded
  refine sepExists_elim fun slice => pure_sepConj_elim_left fun hReal => ?_
  have hRealUnf := hReal
  unfold codeAtomRealizesSlice at hRealUnf
  simp only [Bool.and_eq_true, beq_iff_eq] at hRealUnf
  obtain ⟨⟨⟨⟨⟨hLen4, hSliceLen⟩, hBaseMod⟩, _⟩, _⟩, _⟩ := hRealUnf
  have hBaseAl : (pl.atomAddr atom.id).toNat % 4 = 0 := by
    have hDiv : 4 ∣ Nat.max atom.align 4 := Nat.dvd_of_mod_eq_zero hAlign4
    have hBaseDiv : Nat.max atom.align 4 ∣ (pl.atomAddr atom.id).toNat :=
      Nat.dvd_of_mod_eq_zero hBaseMod
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hDiv hBaseDiv)
  have hSliceEq : slice = codeWords ws := by
    rw [← hBytes]
    refine list_eq_of_chunks4_eq ws.length slice atom.bytes ?_ ?_ (fun k hk => ?_)
    · rw [hSliceLen, hBytes, codeWords_length]
    · rw [hBytes, codeWords_length]
    · have hoff_al : (4 * k) % 4 = 0 := by omega
      have hoff_bnd : 4 * k + 4 ≤ atom.bytes.length := by rw [hBytes, codeWords_length]; omega
      have hnone : relocSiteAt atom.relocs (4 * k) = none := by unfold relocSiteAt; rw [hRelocs]; rfl
      have hw := codeAtomRealizesSlice_noReloc hReal hoff_al hoff_bnd hnone
      rw [← AtomSep.Pure.leBytes32_word32OfBytesLE (by rw [hSliceLen]; exact hoff_bnd),
          ← AtomSep.Pure.leBytes32_word32OfBytesLE hoff_bnd, hw]
  rw [hSliceEq]
  exact pure_sepConj_intro_left hBaseAl Entails.rfl

/-- Lift `CodeAtomLoaded atom pl` + persistent CT mode resources into `ctCodeCtx` for any
    zero-relocation `CodeAtom` matching `ws`. -/
public theorem ctCodeCtx_of_codeAtomLoaded_matches
    {atom : CodeAtom} {pl : LinkPlacement} {ws : List (BitVec 32)}
    (hMatch : matchesCtWords ws atom = true) :
    (CodeAtomLoaded atom pl ∗ effectsIgnored ∗ ditOwn .discarded true ∗ memCreditsUnbounded) ⊢
      ⌜(pl.atomAddr atom.id).toNat % 4 = 0⌝ ∗ ctCodeCtx (pl.atomAddr atom.id) ws := by
  refine Entails.trans (sepConj_mono_left _ (codeAt_of_codeAtomLoaded_noReloc hMatch)) ?_
  unfold ctCodeCtx
  refine Entails.trans (by sep_perm :
      ((⌜(pl.atomAddr atom.id).toNat % 4 = 0⌝ ∗ codeAt (pl.atomAddr atom.id) (codeWords ws)) ∗
        effectsIgnored ∗ ditOwn .discarded true ∗ memCreditsUnbounded) ⊢
      (⌜(pl.atomAddr atom.id).toNat % 4 = 0⌝ ∗
        (codeAt (pl.atomAddr atom.id) (codeWords ws) ∗
          effectsIgnored ∗ ditOwn .discarded true ∗ memCreditsUnbounded))) Entails.rfl

/-! ## 3. Data-Oblivious Regions (`ptsToAny`, `StackAny`) -/

/-- Data-oblivious exclusive ownership of `n` initialized readable/writable bytes at `addr`. -/
@[expose] public def ptsToAny (addr : BitVec 64) (n : Nat) : SepProp :=
  ∃ₛ bs : List (BitVec 8), ⌜bs.length = n⌝ ∗ ptsTo addr .full bs

public theorem ptsTo_to_ptsToAny (addr : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo addr .full bs ⊢ ptsToAny addr bs.length := by
  unfold ptsToAny
  exact Entails.trans
    (pure_sepConj_intro_left (φ := bs.length = bs.length) rfl Entails.rfl)
    (sepExists_intro (Φ := fun b : List (BitVec 8) => ⌜b.length = bs.length⌝ ∗ ptsTo addr .full b) bs)

public theorem ptsToAny_to_ptsToUninit (addr : BitVec 64) (n : Nat) :
    ptsToAny addr n ⊢ |==> ptsToUninit addr n := by
  unfold ptsToAny
  refine sepExists_elim fun bs => pure_sepConj_elim_left fun hlen => ?_
  rw [← hlen]
  exact ptsTo_uninit_of_full addr bs

public theorem ptsToAny_split {addr : BitVec 64} {m n : Nat} (h64 : m + n ≤ 2 ^ 64) :
    ptsToAny addr (m + n) ⊢ ptsToAny addr m ∗ ptsToAny (addr + BitVec.ofNat 64 m) n := by
  unfold ptsToAny
  refine sepExists_elim fun bs => pure_sepConj_elim_left fun hlen => ?_
  rw [ptsTo_split_prefix (n := m) (by omega) (by omega)]
  refine sepConj_mono ?_ ?_
  · exact Entails.trans
      (pure_sepConj_intro_left (φ := (bs.take m).length = m) (by simp [hlen]) Entails.rfl)
      (sepExists_intro (Φ := fun b : List (BitVec 8) => ⌜b.length = m⌝ ∗ ptsTo addr .full b) (bs.take m))
  · exact Entails.trans
      (pure_sepConj_intro_left (φ := (bs.drop m).length = n) (by simp [hlen]) Entails.rfl)
      (sepExists_intro
        (Φ := fun b : List (BitVec 8) => ⌜b.length = n⌝ ∗ ptsTo (addr + BitVec.ofNat 64 m) .full b)
        (bs.drop m))

public theorem ptsToAny_join {addr : BitVec 64} {m n : Nat} (h64 : m + n ≤ 2 ^ 64) :
    (ptsToAny addr m ∗ ptsToAny (addr + BitVec.ofNat 64 m) n) ⊢ ptsToAny addr (m + n) := by
  unfold ptsToAny
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun b1 => ?_
  rw [sepExists_sepConj_right]
  refine sepExists_elim fun b2 => ?_
  refine Entails.trans (by sep_perm :
      ((⌜b1.length = m⌝ ∗ ptsTo addr .full b1) ∗
        (⌜b2.length = n⌝ ∗ ptsTo (addr + BitVec.ofNat 64 m) .full b2)) ⊢
      (⌜b1.length = m⌝ ∗ ⌜b2.length = n⌝ ∗
        (ptsTo addr .full b1 ∗ ptsTo (addr + BitVec.ofNat 64 m) .full b2))) ?_
  refine pure_sepConj_elim_left fun h1 => pure_sepConj_elim_left fun h2 => ?_
  have hlen : (b1 ++ b2).length = m + n := by simp [h1, h2]
  have happ : ptsTo addr .full (b1 ++ b2) =
      (ptsTo addr .full b1 ∗ ptsTo (addr + BitVec.ofNat 64 m) .full b2) := by
    rw [← h1]
    exact ptsTo_append (by omega)
  rw [← happ]
  exact Entails.trans
    (pure_sepConj_intro_left (φ := (b1 ++ b2).length = m + n) hlen Entails.rfl)
    (sepExists_intro (Φ := fun b : List (BitVec 8) => ⌜b.length = m + n⌝ ∗ ptsTo addr .full b) (b1 ++ b2))

/-- Data-oblivious concrete-byte stack frame `[sp - cap, sp)` matching `Specs.Dsl.stackFrame`. -/
@[expose] public def StackAny (sp : BitVec 64) (cap : Nat) : SepProp :=
  ⌜cap ≤ sp.toNat⌝ ∗ ptsToAny (sp - BitVec.ofNat 64 cap) cap

public theorem stackAny_split {sp : BitVec 64} {cap frame : Nat} (hle : frame ≤ cap) :
    StackAny sp cap ⊢
      ⌜cap ≤ sp.toNat ∧ frame ≤ sp.toNat⌝ ∗
      StackAny (sp - BitVec.ofNat 64 frame) (cap - frame) ∗
      ptsToAny (sp - BitVec.ofNat 64 frame) frame := by
  unfold StackAny
  refine pure_sepConj_elim_left fun hcap => ?_
  have hge_f : frame ≤ sp.toNat := Nat.le_trans hle hcap
  have hcap64 : cap ≤ 2 ^ 64 := Nat.le_trans hcap (Nat.le_of_lt sp.isLt)
  have hsum : cap - frame + frame = cap := Nat.sub_add_cancel hle
  have hbase_eq :
      (sp - BitVec.ofNat 64 cap) + BitVec.ofNat 64 (cap - frame) = sp - BitVec.ofNat 64 frame := by
    apply BitVec.eq_of_toNat_eq
    have h1 : (sp - BitVec.ofNat 64 cap).toNat = sp.toNat - cap := by
      rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]
      simp [Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)]
    have h2 : (sp - BitVec.ofNat 64 frame).toNat = sp.toNat - frame := by
      rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]
      simp [Nat.mod_eq_of_lt (by omega : frame < 2 ^ 64)]
    rw [BitVec.toNat_add, h1, h2, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : cap - frame < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hsub_eq :
      (sp - BitVec.ofNat 64 frame) - BitVec.ofNat 64 (cap - frame) = sp - BitVec.ofNat 64 cap := by
    rw [← hbase_eq]; bv_omega
  have hcap_sub : cap - frame ≤ (sp - BitVec.ofNat 64 frame).toNat := by
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]
    simp [Nat.mod_eq_of_lt (by omega : frame < 2 ^ 64)]; omega
  refine pure_sepConj_intro_left ⟨hcap, hge_f⟩ ?_
  have hsp : ptsToAny (sp - BitVec.ofNat 64 cap) cap ⊢
      ptsToAny (sp - BitVec.ofNat 64 cap) (cap - frame) ∗
      ptsToAny ((sp - BitVec.ofNat 64 cap) + BitVec.ofNat 64 (cap - frame)) frame := by
    conv => lhs; arg 2; rw [← hsum]
    exact ptsToAny_split (m := cap - frame) (n := frame) (by omega)
  rw [hbase_eq] at hsp
  rw [hsub_eq]
  refine Entails.trans hsp ?_
  exact sepConj_mono_left _ (pure_sepConj_intro_left hcap_sub Entails.rfl)

public theorem stackAny_join {sp : BitVec 64} {cap frame : Nat}
    (hle : frame ≤ cap) (hcap : cap ≤ sp.toNat) :
    (StackAny (sp - BitVec.ofNat 64 frame) (cap - frame) ∗
      ptsToAny (sp - BitVec.ofNat 64 frame) frame) ⊢ StackAny sp cap := by
  unfold StackAny
  refine Entails.trans (by sep_perm :
      ((⌜cap - frame ≤ (sp - BitVec.ofNat 64 frame).toNat⌝ ∗
          ptsToAny ((sp - BitVec.ofNat 64 frame) - BitVec.ofNat 64 (cap - frame)) (cap - frame)) ∗
        ptsToAny (sp - BitVec.ofNat 64 frame) frame) ⊢
      (⌜cap - frame ≤ (sp - BitVec.ofNat 64 frame).toNat⌝ ∗
        (ptsToAny ((sp - BitVec.ofNat 64 frame) - BitVec.ofNat 64 (cap - frame)) (cap - frame) ∗
         ptsToAny (sp - BitVec.ofNat 64 frame) frame))) ?_
  refine pure_sepConj_elim_left fun _ => ?_
  have hcap64 : cap ≤ 2 ^ 64 := Nat.le_trans hcap (Nat.le_of_lt sp.isLt)
  have hsum : cap - frame + frame = cap := Nat.sub_add_cancel hle
  have hbase_eq :
      (sp - BitVec.ofNat 64 cap) + BitVec.ofNat 64 (cap - frame) = sp - BitVec.ofNat 64 frame := by
    apply BitVec.eq_of_toNat_eq
    have h1 : (sp - BitVec.ofNat 64 cap).toNat = sp.toNat - cap := by
      rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]
      simp [Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)]
    have h2 : (sp - BitVec.ofNat 64 frame).toNat = sp.toNat - frame := by
      rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]
      simp [Nat.mod_eq_of_lt (by omega : frame < 2 ^ 64)]
    rw [BitVec.toNat_add, h1, h2, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : cap - frame < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hsub_eq :
      (sp - BitVec.ofNat 64 frame) - BitVec.ofNat 64 (cap - frame) = sp - BitVec.ofNat 64 cap := by
    rw [← hbase_eq]; bv_omega
  rw [hsub_eq, ← hbase_eq]
  refine pure_sepConj_intro_left hcap ?_
  conv => rhs; arg 2; rw [← hsum]
  exact ptsToAny_join (m := cap - frame) (n := frame) (by omega)

/-! ## 4. Register Preservation Masks (`GprMaskEq`, `VregMaskEq`) -/

/-- Protected GPR/SP register mask equality: bit `i < 31` protects `x_i`; bit `31` protects `sp`. -/
@[expose] public def GprMaskEq (mask : BitVec 32) (rb rb' : MachineRegs) : Prop :=
  (∀ i : BitVec 5, i.toNat < 31 → mask.getLsbD i.toNat = true →
    rb'.readGpr i = rb.readGpr i) ∧
  (mask.getLsbD 31 = true → rb'.sp = rb.sp)

/-- Mask protecting AAPCS64 callee-saved GPRs `X19..X30` and `SP`. -/
@[expose] public def calleeSavedGprMask : BitVec 32 := 0xfff80000#32

public theorem gprMaskEq_refl (mask : BitVec 32) (rb : MachineRegs) : GprMaskEq mask rb rb :=
  ⟨fun _ _ _ => rfl, fun _ => rfl⟩

public theorem gprMaskEq_trans {mask : BitVec 32} {a b c : MachineRegs}
    (h1 : GprMaskEq mask a b) (h2 : GprMaskEq mask b c) : GprMaskEq mask a c :=
  ⟨fun i hi hm => (h2.1 i hi hm).trans (h1.1 i hi hm),
   fun hm => (h2.2 hm).trans (h1.2 hm)⟩

public theorem gprMaskEq_mono {m1 m2 : BitVec 32} {rb rb' : MachineRegs}
    (hsub : ∀ k, k < 32 → m1.getLsbD k = true → m2.getLsbD k = true)
    (h : GprMaskEq m2 rb rb') : GprMaskEq m1 rb rb' :=
  ⟨fun i hi hm => h.1 i hi (hsub i.toNat (by omega) hm),
   fun hm => h.2 (hsub 31 (by omega) hm)⟩

public theorem gprMaskEq_mono_sub {m1 m2 : BitVec 32} {rb1 rb2 : MachineRegs}
    (hsub : m1 &&& ~~~m2 = 0#32 := by decide) (h : GprMaskEq m2 rb1 rb2) :
    GprMaskEq m1 rb1 rb2 :=
  gprMaskEq_mono (fun k hk hm1 => by
    have h0 := congrArg (fun v : BitVec 32 => v.getLsbD k) hsub
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hm1,
      Bool.true_and, hk, decide_true] at h0
    cases hm2 : m2.getLsbD k with
    | true => rfl
    | false => simp [hm2] at h0) h

public theorem gprMaskEq_or_left {m1 m2 : BitVec 32} {rb rb' : MachineRegs}
    (h : GprMaskEq (m1 ||| m2) rb rb') : GprMaskEq m1 rb rb' :=
  gprMaskEq_mono (fun k _ hk => by simp [BitVec.getLsbD_or, hk]) h

public theorem gprMaskEq_or_right {m1 m2 : BitVec 32} {rb rb' : MachineRegs}
    (h : GprMaskEq (m1 ||| m2) rb rb') : GprMaskEq m2 rb rb' :=
  gprMaskEq_mono (fun k _ hk => by simp [BitVec.getLsbD_or, hk]) h

public theorem gprMaskEq_readGpr {mask : BitVec 32} {rb rb' : MachineRegs}
    (hm : GprMaskEq mask rb rb') (idx : BitVec 5)
    (hi : idx.toNat < 31 := by decide) (hbit : mask.getLsbD idx.toNat = true := by decide) :
    rb'.readGpr idx = rb.readGpr idx :=
  hm.1 idx hi hbit

public theorem gprMaskEq_writeVReg128 (keepMask : BitVec 32) (rb : MachineRegs)
    (rd : VReg) (v : BitVec 128) :
    GprMaskEq keepMask rb (rb.writeVReg128 rd v) := by
  refine ⟨fun i _ _ => ?_, fun _ => rfl⟩
  simp [MachineRegs.writeVReg128, MachineRegs.readGpr]

public theorem gprMaskEq_callee_of_eq {rb rb' : MachineRegs}
    (h19 : rb'.x19 = rb.x19) (h20 : rb'.x20 = rb.x20) (h21 : rb'.x21 = rb.x21)
    (h22 : rb'.x22 = rb.x22) (h23 : rb'.x23 = rb.x23) (h24 : rb'.x24 = rb.x24)
    (h25 : rb'.x25 = rb.x25) (h26 : rb'.x26 = rb.x26) (h27 : rb'.x27 = rb.x27)
    (h28 : rb'.x28 = rb.x28) (h29 : rb'.x29 = rb.x29) (h30 : rb'.x30 = rb.x30)
    (hsp : rb'.sp = rb.sp) :
    GprMaskEq 0xfff80000#32 rb rb' := by
  refine ⟨fun i hi hbit => ?_, fun _ => hsp⟩
  have hge19 : 19 ≤ i.toNat := by
    have hlt := i.isLt
    have hbits : ∀ p : Fin 32, ((0xfff80000#32 : BitVec 32).getLsbD p.val = true) → 19 ≤ p.val := by
      decide
    exact hbits ⟨i.toNat, by omega⟩ hbit
  have hcases : i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨
      i = 25#5 ∨ i = 26#5 ∨ i = 27#5 ∨ i = 28#5 ∨ i = 29#5 ∨ i = 30#5 := by
    have : i.toNat = 19 ∨ i.toNat = 20 ∨ i.toNat = 21 ∨ i.toNat = 22 ∨ i.toNat = 23 ∨ i.toNat = 24 ∨
        i.toNat = 25 ∨ i.toNat = 26 ∨ i.toNat = 27 ∨ i.toNat = 28 ∨ i.toNat = 29 ∨ i.toNat = 30 := by
      omega
    rcases this with h | h | h | h | h | h | h | h | h | h | h | h <;>
      first | exact Or.inl (BitVec.eq_of_toNat_eq h)
            | exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
            | exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))
            | exact Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))))
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))))
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))))))
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))))))
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))))))))
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))))))))
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h)))))))))))
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simpa [MachineRegs.readGpr]

/-- Protected 128-bit SIMD register mask equality: bit `i < 32` protects `v_i`. -/
@[expose] public def VregMaskEq (mask : BitVec 32) (rb rb' : MachineRegs) : Prop :=
  ∀ i : VReg, mask.getLsbD i.toNat = true → rb'.readVReg128 i = rb.readVReg128 i

/-- Mask protecting callee-saved SIMD registers `V8..V15`. -/
@[expose] public def calleeSavedVregMask : BitVec 32 := 0x0000ff00#32

public theorem vregMaskEq_refl (mask : BitVec 32) (rb : MachineRegs) : VregMaskEq mask rb rb :=
  fun _ _ => rfl

public theorem vregMaskEq_trans {mask : BitVec 32} {a b c : MachineRegs}
    (h1 : VregMaskEq mask a b) (h2 : VregMaskEq mask b c) : VregMaskEq mask a c :=
  fun i hm => (h2 i hm).trans (h1 i hm)

public theorem vregMaskEq_mono {m1 m2 : BitVec 32} {rb rb' : MachineRegs}
    (hsub : ∀ k, k < 32 → m1.getLsbD k = true → m2.getLsbD k = true)
    (h : VregMaskEq m2 rb rb') : VregMaskEq m1 rb rb' :=
  fun i hm => h i (hsub i.toNat i.isLt hm)

public theorem vregMaskEq_of_simd_eq {mask : BitVec 32} {rb rb' : MachineRegs}
    (h : rb'.simd = rb.simd) : VregMaskEq mask rb rb' :=
  fun _ _ => by simp [MachineRegs.readVReg128, h]

public theorem vregMaskEq_writeVReg128 {mask : BitVec 32} {rb : MachineRegs}
    {rd : VReg} (havoid : mask.getLsbD rd.toNat = false := by decide) (v : BitVec 128) :
    VregMaskEq mask rb (rb.writeVReg128 rd v) := by
  intro i hm
  have hne : i ≠ rd := by
    intro heq; subst heq; simp [havoid] at hm
  let s : CpuState Unit Unit := rb.applyToState default
  have h1 : rb.writeVReg128 rd v = MachineRegs.ofState (s.writeVReg128 rd v) := by
    rw [MachineRegs.ofState_writeVReg128, MachineRegs.ofState_applyToState]
  have h2 : rb.readVReg128 i = s.readVReg128 i := by
    rw [← MachineRegs.readVReg128_ofState, MachineRegs.ofState_applyToState]
  rw [h1, MachineRegs.readVReg128_ofState, h2]
  simp [CpuState.writeVReg128, CpuState.readVReg128, VRegFile.write, VRegFile.read, hne]

/-- Derive AAPCS64 `.sysv` `CalleeSavedPreservedFor` from `GprMaskEq 0xfff80000#32` and
    `VregMaskEq calleeSavedVregMask`. -/
public theorem calleeSavedPreservedFor_sysv_of_masks {rb rb' : MachineRegs}
    (hg : GprMaskEq 0xfff80000#32 rb rb') (hv : VregMaskEq calleeSavedVregMask rb rb') :
    CalleeSavedPreservedFor .sysv rb rb' :=
  { x19_eq := hg.1 19#5 (by decide) (by decide)
    x20_eq := hg.1 20#5 (by decide) (by decide)
    x21_eq := hg.1 21#5 (by decide) (by decide)
    x22_eq := hg.1 22#5 (by decide) (by decide)
    x23_eq := hg.1 23#5 (by decide) (by decide)
    x24_eq := hg.1 24#5 (by decide) (by decide)
    x25_eq := hg.1 25#5 (by decide) (by decide)
    x26_eq := hg.1 26#5 (by decide) (by decide)
    x27_eq := hg.1 27#5 (by decide) (by decide)
    x28_eq := hg.1 28#5 (by decide) (by decide)
    x29_eq := hg.1 29#5 (by decide) (by decide)
    sp_eq  := hg.2 (by decide)
    d8_eq  := congrArg (BitVec.truncate 64) (hv 8#5 (by decide))
    d9_eq  := congrArg (BitVec.truncate 64) (hv 9#5 (by decide))
    d10_eq := congrArg (BitVec.truncate 64) (hv 10#5 (by decide))
    d11_eq := congrArg (BitVec.truncate 64) (hv 11#5 (by decide))
    d12_eq := congrArg (BitVec.truncate 64) (hv 12#5 (by decide))
    d13_eq := congrArg (BitVec.truncate 64) (hv 13#5 (by decide))
    d14_eq := congrArg (BitVec.truncate 64) (hv 14#5 (by decide))
    d15_eq := congrArg (BitVec.truncate 64) (hv 15#5 (by decide)) }

/-! ## 5. Trace Alignment, `pcRange`, & `noSvcEffects` Helpers -/

/-- PC-only CT effect trace emitted by `n` straight-line instructions starting at word `idx`. -/
@[expose] public def pcRange (base : BitVec 64) (idx : Nat) : Nat → List Effect
  | 0 => []
  | k + 1 => .pc (base + BitVec.ofNat 64 (4 * idx)) :: pcRange base (idx + 1) k

public theorem pcRange_add (base : BitVec 64) (idx a b : Nat) :
    pcRange base idx (a + b) = pcRange base idx a ++ pcRange base (idx + a) b := by
  induction a generalizing idx with
  | zero => simp [pcRange]
  | succ k ih =>
    simp only [Nat.succ_add, pcRange, List.cons_append]
    rw [ih (idx + 1)]
    have h : idx + 1 + k = idx + (k + 1) := by omega
    rw [h]

/-- True when an `Effect` is not a syscall observation, external syscall event, or `.varTime`. -/
@[expose] public def isNotSvcEffect : Effect → Bool
  | .svcObs _ _ => false
  | .syscall _ => false
  | .varTime => false
  | _ => true

/-- Trace predicate certifying that no syscall or `.varTime` effect appears in `eff`. -/
@[expose] public def noSvcEffects (eff : List Effect) : Prop :=
  ∀ e ∈ eff, isNotSvcEffect e = true

public theorem noSvcEffects_nil : noSvcEffects [] := by
  intro _ h; cases h

public theorem noSvcEffects_append {t1 t2 : List Effect}
    (h1 : noSvcEffects t1) (h2 : noSvcEffects t2) : noSvcEffects (t1 ++ t2) := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact h1 e h
  · exact h2 e h

public theorem noSvcEffects_cons {e : Effect} {rest : List Effect}
    (he : isNotSvcEffect e = true) (hrest : noSvcEffects rest) :
    noSvcEffects (e :: rest) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | h
  · exact he
  · exact hrest x h

public theorem noSvcEffects_pcRange (base : BitVec 64) (idx n : Nat) :
    noSvcEffects (pcRange base idx n) := by
  induction n generalizing idx with
  | zero => exact noSvcEffects_nil
  | succ k ih => exact noSvcEffects_cons rfl (ih (idx + 1))

public theorem pcRange_pc_mem (base : BitVec 64) (idx n : Nat) (p : BitVec 64)
    (hp : Effect.pc p ∈ pcRange base idx n) :
    ∃ i, idx ≤ i ∧ i < idx + n ∧ p = base + BitVec.ofNat 64 (4 * i) := by
  induction n generalizing idx with
  | zero => cases hp
  | succ k ih =>
    simp only [pcRange, List.mem_cons] at hp
    rcases hp with h | h
    · injection h with h; exact ⟨idx, Nat.le_refl _, by omega, h⟩
    · obtain ⟨i, hge, hlt, heq⟩ := ih (idx + 1) h
      exact ⟨i, by omega, by omega, heq⟩

/-- Trace begins on an instruction boundary (empty or starting with `.pc`). -/
@[expose] public def IsPcAligned : List Effect → Prop
  | [] => True
  | .pc _ :: _ => True
  | _ => False

public theorem isPcAligned_nil : IsPcAligned [] := trivial

public theorem isPcAligned_pc (p : BitVec 64) (rest : List Effect) :
    IsPcAligned (.pc p :: rest) := trivial

public theorem isPcAligned_append {l1 l2 : List Effect}
    (h1 : IsPcAligned l1) (h2 : IsPcAligned l2) : IsPcAligned (l1 ++ l2) := by
  cases l1 with
  | nil => exact h2
  | cons e _ => cases e <;> exact h1

public theorem isPcAligned_pcRange (base : BitVec 64) (idx n : Nat) :
    IsPcAligned (pcRange base idx n) := by
  cases n <;> trivial

/-- Every `.pc p` in `tr` lies at `base + 4 * i` for some `i < count`. -/
public theorem pc_bounds_of_in_table {base : BitVec 64} {count : Nat} {tr : List Effect}
    (hnoWrap : base.toNat + 4 * count ≤ 2 ^ 64)
    (hin : ∀ p, Effect.pc p ∈ tr → ∃ i, i < count ∧ p = base + BitVec.ofNat 64 (4 * i)) :
    ∀ p, Effect.pc p ∈ tr → base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + 4 * count := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := hin p hp
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + 4 * i < 2 ^ 64)]
  omega

/-- Every `.pc p` in `tr` differs from any `target` outside `[base, base + 4 * count)`. -/
public theorem pc_ne_of_outside_table {base target : BitVec 64} {count : Nat} {tr : List Effect}
    (hnoWrap : base.toNat + 4 * count ≤ 2 ^ 64)
    (hin : ∀ p, Effect.pc p ∈ tr → ∃ i, i < count ∧ p = base + BitVec.ofNat 64 (4 * i))
    (hout : target.toNat < base.toNat ∨ base.toNat + 4 * count ≤ target.toNat) :
    Effect.pc target ∉ tr := by
  intro hmem
  have hb := pc_bounds_of_in_table hnoWrap hin target hmem
  omega

/-! ## 6. BitVec & Stack Alignment Helpers -/

public theorem bv_ofNat64_toNat {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

public theorem bv64_add_ofNat_ofNat (x : BitVec 64) (a b : Nat) :
    x + BitVec.ofNat 64 a + BitVec.ofNat 64 b = x + BitVec.ofNat 64 ((a + b) % 2 ^ 64) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat]

public theorem bv_sp_sub_aligned {sp : BitVec 64} (hsp : sp.toNat % 16 = 0)
    (k : Nat) (hk : k % 16 = 0) :
    (sp - BitVec.ofNat 64 k).toNat % 16 = 0 := by
  have h1 : (sp - BitVec.ofNat 64 k).toNat = (sp.toNat + (2 ^ 64 - k % 2 ^ 64)) % 2 ^ 64 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.add_comm]
  rw [h1]
  have hpow : 16 ∣ 2 ^ 64 := ⟨2 ^ 60, by decide⟩
  rw [Nat.mod_mod_of_dvd _ hpow]
  have hk16 : (k % 2 ^ 64) % 16 = 0 := by rw [Nat.mod_mod_of_dvd _ hpow]; exact hk
  have hklt : k % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  omega

public theorem bv_sp_add_aligned {sp : BitVec 64} (hsp : sp.toNat % 16 = 0)
    (k : Nat) (hk : k % 16 = 0) :
    (sp + BitVec.ofNat 64 k).toNat % 16 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hpow : 16 ∣ 2 ^ 64 := ⟨2 ^ 60, by decide⟩
  rw [Nat.mod_mod_of_dvd _ hpow]
  have hk16 : (k % 2 ^ 64) % 16 = 0 := by rw [Nat.mod_mod_of_dvd _ hpow]; exact hk
  omega

public theorem bv_sp_sub_add_cancel (sp : BitVec 64) (k : Nat) :
    (sp - BitVec.ofNat 64 k) + BitVec.ofNat 64 k = sp := by
  bv_omega

public theorem bv_sub_off_add (a : BitVec 64) (m n : Nat) :
    (a - BitVec.ofNat 64 m) + BitVec.ofNat 64 n =
      if m ≤ n then a + BitVec.ofNat 64 (n - m) else a - BitVec.ofNat 64 (m - n) := by
  split
  · rename_i h; bv_omega
  · rename_i h; bv_omega

public theorem bv_aligned16_mask {a : BitVec 64} (hal : a.toNat % 16 = 0) :
    a &&& 0xf#64 = 0#64 := by
  have h1 : a &&& 0xf#64 = a % 16#64 := by bv_solve
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  simpa [BitVec.toNat_umod] using hal

/-! ## 7. Canonical Machine-Word Tables (`memset`, `memcpy`, `memmove`) -/

/-- Musl 1.2.5 AArch64 assembly `memset` (`65` words = `260` bytes, zero relocations). -/
@[expose] public def memsetWords : List (BitVec 32) :=
  [
    0x4e010c20#32, 0x8b020004#32, 0xf101805f#32, 0x540003a8#32, 0xf100405f#32, 0x54000202#32, 0x4e083c01#32, 0x361800a2#32,
    0xf9000001#32, 0xf81f8081#32, 0xd65f03c0#32, 0xd503201f#32, 0x36100082#32, 0xb9000001#32, 0xb81fc081#32, 0xd65f03c0#32,
    0xb4000082#32, 0x39000001#32, 0x36080042#32, 0x781fe081#32, 0xd65f03c0#32, 0x3d800000#32, 0x373000c2#32, 0x3c9f0080#32,
    0x36280062#32, 0x3d800400#32, 0x3c9e0080#32, 0xd65f03c0#32, 0x3d800400#32, 0xad010000#32, 0xad3f0080#32, 0xd65f03c0#32,
    0x12001c21#32, 0x927cec03#32, 0x3d800000#32, 0xf102805f#32, 0x7a402820#32, 0x54000241#32, 0xd53b00e5#32, 0x924010a5#32,
    0xf10010bf#32, 0x540001c1#32, 0x3d800460#32, 0xad010060#32, 0x927ae463#32, 0xcb030082#32, 0xd1020042#32, 0xd503201f#32,
    0x91010063#32, 0xd50b7423#32, 0xf1010042#32, 0x54ffffa8#32, 0xad3e0080#32, 0xad3f0080#32, 0xd65f03c0#32, 0xcb030082#32,
    0xd1004063#32, 0xd1014042#32, 0xad010060#32, 0xad820060#32, 0xf1010042#32, 0x54ffffa8#32, 0xad3e0080#32, 0xad3f0080#32,
    0xd65f03c0#32
  ]

/-- Small-buffer (`n ≤ 96`) prefix of `memsetWords` (`32` words = `128` bytes). -/
@[expose] public def memsetSmallWords : List (BitVec 32) :=
  memsetWords.take 32

/-- Head slice (`0..37`) of `memsetWords` preceding the `DC ZVA` path (`38` words = `152` bytes). -/
@[expose] public def memsetHeadWords : List (BitVec 32) :=
  memsetWords.take 38

/-- Tail `STP` loop slice (`55..64`) of `memsetWords` (`10` words = `40` bytes). -/
@[expose] public def memsetTailWords : List (BitVec 32) :=
  memsetWords.drop 55

/-- Musl 1.2.5 AArch64 assembly `memcpy` (`99` words = `396` bytes, zero relocations). -/
@[expose] public def memcpyWords : List (BitVec 32) :=
  [
    0x8b020024#32, 0x8b020005#32, 0xf102005f#32, 0x540007a8#32, 0xf100805f#32, 0x540003e8#32, 0xf100405f#32, 0x540000c3#32,
    0xa9401c26#32, 0xa97f348c#32, 0xa9001c06#32, 0xa93f34ac#32, 0xd65f03c0#32, 0x361800e2#32, 0xf9400026#32, 0xf85f8087#32,
    0xf9000006#32, 0xf81f80a7#32, 0xd65f03c0#32, 0xd503201f#32, 0x361000c2#32, 0xb9400026#32, 0xb85fc088#32, 0xb9000006#32,
    0xb81fc0a8#32, 0xd65f03c0#32, 0xb4000102#32, 0xd341fc4e#32, 0x39400026#32, 0x385ff08a#32, 0x386e6828#32, 0x39000006#32,
    0x382e6808#32, 0x381ff0aa#32, 0xd65f03c0#32, 0xd503201f#32, 0xa9401c26#32, 0xa9412428#32, 0xa97e2c8a#32, 0xa97f348c#32,
    0xf101005f#32, 0x540000e8#32, 0xa9001c06#32, 0xa9012408#32, 0xa93e2caa#32, 0xa93f34ac#32, 0xd65f03c0#32, 0xd503201f#32,
    0xa9423c2e#32, 0xa9434430#32, 0xf101805f#32, 0x540000a9#32, 0xa97c0c82#32, 0xa97d1081#32, 0xa93c0ca2#32, 0xa93d10a1#32,
    0xa9001c06#32, 0xa9012408#32, 0xa9023c0e#32, 0xa9034410#32, 0xa93e2caa#32, 0xa93f34ac#32, 0xd65f03c0#32, 0xd503201f#32,
    0xa940342c#32, 0x92400c0e#32, 0x927cec03#32, 0xcb0e0021#32, 0x8b0e0042#32, 0xa9411c26#32, 0xa900340c#32, 0xa9422428#32,
    0xa9432c2a#32, 0xa9c4342c#32, 0xf1024042#32, 0x54000169#32, 0xa9011c66#32, 0xa9411c26#32, 0xa9022468#32, 0xa9422428#32,
    0xa9032c6a#32, 0xa9432c2a#32, 0xa984346c#32, 0xa9c4342c#32, 0xf1010042#32, 0x54fffee8#32, 0xa97c3c8e#32, 0xa9011c66#32,
    0xa97d1c86#32, 0xa9022468#32, 0xa97e2488#32, 0xa9032c6a#32, 0xa97f2c8a#32, 0xa904346c#32, 0xa93c3cae#32, 0xa93d1ca6#32,
    0xa93e24a8#32, 0xa93f2caa#32, 0xd65f03c0#32
  ]

/-- Small-buffer (`n ≤ 128`) prefix of `memcpyWords` (`64` words = `256` bytes). -/
@[expose] public def memcpySmallWords : List (BitVec 32) :=
  memcpyWords.take 64

/-- Tiny-buffer (`n ≤ 32`) prefix of `memcpyWords` (`35` words = `140` bytes). -/
@[expose] public def memcpyLe32Words : List (BitVec 32) :=
  memcpyWords.take 35

/-- Zig 0.17.1 `compiler_rt` AArch64 `memmove` (`95` words = `380` bytes, zero relocations). -/
@[expose] public def memmoveWords : List (BitVec 32) :=
  [
    0xf1003c5f#32, 0x540001a8#32, 0xf1000c5f#32, 0x54000428#32, 0xb4000582#32, 0xd341fc48#32, 0x39400029#32, 0xd100044a#32,
    0x386a682b#32, 0x3868682c#32, 0x39000009#32, 0x3828680c#32, 0x382a680b#32, 0xd65f03c0#32, 0xd10243ff#32, 0xa9087bfd#32,
    0x910203fd#32, 0xf100fc5f#32, 0x540003e8#32, 0xd341fc48#32, 0xd1004049#32, 0x3dc00020#32, 0x3ce96821#32, 0x927c0108#32,
    0xcb08012a#32, 0x3ce86822#32, 0x3cea6823#32, 0x3d800000#32, 0x3ca86802#32, 0xad000be0#32, 0x3caa6803#32, 0xad0107e3#32,
    0x3ca96801#32, 0xa9487bfd#32, 0x910243ff#32, 0xd65f03c0#32, 0xd341fc48#32, 0xd1001049#32, 0xb940002a#32, 0xb869682b#32,
    0x927e0108#32, 0xcb08012c#32, 0xb868682d#32, 0xb86c682e#32, 0xb900000a#32, 0xb828680d#32, 0xb82c680e#32, 0xb829680b#32,
    0xd65f03c0#32, 0xeb00003f#32, 0x54000322#32, 0x8b000049#32, 0xd1004048#32, 0x3dc00021#32, 0x927ced2a#32, 0x3ce86820#32,
    0xcb000149#32, 0x3c9d03a1#32, 0xd344fd29#32, 0x3d8013e0#32, 0xb4000109#32, 0xd100414a#32, 0xcb00014b#32, 0x8b0b002b#32,
    0x3cdf0560#32, 0xf1000529#32, 0x3c9f0540#32, 0x54ffffa1#32, 0x3cdd03a0#32, 0x3dc013e1#32, 0x3d800000#32, 0x3ca86801#32,
    0xa9487bfd#32, 0x910243ff#32, 0xd65f03c0#32, 0x92400c29#32, 0x5280020a#32, 0xd1004048#32, 0xcb090149#32, 0x3dc00020#32,
    0x3ce86821#32, 0xcb09004a#32, 0xd344fd4a#32, 0xad3f07a0#32, 0x3ce96820#32, 0xf100054a#32, 0x3ca96800#32, 0x91004129#32,
    0x54ffff81#32, 0xad7f03a1#32, 0x3ca86800#32, 0x3d800001#32, 0xa9487bfd#32, 0x910243ff#32, 0xd65f03c0#32
  ]

/-- Small-buffer (`n ≤ 63`) prefix of `memmoveWords` (`49` words = `196` bytes). -/
@[expose] public def memmoveSmallWords : List (BitVec 32) :=
  memmoveWords.take 49

public theorem memsetWords_length : memsetWords.length = 65 := rfl
public theorem memsetSmallWords_length : memsetSmallWords.length = 32 := rfl
public theorem memcpyWords_length : memcpyWords.length = 99 := rfl
public theorem memcpySmallWords_length : memcpySmallWords.length = 64 := rfl
public theorem memcpyLe32Words_length : memcpyLe32Words.length = 35 := rfl
public theorem memmoveWords_length : memmoveWords.length = 95 := rfl
public theorem memmoveSmallWords_length : memmoveSmallWords.length = 49 := rfl

end VerifiedLibraries.Musl.Ct
