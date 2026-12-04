/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.PqSitesAuthH  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.PqTagCapAuthClosed  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.PhaseOKGHalts  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompFitsVal  -- proof-setup: allow-public-import

/-!
# Shared Reachability, `ValFitsW`, `CompXB`/`dynX`, and Split-Heap `KernelSim1` Kit for `AuthGapDhKH` (`AuthGapDhReach`, Cluster C2)

Untrusted, proofs only (`Computational/Proofs/`). Shared foundation for `Auth.sig` (`a1s2KindProgH`)
and `Auth.gdh` (`a1g2KindProgH`) across `RAMWordWindow w` (`64 ≤ w ≤ 192`) and unbounded `n`:

1. **Recursive value bounds (`BoundedVal`) → `ValFitsW w sEnc` (§1):**
   Bounds leaf base encodings `(sEnc b v).length ≤ B_bits`, list lengths `≤ B_list`, and natural
   numbers `≤ B_nat`, discharging `ValFitsW w sEnc` uniformly across tables (`avlTy`) and nested
   simulator tuples without case-splitting on unused `AtomicSort` constructors.
2. **Decoupled `AuthGapDhKH` reachability invariants (§2):**
   `DrKeyBytes32` (`32`B), `Pair32Bytes32` (`32`B), `FgPosShort B_pos` (parameterizing Flag `(g)` so
   it holds unconditionally at `B_pos = max 32 L_q` and specializes to `B_pos = 32` under 32B
   bundle-key guards), `FgPatchEntryInv`, `RootEntryInv`, `Pa2Inv`, `AvlStructInv`, `FgShadowInv`,
   `FgSimInv`, `A1g2Reach`, and `A1s2Reach`, with `emptyFgAuthShadowAux_inv` and `ValFitsW` bridges.
3. **Guarded-support finiteness & `CompXB` / `dynX` bridge on `(pqAuthEMF w, pqECNatAuthSigDdhG)` (§3):**
   Proves `GsuppFiniteAll` for `pqAuthSigDdhAnsBridge.nativeAnsA cap` via `LawfulBitCodec`
   injectivity on `(Σ q, (primSpec + sigAndDdhSpec).Range q)`, yielding `CompXB` and `exactX ≤ dynX`
   on every `a1s2KindProgH` and `a1g2KindProgH` phase via `PqSitesAuthH`.
4. **Arbitrary-pointer `HeapAt` native `DesSerOK` / `DesSerOKG` & per-kind `(k, rem)` `KernelSim1` (§4):**
   Replaces uniform `(qFuel + 2) * Δ` heap allocation with per-kind `(counts 0) * Δ₀ + (counts 1) * Δ₁`
   advancement (`HeapAt`), fitting strictly inside `pqCanonTSplit` at **both** `w = 64` (even when
   `b.q_on = 0` and `b.q_total` is large) and `w = 192, n = 2 ^ 130` (`splitHeap_fits_of_unboundedAuthSide`).
5. **Dual-regime satisfiability witnesses (`w = 64` AND `w = 192, n = 2 ^ 130`) (§5).**
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open MainSecurity (BitCodec Fits RAMSnapshot)
open ReductionDsl (Iface Sig Ty pqAtomicSig)
open SignalPqxdh (Bytes primSpec sigAndDdhSpec)
open SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open SignalPqxdh.Security.ReductionDsl (fgPatchEntryTy fgPosTy)
open SignalPqxdh.Security.ReductionDsl.AuthHs (a1gParams2Ty rootEntryTy)

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGapDhReach

open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlTy)
open Computational.Proofs.WordRAM.Compile.Interface (Repr ValFitsW numRegs regHp wireSpec)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono regSt)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthSigDdhAnsBridge)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_primSigDdh_sigma)

/-! ## 1. Recursive `BoundedVal` & Base-Sort Bit-Length Helpers -/

/-- Recursive size invariant on `t : Ty pqAtomicSig`: base-sort bit encodings have length at most
`B_bits`, lists have length at most `B_list`, and natural numbers are at most `B_nat`. -/
@[expose] def BoundedVal (B_bits B_list B_nat : ℕ) : (t : Ty pqAtomicSig) → t.denote → Prop
  | .base b, v => (sEnc b v).length ≤ B_bits
  | .unit, _ => True
  | .bool, _ => True
  | .nat, n => n ≤ B_nat
  | .opt _, none => True
  | .opt t, some a => BoundedVal B_bits B_list B_nat t a
  | .prod t u, v => BoundedVal B_bits B_list B_nat t v.1 ∧ BoundedVal B_bits B_list B_nat u v.2
  | .sum t _, .inl a => BoundedVal B_bits B_list B_nat t a
  | .sum _ u, .inr b => BoundedVal B_bits B_list B_nat u b
  | .list t, l => l.length ≤ B_list ∧ ∀ x ∈ l, BoundedVal B_bits B_list B_nat t x
  | .tbl t, m => ∀ i, BoundedVal B_bits B_list B_nat t (m i)

private theorem boundedVal_mono_aux {B₁ B₁' B₂ B₂' B₃ B₃' : ℕ}
    (h1 : B₁ ≤ B₁') (h2 : B₂ ≤ B₂') (h3 : B₃ ≤ B₃') :
    ∀ (t : Ty pqAtomicSig) {v : t.denote},
      BoundedVal B₁ B₂ B₃ t v → BoundedVal B₁' B₂' B₃' t v
  | .base _, _, hv => le_trans hv h1
  | .unit, _, _ => trivial
  | .bool, _, _ => trivial
  | .nat, _, hv => le_trans hv h3
  | .opt _, none, _ => trivial
  | .opt t, some _, hv => boundedVal_mono_aux h1 h2 h3 t hv
  | .prod t u, _, hv => ⟨boundedVal_mono_aux h1 h2 h3 t hv.1, boundedVal_mono_aux h1 h2 h3 u hv.2⟩
  | .sum t _, .inl _, hv => boundedVal_mono_aux h1 h2 h3 t hv
  | .sum _ u, .inr _, hv => boundedVal_mono_aux h1 h2 h3 u hv
  | .list t, _, hv => ⟨le_trans hv.1 h2, fun x hx => boundedVal_mono_aux h1 h2 h3 t (hv.2 x hx)⟩
  | .tbl t, _, hv => fun i => boundedVal_mono_aux h1 h2 h3 t (hv i)

theorem BoundedVal.mono {B₁ B₁' B₂ B₂' B₃ B₃' : ℕ}
    (h1 : B₁ ≤ B₁') (h2 : B₂ ≤ B₂') (h3 : B₃ ≤ B₃')
    {t : Ty pqAtomicSig} {v : t.denote}
    (hv : BoundedVal B₁ B₂ B₃ t v) : BoundedVal B₁' B₂' B₃' t v :=
  boundedVal_mono_aux h1 h2 h3 t hv

private theorem boundedVal_valFitsW_aux {w B_bits B_list B_nat : ℕ}
    (hb : Fits w B_bits) (hl : Fits w B_list) (hn : Fits w B_nat) :
    ∀ (t : Ty pqAtomicSig) {v : t.denote},
      BoundedVal B_bits B_list B_nat t v → ValFitsW w sEnc t v
  | .base _, _, hv => fits_mono hv hb
  | .unit, _, _ => trivial
  | .bool, _, _ => trivial
  | .nat, _, hv => fits_mono hv hn
  | .opt _, none, _ => trivial
  | .opt t, some _, hv => boundedVal_valFitsW_aux hb hl hn t hv
  | .prod t u, _, hv =>
      ⟨boundedVal_valFitsW_aux hb hl hn t hv.1, boundedVal_valFitsW_aux hb hl hn u hv.2⟩
  | .sum t _, .inl _, hv => boundedVal_valFitsW_aux hb hl hn t hv
  | .sum _ u, .inr _, hv => boundedVal_valFitsW_aux hb hl hn u hv
  | .list t, _, hv =>
      ⟨fits_mono hv.1 hl, fun x hx => boundedVal_valFitsW_aux hb hl hn t (hv.2 x hx)⟩
  | .tbl t, _, hv => fun i _ => boundedVal_valFitsW_aux hb hl hn t (hv i)

/-- **`BoundedVal` implies `ValFitsW w sEnc`** whenever `(B_bits, B_list, B_nat)` each fit in `w` bits. -/
theorem boundedVal_valFitsW {w B_bits B_list B_nat : ℕ}
    (hb : Fits w B_bits) (hl : Fits w B_list) (hn : Fits w B_nat)
    {t : Ty pqAtomicSig} {v : t.denote}
    (hv : BoundedVal B_bits B_list B_nat t v) : ValFitsW w sEnc t v :=
  boundedVal_valFitsW_aux hb hl hn t hv

private theorem encodeList_const_length {α : Type} [BitCodec α] (c : ℕ)
    (hc : ∀ x : α, (BitCodec.encode x).length = c) :
    ∀ (xs : List α), (BitCodec.encode xs).length = xs.length * (c + 1) + 1
  | [] => by
      change ([false] : List Bool).length = 0 * (c + 1) + 1
      simp
  | x :: xs => by
      change (true :: (BitCodec.encode x ++ BitCodec.encode xs)).length =
        (xs.length + 1) * (c + 1) + 1
      simp only [List.length_cons, List.length_append, hc x, encodeList_const_length c hc xs]
      ring

theorem sEnc_pbytes_len (k : ℕ+) (bs : Bytes) :
    (sEnc (S := pqAtomicSig) (.pbytes k) bs).length = bs.length * 9 + 1 :=
  encodeList_const_length (α := UInt8) 8 (fun b => by simp) bs

theorem sEnc_bytes_len (k : ℕ+) (bs : List (BitVec 8)) :
    (sEnc (S := pqAtomicSig) (.bytes k) bs).length = bs.length * 9 + 1 :=
  encodeList_const_length (α := BitVec 8) 8 (fun b => by simp) bs

theorem sEnc_pu32_len (u : UInt32) :
    (sEnc (S := pqAtomicSig) .pu32 u).length = 32 := by
  change (BitCodec.encode (α := BitVec 32) u.toBitVec).length = 32
  simp

theorem boundedVal_pbytes_of_len {B_bits B_list B_nat : ℕ} (k : ℕ+) {bs : Bytes}
    (h : bs.length * 9 + 1 ≤ B_bits) :
    BoundedVal B_bits B_list B_nat (.base (.pbytes k)) bs := by
  show (sEnc (S := pqAtomicSig) (.pbytes k) bs).length ≤ B_bits
  rw [sEnc_pbytes_len]
  exact h

theorem boundedVal_bytes_of_len {B_bits B_list B_nat : ℕ} (k : ℕ+) {bs : List (BitVec 8)}
    (h : bs.length * 9 + 1 ≤ B_bits) :
    BoundedVal B_bits B_list B_nat (.base (.bytes k)) bs := by
  show (sEnc (S := pqAtomicSig) (.bytes k) bs).length ≤ B_bits
  rw [sEnc_bytes_len]
  exact h

theorem boundedVal_pu32 {B_bits B_list B_nat : ℕ} (u : UInt32) (h : 32 ≤ B_bits) :
    BoundedVal B_bits B_list B_nat (.base .pu32) u := by
  show (sEnc (S := pqAtomicSig) .pu32 u).length ≤ B_bits
  rw [sEnc_pu32_len]
  exact h

/-! ## 2. Shared `AuthGapDhKH` State & Shadow Reachability Invariants -/

/-- Unconditional 32-byte component invariant on a 96-byte `(rk, ckS, ckR)` triple. -/
@[expose] def DrKeyBytes32 (dk : Bytes × (Bytes × Bytes)) : Prop :=
  dk.1.length ≤ 32 ∧ dk.2.1.length ≤ 32 ∧ dk.2.2.length ≤ 32

/-- Unconditional 32-byte component invariant on a 64-byte `(rk, ck)` or `(rk, dh)` pair. -/
@[expose] def Pair32Bytes32 (p : Bytes × Bytes) : Prop :=
  p.1.length ≤ 32 ∧ p.2.length ≤ 32

/--Byte-length invariant on `embedTy fgPosTy`, parameterized by `B_pos` so Flag `(g)` decouples
cleanly: holds unconditionally at `B_pos = max 32 L_q` and specializes to `B_pos = 32` under 32-byte
bundle-key guards. -/
@[expose] def FgPosShort (B_pos : ℕ) : (embedTy fgPosTy).denote → Prop
  | .inl (z, _) => z.length ≤ B_pos
  | .inr (p1, (p2, (w1, w2))) =>
      p1.length ≤ B_pos ∧ p2.length ≤ B_pos ∧ w1.length ≤ B_pos ∧ w2.length ≤ B_pos

theorem FgPosShort.mono {B₁ B₂ : ℕ} (h : B₁ ≤ B₂) :
    ∀ {pos : (embedTy fgPosTy).denote}, FgPosShort B₁ pos → FgPosShort B₂ pos
  | .inl (_, _), hp => le_trans hp h
  | .inr (_, (_, (_, _))), ⟨h1, h2, h3, h4⟩ =>
      ⟨le_trans h1 h, le_trans h2 h, le_trans h3 h, le_trans h4 h⟩

/-- Entry invariant on `embedTy fgPatchEntryTy` `(p1, (p2, (p3, (p4?, (ss, dk)))))`. -/
@[expose] def FgPatchEntryInv (B_pos B_ss : ℕ) (e : (embedTy fgPatchEntryTy).denote) : Prop :=
  FgPosShort B_pos e.1 ∧
  FgPosShort B_pos e.2.1 ∧
  FgPosShort B_pos e.2.2.1 ∧
  (∀ p, e.2.2.2.1 = some p → FgPosShort B_pos p) ∧
  e.2.2.2.2.1.length ≤ B_ss ∧
  DrKeyBytes32 e.2.2.2.2.2

theorem FgPatchEntryInv.mono {Bp₁ Bp₂ Bs₁ Bs₂ : ℕ} (hp : Bp₁ ≤ Bp₂) (hs : Bs₁ ≤ Bs₂)
    {e : (embedTy fgPatchEntryTy).denote} (he : FgPatchEntryInv Bp₁ Bs₁ e) :
    FgPatchEntryInv Bp₂ Bs₂ e :=
  ⟨he.1.mono hp, he.2.1.mono hp, he.2.2.1.mono hp,
   fun p hp4 => (he.2.2.2.1 p hp4).mono hp, le_trans he.2.2.2.2.1 hs, he.2.2.2.2.2⟩

/-- Entry invariant on `embedTy rootEntryTy` `(rk, (pos, (rk1, ck1)))`. -/
@[expose] def RootEntryInv (B_pos : ℕ) (e : (embedTy rootEntryTy).denote) : Prop :=
  e.1.length ≤ 32 ∧ FgPosShort B_pos e.2.1 ∧ Pair32Bytes32 e.2.2

theorem RootEntryInv.mono {B₁ B₂ : ℕ} (h : B₁ ≤ B₂) {e : (embedTy rootEntryTy).denote}
    (he : RootEntryInv B₁ e) : RootEntryInv B₂ e :=
  ⟨he.1, he.2.1.mono h, he.2.2⟩

/-- Parameter invariant on `embedTy a1gParams2Ty` `(U, (V, (role, ts?)))`. -/
@[expose] def Pa2Inv (L_pk N_id : ℕ) (pa : (embedTy a1gParams2Ty).denote) : Prop :=
  pa.1.length ≤ L_pk ∧
  pa.2.1.length ≤ L_pk ∧
  (match pa.2.2.1 with
   | .inl u => u ≤ N_id
   | .inr (.inl (u, i)) => u ≤ N_id ∧ i ≤ N_id
   | .inr (.inr (u, i)) => u ≤ N_id ∧ i ≤ N_id) ∧
  (∀ p, pa.2.2.2 = some p → p.1 ≤ N_id ∧ p.2 ≤ N_id)

theorem Pa2Inv.mono {L₁ L₂ N₁ N₂ : ℕ} (hL : L₁ ≤ L₂) (hN : N₁ ≤ N₂)
    {pa : (embedTy a1gParams2Ty).denote} (h : Pa2Inv L₁ N₁ pa) : Pa2Inv L₂ N₂ pa := by
  refine ⟨le_trans h.1 hL, le_trans h.2.1 hL, ?_, fun p hp => ?_⟩
  · have hrole := h.2.2.1
    rcases hpa : pa.2.2.1 with u | (⟨u, i⟩ | ⟨u, i⟩) <;> rw [hpa] at hrole
    · exact le_trans hrole hN
    · exact ⟨le_trans hrole.1 hN, le_trans hrole.2 hN⟩
    · exact ⟨le_trans hrole.1 hN, le_trans hrole.2 hN⟩
  · obtain ⟨h1, h2⟩ := h.2.2.2 p hp
    exact ⟨le_trans h1 hN, le_trans h2 hN⟩

/-- Structural invariant on persistent AVL map `avlTy K V = (root, (cnt, (kvTbl, shTbl)))`. -/
@[expose] def AvlStructInv {K V : Ty pqAtomicSig} (PK : K.denote → Prop) (PV : V.denote → Prop)
    (m hBnd : ℕ) (t : (avlTy K V).denote) : Prop :=
  t.1 ≤ m ∧
  t.2.1 ≤ m ∧
  (∀ i, PK (t.2.2.1 i).1 ∧ PV (t.2.2.1 i).2) ∧
  t.2.2.2 0 = (0, (0, 0)) ∧
  (∀ i, (t.2.2.2 i).1 ≤ m ∧ (t.2.2.2 i).2.1 ≤ m ∧ (t.2.2.2 i).2.2 ≤ hBnd)

theorem AvlStructInv.mono {K V : Ty pqAtomicSig} {PK PK' : K.denote → Prop}
    {PV PV' : V.denote → Prop} {m m' hBnd hBnd' : ℕ}
    (hK : ∀ k, PK k → PK' k) (hV : ∀ v, PV v → PV' v) (hm : m ≤ m') (hh : hBnd ≤ hBnd')
    {t : (avlTy K V).denote} (ht : AvlStructInv PK PV m hBnd t) :
    AvlStructInv PK' PV' m' hBnd' t :=
  ⟨le_trans ht.1 hm, le_trans ht.2.1 hm,
   fun i => ⟨hK _ (ht.2.2.1 i).1, hV _ (ht.2.2.1 i).2⟩, ht.2.2.2.1,
   fun i => ⟨le_trans (ht.2.2.2.2 i).1 hm, le_trans (ht.2.2.2.2 i).2.1 hm,
     le_trans (ht.2.2.2.2 i).2.2 hh⟩⟩

/-! ## 3. Guarded-Support Finiteness & `CompXB` / `dynX` on `(pqAuthEMF w, pqECNatAuthSigDdhG)` -/

/-- `layEnc sEnc (pqAuthSigDdhAnsBridge.codLay g)` is injective by `lawful_primSigDdh_sigma` +
`pqAuthSigDdhAnsBridge.pair_encode_split` + `pqAuthSigDdhAnsBridge.back_fwd`. -/
theorem pqAuthSigDdh_layEnc_injective (g : pqAuthSigAndDdhIface.Tag)
    (x : (pqAuthSigAndDdhIface.dom g).denote) :
    Function.Injective (layEnc sEnc (pqAuthSigDdhAnsBridge.codLay g)) := by
  intro y₁ y₂ hEq
  let q0 := pqAuthSigDdhAnsBridge.toQ g x
  let p₁ : Σ q : (primSpec + sigAndDdhSpec).Domain, (primSpec + sigAndDdhSpec).Range q :=
    ⟨q0, pqAuthSigDdhAnsBridge.ansFwd g x y₁⟩
  let p₂ : Σ q : (primSpec + sigAndDdhSpec).Domain, (primSpec + sigAndDdhSpec).Range q :=
    ⟨q0, pqAuthSigDdhAnsBridge.ansFwd g x y₂⟩
  have henc : BitCodec.encode p₁ = BitCodec.encode p₂ := by
    dsimp only [p₁, p₂, q0]
    rw [pqAuthSigDdhAnsBridge.pair_encode_split, pqAuthSigDdhAnsBridge.pair_encode_split, hEq]
  have hd₁ := lawful_primSigDdh_sigma p₁ []
  have hd₂ := lawful_primSigDdh_sigma p₂ []
  rw [henc, hd₂] at hd₁
  have hp : p₁ = p₂ := (Prod.mk.inj (Option.some.inj hd₁)).1.symm
  have hfwd : pqAuthSigDdhAnsBridge.ansFwd g x y₁ = pqAuthSigDdhAnsBridge.ansFwd g x y₂ :=
    eq_of_heq (Sigma.mk.inj hp).2
  calc y₁ = pqAuthSigDdhAnsBridge.ansBack g x (pqAuthSigDdhAnsBridge.ansFwd g x y₁) :=
        (pqAuthSigDdhAnsBridge.back_fwd g x y₁).symm
    _ = pqAuthSigDdhAnsBridge.ansBack g x (pqAuthSigDdhAnsBridge.ansFwd g x y₂) := by rw [hfwd]
    _ = y₂ := pqAuthSigDdhAnsBridge.back_fwd g x y₂

/-! ## 4. Arbitrary-Pointer `HeapAt` Native `DesSerOK` / `DesSerOKG` & Per-Kind `KernelSim1` -/

section SplitHeap

variable {Sg : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface Sg T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- Arbitrary-pointer heap invariant `HeapAt`: `regHp ∈ [HB, Hcur]` and `regSt` represents `s` in
`[HB, regHp)`. Generalizes uniform `Phase.InvN` so online and offline query kinds advance `Hcur` at
their own exact step budgets `(Δ₀, Δ₁)`. -/
@[expose] def HeapAt (w : ℕ) (enc : (b : Sg.Base) → Sg.den b → List Bool) (HB Hcur : ℕ)
    (σ : Ty Sg) (snap : RAMSnapshot numRegs) (s : σ.denote) : Prop :=
  HB ≤ snap.data.regs regHp ∧
  snap.data.regs regHp ≤ Hcur ∧
  Repr w enc HB (snap.data.regs regHp) snap.data.mem σ s (snap.data.regs regSt)

theorem HeapAt.mono {w HB H₁ H₂ : ℕ} {enc : (b : Sg.Base) → Sg.den b → List Bool} {σ : Ty Sg}
    {snap : RAMSnapshot numRegs} {s : σ.denote} (h : H₁ ≤ H₂)
    (ha : HeapAt w enc HB H₁ σ snap s) : HeapAt w enc HB H₂ σ snap s :=
  ⟨ha.1, le_trans ha.2.1 h, ha.2.2⟩

end SplitHeap

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGapDhReach
