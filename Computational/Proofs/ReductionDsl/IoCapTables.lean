/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.IoHonest
public import Computational.Proofs.IntermediateSpecs.ReductionDsl.TargetCodecs -- proof-setup: allow-public-import

/-!
# Per-table I/O-cap facts for the headline tables

Width-free certificates for the table-level hypotheses `IoCapHyps O I C W M` of
`CostedReduction.time_le_timeBudget`, at `M = c * (W + 1) ^ 4` for every `W`.

* `SigIoPoly S cf dg`: every base sort's static cap is at most `cf b * (W + 1) ^ dg b`.
  `Ty.ioCoef` and `Ty.ioDeg` lift this to all value types (`Ty.ioCap_le_poly`): lists add one
  degree, products and sums add coefficients.
* `OpsIoPoly`, `IfaceIoPoly`, `CodecIoPoly`: width-free per-table conditions (degree at most `4`,
  coefficient sum at most `c` times the site's step cost). At `c = 682`, `IoHonest.of_poly` turns
  them into `IoHonest O I C` at the canonical cap `ioM W = 682 * (W + 1) ^ 4`.
* `atomicSig_ioCapSound`: `SigIoCapSound (atomicSig ℓ Pt)`.
* `atomicSig_ioPoly`: the atomic profile (`atomicIoCoef`, `atomicIoDeg`); party states have degree
  `3` (`ghostSt`) and `2` (`binSt`), byte slices and `.plain`/`.fin` have degree `1`.
* Per-table instances for the PQXDH handshake tables (`pqAtomicOps`, `pqPrimIface`,
  `pqSigAndDdhIface`, `pqKeyIndCodec`).
-/

public section

namespace ReductionDsl

variable {S : Sig}

/-! ## Generic polynomial certificates -/

/-- Polynomial profile of a signature's static I/O caps: `S.ioCap b W ≤ cf b * (W + 1) ^ dg b`. -/
@[expose] def SigIoPoly (S : Sig) (cf dg : S.Base → ℕ) : Prop :=
  ∀ b W, S.ioCap b W ≤ cf b * (W + 1) ^ dg b

/-- Coefficient of the polynomial bound on `Ty.ioCap` induced by a base profile `cf`. -/
@[expose] def Ty.ioCoef (cf : S.Base → ℕ) : Ty S → ℕ
  | .base b => cf b
  | .unit => 1
  | .bool => 1
  | .nat => 1
  | .opt t => t.ioCoef cf + 1
  | .prod t u => t.ioCoef cf + u.ioCoef cf + 1
  | .sum t u => t.ioCoef cf + u.ioCoef cf + 1
  | .list t => t.ioCoef cf + 1
  | .tbl _ => 0

/-- Degree (in `W + 1`) of the polynomial bound on `Ty.ioCap` induced by a base profile `dg`. -/
@[expose] def Ty.ioDeg (dg : S.Base → ℕ) : Ty S → ℕ
  | .base b => dg b
  | .unit => 0
  | .bool => 0
  | .nat => 1
  | .opt t => t.ioDeg dg
  | .prod t u => max (t.ioDeg dg) (u.ioDeg dg)
  | .sum t u => max (t.ioDeg dg) (u.ioDeg dg)
  | .list t => t.ioDeg dg + 1
  | .tbl _ => 0

variable {cf dg : S.Base → ℕ}

private theorem one_le_pow_succ (W d : ℕ) : 1 ≤ (W + 1) ^ d := Nat.one_le_pow _ _ (by omega)

private theorem pow_le_pow_max_left (W a b : ℕ) : (W + 1) ^ a ≤ (W + 1) ^ max a b :=
  Nat.pow_le_pow_right (by omega) (le_max_left _ _)

private theorem pow_le_pow_max_right (W a b : ℕ) : (W + 1) ^ b ≤ (W + 1) ^ max a b :=
  Nat.pow_le_pow_right (by omega) (le_max_right _ _)

/-- `Ty.ioCap W t ≤ t.ioCoef cf * (W + 1) ^ t.ioDeg dg` for every value type. -/
theorem Ty.ioCap_le_poly (h : SigIoPoly S cf dg) (W : ℕ) :
    ∀ t : Ty S, t.ioCap W ≤ t.ioCoef cf * (W + 1) ^ t.ioDeg dg
  | .base b => h b W
  | .unit => by simp [Ty.ioCap, Ty.ioCoef, Ty.ioDeg]
  | .bool => by simp [Ty.ioCap, Ty.ioCoef, Ty.ioDeg]
  | .nat => by simp only [Ty.ioCap, Ty.ioCoef, Ty.ioDeg, Nat.pow_one]; omega
  | .opt t => by
    have ih := Ty.ioCap_le_poly h W t
    have hp := one_le_pow_succ W (t.ioDeg dg)
    simp only [Ty.ioCap, Ty.ioCoef, Ty.ioDeg]
    rw [Nat.add_mul]; omega
  | .prod t u => by
    have iht := Ty.ioCap_le_poly h W t
    have ihu := Ty.ioCap_le_poly h W u
    have h1 := Nat.mul_le_mul_left (t.ioCoef cf) (pow_le_pow_max_left W (t.ioDeg dg) (u.ioDeg dg))
    have h2 := Nat.mul_le_mul_left (u.ioCoef cf) (pow_le_pow_max_right W (t.ioDeg dg) (u.ioDeg dg))
    have hp := one_le_pow_succ W (max (t.ioDeg dg) (u.ioDeg dg))
    simp only [Ty.ioCap, Ty.ioCoef, Ty.ioDeg]
    rw [Nat.add_mul, Nat.add_mul]; omega
  | .sum t u => by
    have iht := Ty.ioCap_le_poly h W t
    have ihu := Ty.ioCap_le_poly h W u
    have h1 := Nat.mul_le_mul_left (t.ioCoef cf) (pow_le_pow_max_left W (t.ioDeg dg) (u.ioDeg dg))
    have h2 := Nat.mul_le_mul_left (u.ioCoef cf) (pow_le_pow_max_right W (t.ioDeg dg) (u.ioDeg dg))
    have hp := one_le_pow_succ W (max (t.ioDeg dg) (u.ioDeg dg))
    simp only [Ty.ioCap, Ty.ioCoef, Ty.ioDeg]
    rw [Nat.add_mul, Nat.add_mul]
    have := max_le_add_of_nonneg (Nat.zero_le (Ty.ioCap W t)) (Nat.zero_le (Ty.ioCap W u))
    omega
  | .list t => by
    have ih := Ty.ioCap_le_poly h W t
    have hp := one_le_pow_succ W (t.ioDeg dg)
    have h1 := Nat.mul_le_mul_left W ih
    have e : (t.ioCoef cf + 1) * (W + 1) ^ (t.ioDeg dg + 1) =
        W * (t.ioCoef cf * (W + 1) ^ t.ioDeg dg) + t.ioCoef cf * (W + 1) ^ t.ioDeg dg +
          W * (W + 1) ^ t.ioDeg dg + (W + 1) ^ t.ioDeg dg := by ring
    simp only [Ty.ioCap, Ty.ioCoef, Ty.ioDeg]
    rw [e]; omega
  | .tbl _ => by simp [Ty.ioCap]

/-- Degree-`k` form of `Ty.ioCap_le_poly`. -/
theorem Ty.ioCap_le_of_deg (h : SigIoPoly S cf dg) {t : Ty S} {k : ℕ} (hd : t.ioDeg dg ≤ k)
    (W : ℕ) : t.ioCap W ≤ t.ioCoef cf * (W + 1) ^ k :=
  (Ty.ioCap_le_poly h W t).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hd))

private theorem pair_le (h : SigIoPoly S cf dg) {t u : Ty S} {c n : ℕ} (ht : t.ioDeg dg ≤ 4)
    (hu : u.ioDeg dg ≤ 4) (hc : t.ioCoef cf + u.ioCoef cf ≤ c * n) (W : ℕ) :
    t.ioCap W + u.ioCap W ≤ c * (W + 1) ^ 4 * n := by
  have a := Ty.ioCap_le_of_deg h ht W
  have b := Ty.ioCap_le_of_deg h hu W
  have hm := Nat.mul_le_mul_right ((W + 1) ^ 4) hc
  have e1 : (t.ioCoef cf + u.ioCoef cf) * (W + 1) ^ 4 =
      t.ioCoef cf * (W + 1) ^ 4 + u.ioCoef cf * (W + 1) ^ 4 := by ring
  have e2 : c * n * (W + 1) ^ 4 = c * (W + 1) ^ 4 * n := by ring
  omega

/-- Width-free operator-table certificate: degree at most `4` and coefficient sum at most `c` times
the operator's step cost. -/
@[expose] def OpsIoPoly (O : Ops S) (cf dg : S.Base → ℕ) (c : ℕ) : Prop :=
  ∀ o, (O.dom o).ioDeg dg ≤ 4 ∧ (O.cod o).ioDeg dg ≤ 4 ∧
    (O.dom o).ioCoef cf + (O.cod o).ioCoef cf ≤ c * O.cost o

/-- Width-free interface certificate for query tags and samplers (step cost plus `2`). -/
@[expose] def IfaceIoPoly {ι : Type} {T : OracleSpec ι} (I : Iface S T) (cf dg : S.Base → ℕ) (c : ℕ) :
    Prop :=
  (∀ g, (I.dom g).ioDeg dg ≤ 4 ∧ (I.cod g).ioDeg dg ≤ 4 ∧
      (I.dom g).ioCoef cf + (I.cod g).ioCoef cf ≤ c * (I.qCost g + 2)) ∧
    (∀ s, (I.smp.sDom s).ioDeg dg ≤ 4 ∧ (I.smp.sTy s).ioDeg dg ≤ 4 ∧
      (I.smp.sDom s).ioCoef cf + (I.smp.sTy s).ioCoef cf ≤ c * (I.smp.sCost s + 2))

/-- Width-free game-codec certificate: degree at most `4` and coefficient at most `c`. -/
@[expose] def CodecIoPoly {κ : Type} {G : OracleSpec κ} (C : GameCodec S G) (cf dg : S.Base → ℕ) (c : ℕ) :
    Prop :=
  C.Q.ioDeg dg ≤ 4 ∧ C.Q.ioCoef cf ≤ c ∧ C.R.ioDeg dg ≤ 4 ∧ C.R.ioCoef cf ≤ c

theorem OpsIoCapped.of_poly (h : SigIoPoly S cf dg) {O : Ops S} {c : ℕ} (hO : OpsIoPoly O cf dg c)
    (W : ℕ) : OpsIoCapped O W (c * (W + 1) ^ 4) := by
  unfold OpsIoCapped
  exact fun o => pair_le h (hO o).1 (hO o).2.1 (hO o).2.2 W

theorem IfaceIoCapped.of_poly (h : SigIoPoly S cf dg) {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {c : ℕ} (hI : IfaceIoPoly I cf dg c) (W : ℕ) :
    IfaceIoCapped I W (c * (W + 1) ^ 4) := by
  unfold IfaceIoCapped
  exact ⟨fun g => pair_le h (hI.1 g).1 (hI.1 g).2.1 (hI.1 g).2.2 W,
    fun s => pair_le h (hI.2 s).1 (hI.2 s).2.1 (hI.2 s).2.2 W⟩

/-- Width-free certificates at coefficient `682` give `IoHonest O I C` (at the canonical cap
`ioM W = 682 * (W + 1) ^ 4`). -/
theorem IoHonest.of_poly (h : SigIoPoly S cf dg) {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {C : GameCodec S G}
    (hO : OpsIoPoly O cf dg 682) (hI : IfaceIoPoly I cf dg 682) (hC : CodecIoPoly C cf dg 682) :
    IoHonest O I C :=
  IoHonest.of_parts (fun W => OpsIoCapped.of_poly h hO W) (fun W => IfaceIoCapped.of_poly h hI W)
    (fun W => (Ty.ioCap_le_of_deg h hC.1 W).trans (Nat.mul_le_mul_right _ hC.2.1))
    (fun W => (Ty.ioCap_le_of_deg h hC.2.2.1 W).trans (Nat.mul_le_mul_right _ hC.2.2.2))

/-- Max-form coefficient: as `Ty.ioCoef`, except a `.sum` node takes the larger branch (matching
`Ty.ioCap` on sums), so wide alternative branches are not added up. -/
@[expose] def Ty.ioCoefMax (cf : S.Base → ℕ) : Ty S → ℕ
  | .base b => cf b
  | .unit => 1
  | .bool => 1
  | .nat => 1
  | .opt t => t.ioCoefMax cf + 1
  | .prod t u => t.ioCoefMax cf + u.ioCoefMax cf + 1
  | .sum t u => max (t.ioCoefMax cf) (u.ioCoefMax cf) + 1
  | .list t => t.ioCoefMax cf + 1
  | .tbl _ => 0

/-- `Ty.ioCap W t ≤ t.ioCoefMax cf * (W + 1) ^ t.ioDeg dg` for every value type. -/
theorem Ty.ioCap_le_polyMax (h : SigIoPoly S cf dg) (W : ℕ) :
    ∀ t : Ty S, t.ioCap W ≤ t.ioCoefMax cf * (W + 1) ^ t.ioDeg dg
  | .base b => h b W
  | .unit => by simp [Ty.ioCap, Ty.ioCoefMax, Ty.ioDeg]
  | .bool => by simp [Ty.ioCap, Ty.ioCoefMax, Ty.ioDeg]
  | .nat => by simp only [Ty.ioCap, Ty.ioCoefMax, Ty.ioDeg, Nat.pow_one]; omega
  | .opt t => by
    have ih := Ty.ioCap_le_polyMax h W t
    have hp := one_le_pow_succ W (t.ioDeg dg)
    simp only [Ty.ioCap, Ty.ioCoefMax, Ty.ioDeg]
    rw [Nat.add_mul]; omega
  | .prod t u => by
    have iht := Ty.ioCap_le_polyMax h W t
    have ihu := Ty.ioCap_le_polyMax h W u
    have h1 := Nat.mul_le_mul_left (t.ioCoefMax cf)
      (pow_le_pow_max_left W (t.ioDeg dg) (u.ioDeg dg))
    have h2 := Nat.mul_le_mul_left (u.ioCoefMax cf)
      (pow_le_pow_max_right W (t.ioDeg dg) (u.ioDeg dg))
    have hp := one_le_pow_succ W (max (t.ioDeg dg) (u.ioDeg dg))
    simp only [Ty.ioCap, Ty.ioCoefMax, Ty.ioDeg]
    rw [Nat.add_mul, Nat.add_mul]; omega
  | .sum t u => by
    have iht := Ty.ioCap_le_polyMax h W t
    have ihu := Ty.ioCap_le_polyMax h W u
    have h1 := Nat.mul_le_mul_left (t.ioCoefMax cf)
      (pow_le_pow_max_left W (t.ioDeg dg) (u.ioDeg dg))
    have h2 := Nat.mul_le_mul_left (u.ioCoefMax cf)
      (pow_le_pow_max_right W (t.ioDeg dg) (u.ioDeg dg))
    have hp := one_le_pow_succ W (max (t.ioDeg dg) (u.ioDeg dg))
    have hmt := Nat.mul_le_mul_right ((W + 1) ^ max (t.ioDeg dg) (u.ioDeg dg))
      (le_max_left (t.ioCoefMax cf) (u.ioCoefMax cf))
    have hmu := Nat.mul_le_mul_right ((W + 1) ^ max (t.ioDeg dg) (u.ioDeg dg))
      (le_max_right (t.ioCoefMax cf) (u.ioCoefMax cf))
    simp only [Ty.ioCap, Ty.ioCoefMax, Ty.ioDeg]
    rw [Nat.add_mul]
    have := max_le (iht.trans (h1.trans hmt)) (ihu.trans (h2.trans hmu))
    omega
  | .list t => by
    have ih := Ty.ioCap_le_polyMax h W t
    have hp := one_le_pow_succ W (t.ioDeg dg)
    have h1 := Nat.mul_le_mul_left W ih
    have e : (t.ioCoefMax cf + 1) * (W + 1) ^ (t.ioDeg dg + 1) =
        W * (t.ioCoefMax cf * (W + 1) ^ t.ioDeg dg) + t.ioCoefMax cf * (W + 1) ^ t.ioDeg dg +
          W * (W + 1) ^ t.ioDeg dg + (W + 1) ^ t.ioDeg dg := by ring
    simp only [Ty.ioCap, Ty.ioCoefMax, Ty.ioDeg]
    rw [e]; omega
  | .tbl _ => by simp [Ty.ioCap]

/-- Max-form game-codec certificate: degree at most `4` and max-form coefficient at most `c`. -/
@[expose] def CodecIoPolyMax {κ : Type} {G : OracleSpec κ} (C : GameCodec S G)
    (cf dg : S.Base → ℕ) (c : ℕ) : Prop :=
  C.Q.ioDeg dg ≤ 4 ∧ C.Q.ioCoefMax cf ≤ c ∧ C.R.ioDeg dg ≤ 4 ∧ C.R.ioCoefMax cf ≤ c

private theorem ioCap_le_of_degMax (h : SigIoPoly S cf dg) {t : Ty S} {c : ℕ}
    (hd : t.ioDeg dg ≤ 4) (hc : t.ioCoefMax cf ≤ c) (W : ℕ) : t.ioCap W ≤ c * (W + 1) ^ 4 :=
  (Ty.ioCap_le_polyMax h W t).trans
    (Nat.mul_le_mul hc (Nat.pow_le_pow_right (by omega) hd))

/-- `IoHonest.of_poly` with a max-form codec certificate (for codecs whose sum types have wide
alternative branches). -/
theorem IoHonest.of_polyMax (h : SigIoPoly S cf dg) {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {C : GameCodec S G}
    (hO : OpsIoPoly O cf dg 682) (hI : IfaceIoPoly I cf dg 682) (hC : CodecIoPolyMax C cf dg 682) :
    IoHonest O I C :=
  IoHonest.of_parts (fun W => OpsIoCapped.of_poly h hO W) (fun W => IfaceIoCapped.of_poly h hI W)
    (fun W => ioCap_le_of_degMax h hC.1 hC.2.1 W) (fun W => ioCap_le_of_degMax h hC.2.2.1 hC.2.2.2 W)

/-- Monotonicity of the polynomial certificates in the coefficient `c`. -/
theorem OpsIoPoly.mono {O : Ops S} {c c' : ℕ} (h : OpsIoPoly O cf dg c) (hc : c ≤ c') :
    OpsIoPoly O cf dg c' := fun o =>
  ⟨(h o).1, (h o).2.1, (h o).2.2.trans (Nat.mul_le_mul_right _ hc)⟩

theorem OpsIoPoly.sum {O₁ O₂ : Ops S} {c : ℕ} (h₁ : OpsIoPoly O₁ cf dg c)
    (h₂ : OpsIoPoly O₂ cf dg c) : OpsIoPoly (O₁.sum O₂) cf dg c
  | .inl o => h₁ o
  | .inr o => h₂ o

theorem OpsNoTbl.sum {O₁ O₂ : Ops S} (h₁ : OpsNoTbl O₁) (h₂ : OpsNoTbl O₂) :
    OpsNoTbl (O₁.sum O₂)
  | .inl o => h₁ o
  | .inr o => h₂ o

/-- Adds a hypothesis `0 < ↑x` for every local `x : ℕ+`. -/
scoped elab "pnat_pos" : tactic => Lean.Elab.Tactic.liftMetaTactic fun g => do
  let mut g := g
  for d in (← g.getDecl).lctx do
    if d.isImplementationDetail then continue
    if (← Lean.Meta.whnfR (← Lean.instantiateMVars d.type)).isConstOf ``PNat then
      let pf ← Lean.Meta.mkAppM ``PNat.pos #[d.toExpr]
      let ty ← Lean.Meta.inferType pf
      let (_, g') ← (← g.assert `hpos ty pf).intro1P
      g := g'
  return [g]

/-! ## Atomic signature -/

open CryptoVerification CryptoVerification.E2E CryptoGames CryptoGames.LibsignalSession Ratchet LibsignalInst

private theorem foldr_maxR_le {α : Type} (g : α → ℕ) (init W : ℕ) :
    ∀ l : List α, l.foldr (fun a acc => max acc (g a)) init ≤ W → init ≤ W ∧ ∀ a ∈ l, g a ≤ W
  | [], h => ⟨h, by simp⟩
  | a :: l, h => by
    simp only [List.foldr_cons, max_le_iff] at h
    obtain ⟨hi, hl⟩ := foldr_maxR_le g init W l h.1
    refine ⟨hi, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.2
    · exact hl x hx

private theorem sum_map_le_mul {α : Type} (f : α → ℕ) (n : ℕ) :
    ∀ l : List α, (∀ a ∈ l, f a ≤ n) → (l.map f).sum ≤ l.length * n
  | [], _ => by simp
  | a :: l, h => by
    have ih := sum_map_le_mul f n l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha := h a (by simp)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem ghostStIo_le {W : ℕ} (g : GhostState Bytes) (h : ghostStBlocks g ≤ W) :
    ghostStIo g ≤ 64 * (W + 1) ^ 3 := by
  simp only [ghostStBlocks, max_le_iff] at h
  obtain ⟨-, hpq, hrc, hce, hep⟩ := h
  obtain ⟨hrcLen, hrcEl⟩ := foldr_maxR_le _ _ _ _ hrc
  obtain ⟨hceLen, hceEl⟩ := foldr_maxR_le _ _ _ _ hce
  have hchain : ∀ rc ∈ g.session.receiverChains,
      8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum ≤ 8 + W * (W + 2) := by
    intro rc hrc'
    obtain ⟨hmkLen, hmkEl⟩ := foldr_maxR_le _ _ _ _ (hrcEl rc hrc')
    have h1 := sum_map_le_mul (fun mk => (mk.seed.length + 31) / 32 + 2) (W + 2) rc.messageKeys
      (fun mk hmk => by have := hmkEl mk hmk; (try simp only at this ⊢); omega)
    have h2 : rc.messageKeys.length * (W + 2) ≤ W * (W + 2) := Nat.mul_le_mul_right _ hmkLen
    omega
  have hR := sum_map_le_mul _ _ _ hchain
  have hR' : g.session.receiverChains.length * (8 + W * (W + 2)) ≤ W * (8 + W * (W + 2)) :=
    Nat.mul_le_mul_right _ hrcLen
  have hE := sum_map_le_mul (fun e => bits e / 256 + 1) (W + 1) g.chainEpochs
    (fun e he => by have := hceEl e he; (try simp only at this ⊢); omega)
  have hE' : g.chainEpochs.length * (W + 1) ≤ W * (W + 1) := Nat.mul_le_mul_right _ hceLen
  have hbig : 16 + (W + 1) + W * (8 + W * (W + 2)) + W * (W + 1) + (W + 1) ≤
      64 * (W + 1) ^ 3 := by nlinarith [Nat.zero_le (W * W * W), Nat.zero_le (W * W)]
  unfold ghostStIo
  omega

theorem binStIo_le {W : ℕ} (bs : BinState) (h : binStBlocks bs ≤ W) :
    binStIo bs ≤ 8 * (W + 1) ^ 2 := by
  simp only [binStBlocks, max_le_iff] at h
  obtain ⟨-, hb, hch, hep⟩ := h
  obtain ⟨hchLen, hchEl⟩ := foldr_maxR_le _ _ _ _ hch
  have hC := sum_map_le_mul (fun p => 3 + bits p.2 / 256) (W + 3) bs.epochs.chains
    (fun p hp => by have := hchEl p hp; (try simp only at this ⊢); omega)
  have hC' : bs.epochs.chains.length * (W + 3) ≤ W * (W + 3) := Nat.mul_le_mul_right _ hchLen
  have hbig : 4 + (W + 1) + W * (W + 3) + (W + 1) ≤ 8 * (W + 1) ^ 2 := by
    nlinarith [Nat.zero_le (W * W)]
  unfold binStIo
  omega

/-- The atomic signature's static I/O caps are sound. -/
theorem atomicSig_ioCapSound (ℓ : ℕ) (Pt : Type) : SigIoCapSound (atomicSig ℓ Pt) := by
  intro b x W h
  cases b with
  | pbytes w | bytes w =>
    change (x.length + w - 1) / w ≤ W at h
    change (x.length + 31) / 32 + 1 ≤ (w * W + 31) / 32 + 1
    have hw := w.pos
    have hlt := (Nat.div_lt_iff_lt_mul hw).1 (Nat.lt_succ_of_le h)
    have e : W.succ * (w : ℕ) = (w : ℕ) * W + w := by rw [Nat.succ_mul, Nat.mul_comm]
    rw [e] at hlt
    have hlen : x.length ≤ (w : ℕ) * W := by omega
    have := Nat.div_le_div_right (c := 32) (Nat.add_le_add_right hlen 31)
    omega
  | fin n =>
    change max 1 (bits x.val) ≤ W at h
    change bits x.val / 256 + 1 ≤ W / 256 + 1
    have := le_of_max_le_right h
    omega
  | plain =>
    change ℓ / 32 + 1 ≤ W at h
    change ℓ / 32 + 1 ≤ W + 1
    omega
  | ghostSt => exact ghostStIo_le x h
  | binSt => exact binStIo_le x h
  | _ => exact le_rfl

/-- Coefficient profile of `AtomicSort.ioCap`. -/
@[expose] def atomicIoCoef : AtomicSort → ℕ
  | .pbytes w | .bytes w => ((w : ℕ) + 31) / 32 + 2
  | .bv512 | .pk | .idKey => 2
  | .ghostSt => 64
  | .binSt => 8
  | _ => 1

/-- Degree profile of `AtomicSort.ioCap`. -/
@[expose] def atomicIoDeg : AtomicSort → ℕ
  | .pbytes _ | .bytes _ | .plain | .fin _ => 1
  | .ghostSt => 3
  | .binSt => 2
  | _ => 0

theorem atomicSig_ioPoly (ℓ : ℕ) (Pt : Type) :
    SigIoPoly (atomicSig ℓ Pt) atomicIoCoef atomicIoDeg := by
  intro b W
  cases b with
  | pbytes w | bytes w =>
    change (w * W + 31) / 32 + 1 ≤ (((w : ℕ) + 31) / 32 + 2) * (W + 1) ^ 1
    have hq : (w : ℕ) ≤ 32 * (((w : ℕ) + 31) / 32) := by omega
    have h1 := Nat.mul_le_mul_right W hq
    have e1 : 32 * (((w : ℕ) + 31) / 32) * W = 32 * ((((w : ℕ) + 31) / 32) * W) := by ring
    have e2 : (((w : ℕ) + 31) / 32 + 2) * (W + 1) ^ 1 =
        (((w : ℕ) + 31) / 32) * W + ((w : ℕ) + 31) / 32 + 2 * W + 2 := by ring
    rw [e2]; omega
  | plain => change W + 1 ≤ 1 * (W + 1) ^ 1; simp
  | fin n => change W / 256 + 1 ≤ 1 * (W + 1) ^ 1; simp; omega
  | ghostSt => exact le_rfl
  | binSt => exact le_rfl
  | _ => simp [AtomicSort.ioCap, atomicIoCoef, atomicIoDeg]

/-! ## Atomic pure operators -/

theorem atomicPureOps_ioPoly (ℓ : ℕ) (Pt : Type) :
    OpsIoPoly (atomicPureOps ℓ Pt) atomicIoCoef atomicIoDeg 682 := by
  intro o
  cases o <;>
    simp only [AtomicPureOp.cost, Ty.ioCoef, Ty.ioDeg, atomicIoCoef, atomicIoDeg, PNat.add_coe,
      PNat.val_ofNat] <;>
    pnat_pos <;> omega

theorem atomicPureOps_noTbl (ℓ : ℕ) (Pt : Type) : OpsNoTbl (atomicPureOps ℓ Pt) := by
  intro o
  cases o <;> exact ⟨rfl, rfl⟩

/-- No query tag or sampler of `I` takes or returns a value containing a `.tbl` node (so
`Ty.ioCap .tbl = 0` never undercharges an interface site). -/
@[expose] def IfaceNoTbl {ι : Type} {T : OracleSpec ι} (I : Iface S T) : Prop :=
  (∀ g, (I.dom g).HasNoTbl = true ∧ (I.cod g).HasNoTbl = true) ∧
    ∀ s, (I.smp.sDom s).HasNoTbl = true ∧ (I.smp.sTy s).HasNoTbl = true

/-- The codec's query and response types contain no `.tbl` node. -/
@[expose] def CodecNoTbl {κ : Type} {G : OracleSpec κ} (C : GameCodec S G) : Prop :=
  C.Q.HasNoTbl = true ∧ C.R.HasNoTbl = true

/-! ## Coin-only samplers -/

theorem atomicBaseSamplers_ioPoly (ℓ : ℕ) (Pt : Type) (s : (atomicBaseSamplers ℓ Pt).Samp) :
    ((atomicBaseSamplers ℓ Pt).sDom s).ioDeg atomicIoDeg ≤ 4 ∧
      ((atomicBaseSamplers ℓ Pt).sTy s).ioDeg atomicIoDeg ≤ 4 ∧
      ((atomicBaseSamplers ℓ Pt).sDom s).ioCoef atomicIoCoef +
          ((atomicBaseSamplers ℓ Pt).sTy s).ioCoef atomicIoCoef ≤
        682 * ((atomicBaseSamplers ℓ Pt).sCost s + 2) := by
  rcases s with _ | _ | b <;> try cases b
  all_goals simp [Ty.ioCoef, Ty.ioDeg, atomicIoCoef, atomicIoDeg, AtomicBaseUnif.sort] <;> omega

/-! ## PQXDH handshake tables -/

theorem pqPrimIface_ioPoly : IfaceIoPoly pqPrimIface atomicIoCoef atomicIoDeg 682 := by
  refine ⟨fun g => ?_, fun s => ?_⟩
  · cases g <;> simp only [Ty.ioCoef, Ty.ioDeg, atomicIoCoef, atomicIoDeg, PTag.qCost,
      PNat.val_ofNat] <;> pnat_pos <;> omega
  · exact atomicBaseSamplers_ioPoly 0 Empty s

theorem pqSigAndDdhIface_ioPoly : IfaceIoPoly pqSigAndDdhIface atomicIoCoef atomicIoDeg 682 := by
  refine ⟨fun g => ?_, fun s => atomicBaseSamplers_ioPoly 0 Empty s⟩
  rcases g with g | g | ⟨⟩
  · cases g <;> simp only [Ty.ioCoef, Ty.ioDeg, atomicIoCoef, atomicIoDeg, PTag.qCost,
      PNat.val_ofNat] <;> pnat_pos <;> omega
  all_goals (simp only [Ty.ioCoef, Ty.ioDeg, atomicIoCoef, atomicIoDeg, PNat.val_ofNat]; pnat_pos; omega)

theorem pqKeyIndCodec_ioPoly (S : SignalPqxdh.Setup) :
    CodecIoPoly (pqKeyIndCodec S) atomicIoCoef atomicIoDeg 682 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Ty.ioCoef, Ty.ioDeg, atomicIoCoef, atomicIoDeg]

theorem pqPrimIface_noTbl : IfaceNoTbl pqPrimIface := by
  refine ⟨fun g => ?_, fun s => ?_⟩
  · cases g <;> exact ⟨rfl, rfl⟩
  · rcases s with _ | _ | _ <;> exact ⟨rfl, rfl⟩

theorem pqSigAndDdhIface_noTbl : IfaceNoTbl pqSigAndDdhIface := by
  refine ⟨fun g => ?_, fun s => ?_⟩
  · rcases g with g | _ | ⟨⟩
    · cases g <;> exact ⟨rfl, rfl⟩
    all_goals exact ⟨rfl, rfl⟩
  · rcases s with _ | _ | _ <;> exact ⟨rfl, rfl⟩

theorem pqKeyIndCodec_noTbl (S : SignalPqxdh.Setup) : CodecNoTbl (pqKeyIndCodec S) := ⟨rfl, rfl⟩

/-- Honest-time table hypothesis for `pqAtomicOps`/`pqPrimIface`/`pqKeyIndCodec`. -/
theorem pqPrim_ioHonest (S : SignalPqxdh.Setup) :
    IoHonest pqAtomicOps pqPrimIface (pqKeyIndCodec S) :=
  IoHonest.of_poly (atomicSig_ioPoly 0 Empty) (atomicPureOps_ioPoly 0 Empty) pqPrimIface_ioPoly
    (pqKeyIndCodec_ioPoly S)

/-- Honest-time table hypothesis for `pqAtomicOps`/`pqSigAndDdhIface`/`pqKeyIndCodec`. -/
theorem pqSigAndDdh_ioHonest (S : SignalPqxdh.Setup) :
    IoHonest pqAtomicOps pqSigAndDdhIface (pqKeyIndCodec S) :=
  IoHonest.of_poly (atomicSig_ioPoly 0 Empty) (atomicPureOps_ioPoly 0 Empty)
    pqSigAndDdhIface_ioPoly (pqKeyIndCodec_ioPoly S)

theorem pqAtomicSig_ioCapSound : SigIoCapSound pqAtomicSig := atomicSig_ioCapSound 0 Empty

theorem pqAtomicOps_noTbl : OpsNoTbl pqAtomicOps := atomicPureOps_noTbl 0 Empty

end ReductionDsl
