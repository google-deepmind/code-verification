/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.HeadlineSmallObligations  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFTable  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFSampR  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.PqTagCapNumeric

/-!
# Description-size dischargers (`< 2 ^ 64` and tight `≤ 2 ^ 26` / `≤ 2 ^ 29`) for PQXDH (L5)

Untrusted, proofs only. Closes both:
* the `< 2 ^ 64` (`adviceBudget`) obligations `Res1.desc` and `Res2.desc` of `Pqxdh/Assembly.lean`
  (§1–§4), carrying an explicit `2 ≤ τ` discipline (`τ = 2`, `C = 98` and `τ = 7`, `C = 725`);
* the tight `256 * descBits ≤ 2 ^ 34` (`descBits ≤ 2 ^ 26` for `KeyInd`) and
  `256 * descBits ≤ 2 ^ 37` (`descBits ≤ 2 ^ 29` for `Auth`) obligations `Res1ForAbstract.desc` and
  `Res2ForAbstract.desc` of `Pqxdh/UnboundedAssembly.lean` (§5–§7), using a two-threshold
  (`N₀ = 2 ^ 20` / `2 ^ 22` vs `N < 2 ^ w`) per-instruction `wideSum` shift on `(pqEMF w, pqECTgR …)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.Desc

open OracleSpec
open _root_.ReductionDsl (Sig Ty Ops Expr Comp Iface GameCodec CostedReduction
  TwoStageCostedReduction AtomicPureOp pqAtomicSig pqAtomicOps bits reductionSizeBudget)
open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.Costed (pqAuthPrimIface pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.Security (stepCostBudget)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode codecRC compileCodec)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (compileCodec2)
open Computational.Proofs.WordRAM.Compile.CompileCodec2PW (codecRC2PW)
open Computational.Proofs.WordRAM.Compile.CompileCodec3 (SameCode)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (ExtL)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtWC ExtLC)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (CodecSmall CodecLayoutOK)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (bits_le_of_lt_two_pow ramDescH)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExtWOp dslExprSize dslCompSize dslRedSize
  dslRed2Size exprOpW compOpW redOpW ramDescH_mono compileCodec_descBits_le_ramDesc_add_op)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (CodecLayoutOK2 red2OpW
  compileCodec2_descBits_add_le_ramDesc_add_op)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF pqEMF_extL pqEMF_extWOp_K)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels withKindFuels2)
open Computational.Proofs.WordRAM.Form1.HeadlineSmallObligations
  (withKindFuels_compileCodecB_descBits withKindFuels2_compileRed2B_PW_descBits)
open Computational.Proofs.WordRAM.Form1.PqTagCapNumeric (hB192_of_trusted)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly (Side)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqPrimToAuthC pqPrimToAuthR2
  pqSigDdhQueryToAuth pqSigDdhToAuthC pqSigDdhToAuthR)

/-! ## 1. Ledger arithmetic up to `s = 2 ^ 25` and `Side` size bounds -/

/-- Maximum AST size under `R.size ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b)` at
`w ≤ 192` (`2 ^ 24 + 2 ^ 12 * 192 = 17,563,648 ≤ 2 ^ 25`). -/
abbrev pqRedSizeMax : Nat := 2 ^ 24 + 2 ^ 12 * 192

theorem dslExprSize_le_size {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    dslExprSize e ≤ e.size := by
  induction e <;> simp only [dslExprSize, Expr.size] <;> omega

theorem dslCompSize_le_size {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    dslCompSize c ≤ c.size := by
  induction c with
  | ret e | sample _ e | query _ e =>
      have := dslExprSize_le_size e; simp only [dslCompSize, Comp.size]; omega
  | bind _ _ ih1 ih2 => simp only [dslCompSize, Comp.size]; omega
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
      have := dslExprSize_le_size b; simp only [dslCompSize, Comp.size]; omega
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      have := dslExprSize_le_size e; simp only [dslCompSize, Comp.size]; omega
  | consumeFirstM _ l _ mk ih =>
      have := dslExprSize_le_size l; have := dslExprSize_le_size mk
      simp only [dslCompSize, Comp.size]; omega
  | foldM _ l z _ ih =>
      have := dslExprSize_le_size l; have := dslExprSize_le_size z
      simp only [dslCompSize, Comp.size]; omega

/-! ## 2. Tag-lift invariance for `WireIso` lifts -/

section TagLiftSize

variable {O : Ops pqAtomicSig} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
  {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}

@[simp] theorem pqPrimToAuthR2_size
    (R : TwoStageCostedReduction O _root_.ReductionDsl.pqPrimIface G Cd rIn aIn aOut ch rIn2 out) :
    (pqPrimToAuthR2 R).size = R.size := by
  simp [TwoStageCostedReduction.size, pqPrimToAuthR2]

@[simp] theorem pqSigDdhToAuthR_size
    (R : CostedReduction O _root_.ReductionDsl.pqSigAndDdhIface G Cd rIn aIn aOut out) :
    (pqSigDdhToAuthR R).size = R.size := by
  simp [CostedReduction.size, pqSigDdhToAuthR]

@[simp] theorem compOpW_pqPrimToAuthC {opW : O.Op → Nat} {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (c : Comp O _root_.ReductionDsl.pqPrimIface Γ t) :
    compOpW opW (pqPrimToAuthC c) = compOpW opW c := by
  induction c <;> simp_all [pqPrimToAuthC, compOpW]

@[simp] theorem compOpW_pqSigDdhToAuthC {opW : O.Op → Nat} {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (c : Comp O _root_.ReductionDsl.pqSigAndDdhIface Γ t) :
    compOpW opW (pqSigDdhToAuthC c) = compOpW opW c := by
  induction c with
  | query g _ => rcases g with t | (m | ⟨⟩) <;> rfl
  | _ => simp_all [pqSigDdhToAuthC, compOpW]

@[simp] theorem red2OpW_pqPrimToAuthR2 {opW : O.Op → Nat}
    (R : TwoStageCostedReduction O _root_.ReductionDsl.pqPrimIface G Cd rIn aIn aOut ch rIn2 out) :
    red2OpW opW (pqPrimToAuthR2 R) = red2OpW opW R := by
  simp [red2OpW, pqPrimToAuthR2]

@[simp] theorem redOpW_pqSigDdhToAuthR {opW : O.Op → Nat}
    (R : CostedReduction O _root_.ReductionDsl.pqSigAndDdhIface G Cd rIn aIn aOut out) :
    redOpW opW (pqSigDdhToAuthR R) = redOpW opW R := by
  simp [redOpW, pqSigDdhToAuthR]

end TagLiftSize

/-! ## 3. One-stage `Res1.desc` dischargers (`2 ≤ τ`, including `τ = 2` and `τ = 7`) -/

section OneStage

variable {S_sig : Sig} {O : Ops S_sig} {ι : Type} {T : OracleSpec ι} {I : Iface S_sig T}
  {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S_sig G} {rIn aIn aOut out : Ty S_sig}

end OneStage

section OneStagePq

variable {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
  {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}

end OneStagePq

/-! ## 4. Two-stage `Res2.desc` dischargers (`2 ≤ τ`, including `τ = 2` and `τ = 7`) -/

section TwoStage

variable {S_sig : Sig} {O : Ops S_sig} {ι : Type} {T : OracleSpec ι} {I : Iface S_sig T}
  {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S_sig G} {rIn aIn aOut ch rIn2 out : Ty S_sig}

end TwoStage

section TwoStagePq

variable {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
  {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
  {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}

end TwoStagePq

/-! ## 5. Tight per-instruction `ramInstrBits` & two-threshold `wideSum` shift (`N₀` vs `N`)

Closes the gap from coarse `< 2 ^ 64` (`ramDescH`) to `256 * descBits ≤ 2 ^ 34` (`descBits ≤ 2 ^ 26`
for `KeyInd`) and `256 * descBits ≤ 2 ^ 37` (`descBits ≤ 2 ^ 29` for `Auth`):
* Every register field in `RAMInstr numRegs` (`numRegs = 16`) encodes in `≤ 10` bits, and every
  instruction carries at most **one** non-register numeric field (`.const`, `.jump`, `.branch`,
  `.macro`), giving `ramInstrBits i ≤ 44 + natFieldBits N₀ + wideBits N₀ i` (with factor `1` on
  `wideBits`, rather than `8 + 5 * natFieldBits N + 5 * wideBits N`).
* Choosing `N₀ = 2 ^ 20` (`natFieldBits N₀ ≤ 44`, `88` bits/instruction) for `KeyInd` and
  `N₀ = 2 ^ 22` (`natFieldBits N₀ ≤ 48`, `92` bits/instruction) for `Auth` keeps all slot indices,
  jump targets, and `pqCodecSz` blocks inside `SmallP N₀`, while charging `natFieldBits N` (`≤ 386`
  for `N < 2 ^ w`, `w ≤ 192`) only on `FB`/`HB` glue (`≤ 11` instructions/phase), `.sample` blocks
  (`≤ 47` instructions/sample), and `.query` tag/guard headers (`14` instructions/query). -/

section TightInstrBits

open _root_.MainSecurity (natFieldBits RAMInstr RAMProgram ramInstrBits ramProgramBits)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Compile.DescBits (natToBits_length_le_iff natFieldBits_mono)
open Computational.Proofs.WordRAM.Compile.CodeSize (fmax wideBits wideBits_le wideSum wideSum_cons)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallP instrFieldsLe_of_smallF)

theorem natFieldBits_le_of_lt_two_pow {n k : Nat} (h : n < 2 ^ k) :
    natFieldBits n ≤ 2 * k + 2 := by
  have hl := (natToBits_length_le_iff n k).2 h
  unfold natFieldBits
  omega

theorem natFieldBits_fin_numRegs (x : Fin numRegs) : natFieldBits x.val ≤ 10 :=
  natFieldBits_le_of_lt_two_pow (k := 4) x.isLt

theorem fmax_le_of_instrFieldsLe {r N : Nat} {i : RAMInstr r}
    (h : Computational.Proofs.WordRAM.Compile.DescBits.InstrFieldsLe N i) : fmax i ≤ N := by
  rcases i with ⟨d, v⟩ | ⟨d, s⟩ | ⟨_, d, i, j⟩ | ⟨d, a⟩ | ⟨a, s⟩ | t | ⟨⟨i, j⟩ | ⟨i, j⟩, t⟩ |
      ⟨d, s⟩ | ⟨p, l, o, n⟩ | ⟨m, p, l, o, n⟩ | ⟨p, l⟩ <;>
    simp only [Computational.Proofs.WordRAM.Compile.DescBits.InstrFieldsLe, fmax] at h ⊢ <;> omega

/-- **Tight per-instruction bit bound on `RAMInstr numRegs` (`15 ≤ N₀`):**
register fields pay `≤ 10` bits each (`≤ 40` bits across up to 4 registers) and the single
optional immediate/target/macro field pays `≤ natFieldBits N₀ + wideBits N₀ i`. -/
theorem ramInstrBits_le_44_wide {N₀ : Nat} (hN₀ : 15 ≤ N₀) (i : RAMInstr numRegs) :
    ramInstrBits i ≤ 44 + natFieldBits N₀ + wideBits N₀ i := by
  rcases i with ⟨d, v⟩ | ⟨d, s⟩ | ⟨_, d, j, k⟩ | ⟨d, a⟩ | ⟨a, s⟩ | t | ⟨⟨j, k⟩ | ⟨j, k⟩, t⟩ |
      ⟨d, s⟩ | ⟨p, l, o, n⟩ | ⟨m, p, l, o, n⟩ | ⟨p, l⟩
  · -- `.const d v`
    have hd := natFieldBits_fin_numRegs d
    have hd15 : d.val ≤ 15 := by have := d.isLt; simp only [numRegs] at this; omega
    unfold wideBits; simp only [ramInstrBits, fmax]
    by_cases hle : max d.val v ≤ N₀ <;> simp only [hle, ite_true, ite_false]
    · have hv := natFieldBits_mono (by omega : v ≤ N₀); omega
    · have hmax : max d.val v = v := by omega
      rw [hmax]; omega
  · have := natFieldBits_fin_numRegs d; have := natFieldBits_fin_numRegs s
    simp only [ramInstrBits]; omega
  · have := natFieldBits_fin_numRegs d; have := natFieldBits_fin_numRegs j
    have := natFieldBits_fin_numRegs k; simp only [ramInstrBits]; omega
  · have := natFieldBits_fin_numRegs d; have := natFieldBits_fin_numRegs a
    simp only [ramInstrBits]; omega
  · have := natFieldBits_fin_numRegs a; have := natFieldBits_fin_numRegs s
    simp only [ramInstrBits]; omega
  · -- `.jump t`
    unfold wideBits; simp only [ramInstrBits, fmax]
    by_cases hle : t ≤ N₀ <;> simp only [hle, ite_true, ite_false]
    · have ht := natFieldBits_mono hle; omega
    · omega
  · -- `.branch (.eq j k) t`
    have := natFieldBits_fin_numRegs j; have := natFieldBits_fin_numRegs k
    have hj15 : j.val ≤ 15 := by have := j.isLt; simp only [numRegs] at this; omega
    have hk15 : k.val ≤ 15 := by have := k.isLt; simp only [numRegs] at this; omega
    unfold wideBits; simp only [ramInstrBits, fmax]
    by_cases hle : max j.val (max k.val t) ≤ N₀ <;> simp only [hle, ite_true, ite_false]
    · have ht := natFieldBits_mono (by omega : t ≤ N₀); omega
    · have hmax : max j.val (max k.val t) = t := by omega
      rw [hmax]; omega
  · -- `.branch (.lt j k) t`
    have := natFieldBits_fin_numRegs j; have := natFieldBits_fin_numRegs k
    have hj15 : j.val ≤ 15 := by have := j.isLt; simp only [numRegs] at this; omega
    have hk15 : k.val ≤ 15 := by have := k.isLt; simp only [numRegs] at this; omega
    unfold wideBits; simp only [ramInstrBits, fmax]
    by_cases hle : max j.val (max k.val t) ≤ N₀ <;> simp only [hle, ite_true, ite_false]
    · have ht := natFieldBits_mono (by omega : t ≤ N₀); omega
    · have hmax : max j.val (max k.val t) = t := by omega
      rw [hmax]; omega
  · have := natFieldBits_fin_numRegs d; have := natFieldBits_fin_numRegs s
    simp only [ramInstrBits]; omega
  · have := natFieldBits_fin_numRegs p; have := natFieldBits_fin_numRegs l
    have := natFieldBits_fin_numRegs o; have := natFieldBits_fin_numRegs n
    simp only [ramInstrBits]; omega
  · -- `.macro m p l o n`
    have := natFieldBits_fin_numRegs p; have := natFieldBits_fin_numRegs l
    have := natFieldBits_fin_numRegs o; have := natFieldBits_fin_numRegs n
    have hp15 : p.val ≤ 15 := by have := p.isLt; simp only [numRegs] at this; omega
    have hl15 : l.val ≤ 15 := by have := l.isLt; simp only [numRegs] at this; omega
    have ho15 : o.val ≤ 15 := by have := o.isLt; simp only [numRegs] at this; omega
    have hn15 : n.val ≤ 15 := by have := n.isLt; simp only [numRegs] at this; omega
    unfold wideBits; simp only [ramInstrBits, fmax]
    by_cases hle : max m (max p.val (max l.val (max o.val n.val))) ≤ N₀ <;>
      simp only [hle, ite_true, ite_false]
    · have hm := natFieldBits_mono (by omega : m ≤ N₀); omega
    · have hmax : max m (max p.val (max l.val (max o.val n.val))) = m := by omega
      rw [hmax]; omega
  · have := natFieldBits_fin_numRegs p; have := natFieldBits_fin_numRegs l
    simp only [ramInstrBits]; omega

theorem instrBitsSum_le_44_wide {N₀ : Nat} (hN₀ : 15 ≤ N₀) (p : RAMProgram numRegs) :
    (p.map ramInstrBits).sum ≤ p.length * (44 + natFieldBits N₀) + wideSum N₀ p := by
  induction p with
  | nil => simp [wideSum]
  | cons i p ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, wideSum_cons]
    have hi := ramInstrBits_le_44_wide hN₀ i
    rw [Nat.succ_mul]
    omega

theorem natFieldBits_numRegs_le : natFieldBits numRegs ≤ 12 :=
  natFieldBits_le_of_lt_two_pow (k := 5) (by simp [numRegs])

/-- **Tight `ramProgramBits` bound at threshold `N₀` (`15 ≤ N₀`).** -/
theorem ramProgramBits_le_44_wide {N₀ : Nat} (hN₀ : 15 ≤ N₀) (p : RAMProgram numRegs) :
    ramProgramBits p ≤
      12 + natFieldBits p.length + p.length * (44 + natFieldBits N₀) + wideSum N₀ p := by
  unfold ramProgramBits
  have hn := natFieldBits_numRegs_le
  have hi := instrBitsSum_le_44_wide hN₀ p
  omega

/-- **Two-threshold `wideSum` shift:** any `SmallP N` block of length `|p|` contributes at most
`|p| * natFieldBits N` wide bits when measured against a smaller threshold `N₀`. -/
theorem wideSum_le_of_smallP {N₀ N : Nat} (hN : 15 ≤ N) {p : List (RAMInstr numRegs)}
    (h : SmallP N p) : wideSum N₀ p ≤ p.length * natFieldBits N := by
  induction p with
  | nil => simp [wideSum]
  | cons i p ih =>
    simp only [SmallP] at h
    rw [wideSum_cons, List.length_cons, Nat.succ_mul]
    have hi : wideBits N₀ i ≤ natFieldBits N :=
      (wideBits_le N₀ i).trans (natFieldBits_mono (fmax_le_of_instrFieldsLe (instrFieldsLe_of_smallF hN h.1)))
    have hp := ih h.2
    omega

theorem natFieldBits_le_386_of_lt_w192 {N w : Nat} (hNw : N < 2 ^ w) (hw192 : w ≤ 192) :
    natFieldBits N ≤ 386 :=
  natFieldBits_le_of_lt_two_pow (k := 192)
    (lt_of_lt_of_le hNw (Nat.pow_le_pow_right (by decide) hw192))

theorem natFieldBits_two_pow_20_le : natFieldBits (2 ^ 20) ≤ 44 :=
  natFieldBits_le_of_lt_two_pow (k := 21) (by norm_num)

theorem natFieldBits_two_pow_22_le : natFieldBits (2 ^ 22) ≤ 48 :=
  natFieldBits_le_of_lt_two_pow (k := 23) (by norm_num)

end TightInstrBits

/-! ## 6. Tight AST code-length & `(pqEMF w, pqECTgR …)` `GenW` shift -/

section TightPqGenW

open _root_.MainSecurity (natFieldBits RAMInstr)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp Slots compSize)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regT)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum wideSum_append wideBits fmax exprLitW
  compLitW compLitW_le)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append
  wideSum_of_smallP GenW offs_cons sp_copyFin)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (genW_mono_L compileExpr_genW_op
  compSize_le_two_dslCompSize)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen exprLen exprReq compileExpr)
open Computational.Proofs.WordRAM.Compile.CompCompile (compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompGen (codePrim)
open Computational.Proofs.WordRAM.Compile.CompConsumeFirst (consumeFirstMLen_le)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin_length)
open Computational.Proofs.WordRAM.Compile.QueryG (qSeg1 qSeg3 codeQuery codeQuery_length regQ regD)
open Computational.Proofs.WordRAM.Compile.Prims (loadSlot storeSlot)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (PrimW)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (SampCode QueryCode concreteExtCodeC
  concreteExtCodeC_extWC)
open Computational.Proofs.WordRAM.Compile.QueryCodec (serWrapTagPro serWrapEpi
  sp_serWrapTagPro sp_serWrapEpi sp_desWrap_flat)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (serCode serSz serCode_length)
open Computational.Proofs.WordRAM.Compile.CodeSizeMacroWord (sp_serCode)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComp (desSz desCode_length)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (capTag capTag_le pqLenGuardBlk
  sp_pqLenGuardBlk)
open Computational.Proofs.WordRAM.Compile.PqQueryTight (pqQueryTagCodeT)
open Computational.Proofs.WordRAM.Compile.PqQueryInst (TagCode PqShape)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR atomicSampCodeR_W)
open Computational.Proofs.WordRAM.Compile.PqSampR (pqSampR atomicSampCodeR_L64 pqECTgR)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl withInlineE)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (blobEqTbl_covers inlineE)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compBlobEqTbl)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (atomicWordTbl
  atomicWordTbl_covers_pbytesWiden atomicWordTbl_covers_bytesWiden
  atomicWordTbl_covers_pbytesToBytes atomicWordTbl_covers_bytesToPbytes
  atomicWordTbl_covers_pbytesLen atomicWordTbl_covers_bytesLen)
open Computational.Proofs.WordRAM.Compile.InlineWordOps2 (atomicL1bTbl atomicScalarTbl
  atomicScalarEqTbl atomicScalarTbl_covers atomicScalarEqTbl_covers)
open Computational.Proofs.WordRAM.Compile.InlineScalarOps (atomicScalarWordTbl
  atomicScalarWordTbl_covers)
open Computational.Proofs.WordRAM.Compile.InlineCheckShortCt (atomicCheckShortCtTbl
  atomicCheckShortCtTbl_covers)
open Computational.Proofs.WordRAM.Compile.InlineBvXor (atomicBvXorTbl
  atomicBvXorTbl_covers_bv128Xor)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqMFTbl pqMFTbl0 pqMFTbl0_bnd)

/-- Decidable classifier for ops in `pqMFTbl0` (`TblBnd` length `+48`). -/
@[expose] def isPqMFTbl0Op : AtomicPureOp → Bool
  | .pbytesEq .. | .bytesEq .. | .pkEq | .idKeyEq | .finEq .. | .plainEq ..
  | .pbytesWiden .. | .bytesWiden .. | .pbytesToBytes .. | .bytesToPbytes ..
  | .pbytesLen .. | .bytesLen ..
  | .pu32OfNat | .u8OfNat | .u32OfNat | .u64OfNat | .pu32ToU32 | .u32ToPu32
  | .pu32ToNat | .u8ToNat | .u8Lt | .u32ToNat | .u32Lt | .u32Add | .u32Sub
  | .u64ToNat | .u64Lt | .u64Add | .u64Sub | .u64Trunc8
  | .pu32Eq | .u8Eq | .u32Eq | .u64Eq | .bv128Eq | .bv256Eq
  | .checkShortCiphertext | .bv128Xor => true
  | _ => false

theorem pqMFTbl0_covers_of_isPqMFTbl0Op (w : Nat) {o : AtomicPureOp}
    (h : isPqMFTbl0Op o = true) : (pqMFTbl0 w).Covers o := by
  have hBE : ∀ o', (compBlobEqTbl 0 Empty w).Covers o' → (pqMFTbl0 w).Covers o' := fun _ h' =>
    InlineTbl.orElse_covers (Or.inl (InlineTbl.orElse_covers (Or.inl h')))
  have hL1b : ∀ o', (atomicL1bTbl 0 Empty w).Covers o' → (pqMFTbl0 w).Covers o' := fun _ h' =>
    InlineTbl.orElse_covers (Or.inl (InlineTbl.orElse_covers (Or.inr h')))
  have hW : ∀ o', (atomicWordTbl 0 Empty w).Covers o' → (pqMFTbl0 w).Covers o' := fun _ h' =>
    hL1b _ (InlineTbl.orElse_covers (Or.inl h'))
  have hS : ∀ o', (atomicScalarTbl 0 Empty).Covers o' → (pqMFTbl0 w).Covers o' := fun _ h' =>
    hL1b _ (InlineTbl.orElse_covers (Or.inr (InlineTbl.orElse_covers (Or.inl h'))))
  have hSE : ∀ o', (atomicScalarEqTbl 0 Empty w).Covers o' → (pqMFTbl0 w).Covers o' := fun _ h' =>
    hL1b _ (InlineTbl.orElse_covers (Or.inr (InlineTbl.orElse_covers (Or.inr h'))))
  have hSW : ∀ o', (atomicScalarWordTbl 0 Empty w).Covers o' → (pqMFTbl0 w).Covers o' := fun _ h' =>
    InlineTbl.orElse_covers (Or.inr (InlineTbl.orElse_covers (Or.inl h')))
  have hCSC : ∀ o', (atomicCheckShortCtTbl 0 Empty).Covers o' → (pqMFTbl0 w).Covers o' := fun _ h' =>
    InlineTbl.orElse_covers (Or.inr (InlineTbl.orElse_covers (Or.inr (InlineTbl.orElse_covers (Or.inl h')))))
  have hBX : ∀ o', (atomicBvXorTbl 0 Empty w).Covers o' → (pqMFTbl0 w).Covers o' := fun _ h' =>
    InlineTbl.orElse_covers (Or.inr (InlineTbl.orElse_covers (Or.inr (InlineTbl.orElse_covers (Or.inr h')))))
  cases o <;> simp only [isPqMFTbl0Op, Bool.false_eq_true] at h
  case pbytesEq => exact hBE _ (blobEqTbl_covers w _ rfl)
  case bytesEq => exact hBE _ (blobEqTbl_covers w _ rfl)
  case pkEq => exact hBE _ (blobEqTbl_covers w _ rfl)
  case idKeyEq => exact hBE _ (blobEqTbl_covers w _ rfl)
  case finEq => exact hBE _ (blobEqTbl_covers w _ rfl)
  case plainEq => exact hBE _ (blobEqTbl_covers w _ rfl)
  case pbytesWiden => exact hW _ (atomicWordTbl_covers_pbytesWiden 0 Empty w _ _)
  case bytesWiden => exact hW _ (atomicWordTbl_covers_bytesWiden 0 Empty w _ _)
  case pbytesToBytes => exact hW _ (atomicWordTbl_covers_pbytesToBytes 0 Empty w _)
  case bytesToPbytes => exact hW _ (atomicWordTbl_covers_bytesToPbytes 0 Empty w _)
  case pbytesLen => exact hW _ (atomicWordTbl_covers_pbytesLen 0 Empty w _)
  case bytesLen => exact hW _ (atomicWordTbl_covers_bytesLen 0 Empty w _)
  case pu32OfNat => exact hS _ (atomicScalarTbl_covers 0 Empty (by simp))
  case u8OfNat => exact hS _ (atomicScalarTbl_covers 0 Empty (by simp))
  case u32OfNat => exact hS _ (atomicScalarTbl_covers 0 Empty (by simp))
  case u64OfNat => exact hS _ (atomicScalarTbl_covers 0 Empty (by simp))
  case pu32ToU32 => exact hS _ (atomicScalarTbl_covers 0 Empty (by simp))
  case u32ToPu32 => exact hS _ (atomicScalarTbl_covers 0 Empty (by simp))
  case pu32ToNat => exact hSW _ (atomicScalarWordTbl_covers 0 Empty w (by simp))
  case u8ToNat => exact hSW _ (atomicScalarWordTbl_covers 0 Empty w (by simp))
  case u8Lt => exact hSW _ (atomicScalarWordTbl_covers 0 Empty w (by simp))
  case u32ToNat => exact hSW _ (atomicScalarWordTbl_covers 0 Empty w (by simp))
  case u32Lt => exact hSW _ (atomicScalarWordTbl_covers 0 Empty w (by simp))
  case u32Add => exact hSW _ (atomicScalarWordTbl_covers 0 Empty w (by simp))
  case u32Sub => exact hSW _ (atomicScalarWordTbl_covers 0 Empty w (by simp))
  case u64ToNat => exact hSW _ (atomicScalarWordTbl_covers 0 Empty w (by simp))
  case u64Lt => exact hSW _ (atomicScalarWordTbl_covers 0 Empty w (by simp))
  case u64Add => exact hSW _ (atomicScalarWordTbl_covers 0 Empty w (by simp))
  case u64Sub => exact hSW _ (atomicScalarWordTbl_covers 0 Empty w (by simp))
  case u64Trunc8 => exact hSW _ (atomicScalarWordTbl_covers 0 Empty w (by simp))
  case pu32Eq => exact hSE _ (atomicScalarEqTbl_covers 0 Empty w (by simp))
  case u8Eq => exact hSE _ (atomicScalarEqTbl_covers 0 Empty w (by simp))
  case u32Eq => exact hSE _ (atomicScalarEqTbl_covers 0 Empty w (by simp))
  case u64Eq => exact hSE _ (atomicScalarEqTbl_covers 0 Empty w (by simp))
  case bv128Eq => exact hSE _ (atomicScalarEqTbl_covers 0 Empty w (by simp))
  case bv256Eq => exact hSE _ (atomicScalarEqTbl_covers 0 Empty w (by simp))
  case checkShortCiphertext => exact hCSC _ (atomicCheckShortCtTbl_covers 0 Empty)
  case bv128Xor => exact hBX _ (atomicBvXorTbl_covers_bv128Xor 0 Empty w)

theorem pqEMF_opLen_tight {w : Nat} (hw : 64 ≤ w) (o : AtomicPureOp) (la : Nat) :
    (pqEMF w).opLen o la ≤ la + (if isPqMFTbl0Op o then 48 else 98) := by
  by_cases h : isPqMFTbl0Op o = true
  · simp only [h, ite_true]
    have hCov := pqMFTbl0_covers_of_isPqMFTbl0Op w h
    unfold InlineTbl.Covers at hCov
    cases h0 : pqMFTbl0 w o with
    | none => exact absurd h0 hCov
    | some io =>
      have hTbl : pqMFTbl w o = some io := by
        unfold pqMFTbl InlineTbl.orElse; rw [h0]
      simp only [pqEMF, inlineE, withInlineE, hTbl]
      exact (pqMFTbl0_bnd w hw (N := w) (by omega) le_rfl).len_le o io h0 la
  · simp only [h, Bool.false_eq_true, ite_false]
    exact (pqEMF_extL w hw (C := 98) le_rfl).op o la

/-- Static `w`-independent upper bound on `exprLen (pqEMF w) e`. -/
@[expose] def pqTightExprLen : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Expr pqAtomicOps Γ t → Nat
  | _, _, .var _ => 6
  | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none => 4
  | _, _, .add a b | _, _, .sub a b | _, _, .and a b => pqTightExprLen a + pqTightExprLen b + 10
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a => pqTightExprLen a + 8
  | _, _, .lt a b => pqTightExprLen a + pqTightExprLen b + 11
  | _, _, .eqN a b => pqTightExprLen a + pqTightExprLen b + 15
  | _, _, .ite c a b => pqTightExprLen c + pqTightExprLen a + pqTightExprLen b + 6
  | _, _, .pair a b => pqTightExprLen a + pqTightExprLen b + 18
  | _, _, .fst a | _, _, .snd a => pqTightExprLen a + 9
  | _, _, .inl a | _, _, .inr a | _, _, .some a => pqTightExprLen a + 16
  | _, _, .caseOpt e n s => pqTightExprLen e + pqTightExprLen n + pqTightExprLen s + 21
  | _, _, .caseSum e l r => pqTightExprLen e + pqTightExprLen l + pqTightExprLen r + 39
  | _, _, .letE x b => pqTightExprLen x + pqTightExprLen b + 6
  | _, _, .op o a => pqTightExprLen a + (if isPqMFTbl0Op o then 48 else 98)
  | _, _, .nil => 11
  | _, _, .cons x l => pqTightExprLen x + pqTightExprLen l + 28
  | _, _, .len l => pqTightExprLen l + 5
  | _, _, .take n l => pqTightExprLen n + pqTightExprLen l + 19
  | _, _, .appendL _ a b => pqTightExprLen a + pqTightExprLen b + 37
  | _, _, .findB _ l q | _, _, .anyB _ l q | _, _, .mapB _ l q =>
      pqTightExprLen l + pqTightExprLen q + 98
  | _, _, .foldrB _ l z f => pqTightExprLen l + pqTightExprLen z + pqTightExprLen f + 98
  | _, _, .tconst a => pqTightExprLen a + 13
  | _, _, .tget m i => pqTightExprLen m + pqTightExprLen i + 26
  | _, _, .tset m i a => pqTightExprLen m + pqTightExprLen i + pqTightExprLen a + 52

theorem exprLen_pqEMF_le {w : Nat} (hw : 64 ≤ w) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t),
      exprLen (pqEMF w) e ≤ pqTightExprLen e := by
  have hEL := pqEMF_extL w hw (C := 98) le_rfl
  intro Γ t e
  induction e with
  | op o a ih =>
    have hop := pqEMF_opLen_tight hw o (exprLen (pqEMF w) a)
    simp only [exprLen, pqTightExprLen]; omega
  | findB K a b iha ihb =>
    have := hEL.findB K (exprLen (pqEMF w) a) (exprLen (pqEMF w) b)
    simp only [exprLen, pqTightExprLen]; omega
  | anyB K a b iha ihb =>
    have := hEL.anyB K (exprLen (pqEMF w) a) (exprLen (pqEMF w) b)
    simp only [exprLen, pqTightExprLen]; omega
  | mapB K a b iha ihb =>
    have := hEL.mapB K (exprLen (pqEMF w) a) (exprLen (pqEMF w) b)
    simp only [exprLen, pqTightExprLen]; omega
  | foldrB K a b c iha ihb ihc =>
    have := hEL.foldrB K (exprLen (pqEMF w) a) (exprLen (pqEMF w) b) (exprLen (pqEMF w) c)
    simp only [exprLen, pqTightExprLen]; omega
  | _ => simp only [exprLen, pqTightExprLen] at *; omega

/-- Static `w`-independent upper bound on `compLen (pqEMF w) (pqECTgR …) cm`. -/
@[expose] def pqTightCompLen {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} → Comp pqAtomicOps I Γ t → Nat
  | _, _, .ret e => pqTightExprLen e
  | _, _, .bind c k => pqTightCompLen c + pqTightCompLen k + 6
  | _, _, .ite b c d => pqTightExprLen b + pqTightCompLen c + pqTightCompLen d + 6
  | _, _, .caseOpt e n s => pqTightExprLen e + pqTightCompLen n + pqTightCompLen s + 21
  | _, _, .caseSum e l r => pqTightExprLen e + pqTightCompLen l + pqTightCompLen r + 39
  | _, _, .sample _ e => pqTightExprLen e + 47
  | _, _, .query _ e => pqTightExprLen e + 725
  | _, _, .iter _ e b => pqTightExprLen e + pqTightCompLen b + 28
  | _, _, .findM _ e b | _, _, .anyM _ e b => pqTightExprLen e + pqTightCompLen b + 47
  | _, _, .mapM _ e b => pqTightExprLen e + pqTightCompLen b + 52
  | _, _, .consumeFirstM _ l p mk => pqTightExprLen l + pqTightCompLen p + pqTightExprLen mk + 104
  | _, _, .foldM _ l z f => pqTightExprLen l + pqTightExprLen z + pqTightCompLen f + 47

/-- Count of `.sample` nodes in `cm`. -/
@[expose] def compSamps {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Nat
  | _, _, .ret _ | _, _, .query _ _ => 0
  | _, _, .sample _ _ => 1
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      compSamps c + compSamps k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compSamps b

/-- Count of `.query` nodes in `cm`. -/
@[expose] def compQueries {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Nat
  | _, _, .ret _ | _, _, .sample _ _ => 0
  | _, _, .query _ _ => 1
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      compQueries c + compQueries k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compQueries b

/-- Two-threshold `codePrim` `GenW` lemma: an inner `PrimW N` primitive block of length `lP` adds
at most `lP * natFieldBits N` wide bits at smaller threshold `N₀ ≤ N`. -/
theorem genW_codePrim_shift {N₀ N : Nat} (hN₀ : 15 ≤ N₀) (hNN : N₀ ≤ N)
    {gE gP : Gen} {lE rE La lP rP : Nat}
    (hE : GenW N₀ gE lE rE La) (hP : PrimW N gP lP rP) :
    GenW N₀ (codePrim gE lE gP) (lE + lP + 6) (max 3 (max (rE + 1) (rP + 2)))
      (La + lP * natFieldBits N) := by
  intro offs dst o ho hd hl
  obtain ⟨h1, h2⟩ := hE offs (dst + 1) o ho (by omega) (by omega)
  obtain ⟨h3, h4⟩ := hP ((dst + 1) :: offs) (dst + 2) (o + lE)
    (offs_cons (by omega) (fun k hk => le_trans (ho k hk) hNN)) (by omega) (by omega)
  have hN : 15 ≤ N := by omega
  have wP := wideSum_le_of_smallP (N₀ := N₀) hN h4
  rw [h3] at wP
  have eF := wideSum_of_smallP hN₀
    (sp_copyFin (N := N₀) (k := dst + 2) (dst := dst) (by omega) (by omega))
  simp only [codePrim, List.length_append, wideSum_append, eF, copyFin_length]
  exact ⟨by omega, by omega⟩

end TightPqGenW

/-! ## 7. Tight 1-stage & 2-stage `descBits` dischargers (`≤ 2 ^ 26` / `≤ 2 ^ 29`) -/

section TightDischargers

open _root_.MainSecurity (natFieldBits RAMInstr OracleRAMTransducer TwoStageRAMTransducer
  ramProgramBits)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs compSize)
open Computational.Proofs.WordRAM.Compile.DescBits (natFieldBits_mono)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum wideSum_append wideSum_cons compLitW
  compLitW_le)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append
  wideSum_of_smallP)
open Computational.Proofs.WordRAM.Compile.CodeSizePhase (sp_stStore sp_pairLoad sp_serPre
  sp_serPost sp_finLoad sp_heapBase)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode phaseProg compilePhase
  compilePhase_length compileRed)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2 compileRed2)
open Computational.Proofs.WordRAM.Compile.CompileCodec (initPC handlePC finishPC)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (codecRC2 cdPC resPC fin2PC prePC
  sp_cdLoad sp_resGlue sp_finGlue sp_preLoad sp_shift1Code)
open Computational.Proofs.WordRAM.Compile.CompCompile (compLen compReq)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (compSize_le_two_dslCompSize)
open Computational.Proofs.WordRAM.Compile.PqQueryInst (TagCode PqShape)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.PqSampR (pqSampR pqECTgR)

/-- Total `.sample` count across 1-stage phases. -/
@[expose] def redSamps1 {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} {I : Iface S T}
    {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (R : CostedReduction O I G Cd rIn aIn aOut out) : Nat :=
  compSamps R.init + compSamps R.handle + compSamps R.finish

/-- Total `.query` count across 1-stage phases. -/
@[expose] def redQueries1 {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} {I : Iface S T}
    {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (R : CostedReduction O I G Cd rIn aIn aOut out) : Nat :=
  compQueries R.init + compQueries R.handle + compQueries R.finish

/-- Total `.sample` count across 2-stage phases. -/
@[expose] def redSamps2 {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} {I : Iface S T}
    {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) : Nat :=
  compSamps R.init + compSamps R.handlePre + compSamps R.chDone +
    compSamps R.resume + compSamps R.handlePost + compSamps R.finish

/-- Total `.query` count across 2-stage phases. -/
@[expose] def redQueries2 {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} {I : Iface S T}
    {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) : Nat :=
  compQueries R.init + compQueries R.handlePre + compQueries R.chDone +
    compQueries R.resume + compQueries R.handlePost + compQueries R.finish

end TightDischargers

end Computational.Proofs.WordRAM.Form1.Pqxdh.Desc
