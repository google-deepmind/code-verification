/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd  -- proof-setup: allow-public-import

/-!
# Normalizer-Generic `KeyInd` Phase / `descBits` Budget (`PqMFTightKeyIndT`)

Untrusted, proofs only. A copy of the `PqMFTightKeyInd` `canonSigDdh` 1-stage budget that is
generic in the sig / gdh answer normalizer `N` (e.g. the truncating `canonKi` normalizer). `N` is
abstracted by `KiTNormBounds N dN dL dW dO`: additive per-query deltas over the identity on
`compNodes`, `pqTightCompLen`, `compLitW`, `compOpW pqOpW1954`, with `compSamps` / `compQueries`
preserved.

The constants are bumped relative to `PqMFTightKeyInd` (the `KeyInd` envelope) so that
`dN ≤ 108`, `dL ≤ 1100`, `dW ≤ 64`, `dO ≤ 16 * 1954` fit for both
`sigKeyInd1KeyKindAtomicProgH` and `fgKeyInd1KeyGapDhKindAtomicProgH`:
* per-phase `compReq ≤ 365000` with `dstMax ≤ 680000`;
* total `compLen ≤ 900000`;
* total `opW ≤ 10 ^ 7`.

The budget still yields `descBits ≤ 2 ^ 27 ∧ 256 * descBits ≤ 2 ^ 35`, uniformly for
`64 ≤ w ≤ 192`. That covers regime A (`w = 64`) and regime B (`w = 192`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMFTightKeyIndT

open OracleSpec
open _root_.MainSecurity (BitCodec Fits)
open _root_.ReductionDsl (Ty Comp GameCodec CostedReduction pqAtomicSig pqAtomicOps
  pqSigAndDdhIface)
open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes compLitW)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (compOpW)
open Computational.Proofs.WordRAM.Compile.CompCompile (compLen compReq)
open Computational.Proofs.WordRAM.Compile.PqSampR (pqSampR)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampC reSampR)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (PqIfaceAnsBridge)
open Computational.Proofs.WordRAM.Native.PqQuerySer (PqIfaceQuerySer)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (compSamps compQueries)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatReSamp)
open Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd (KStats compKSB NatPhaseOK pqTightCompLen
  pqOpW1954 compKS_bounds_of_ksb compLen_pqECNatReSamp_le compReq_pqECNatReSamp_le_nodes
  compNodes_reSampC pqTightCompLen_reSampC compSamps_reSampC compQueries_reSampC compLitW_reSampC
  compOpW_reSampC compLitW_le_two_size_nodes compileRedB_pqECNat_descBits_le)

/-- Abstract per-query cost deltas of a sig / gdh answer normalizer
`N : Comp … pqSigAndDdhIface Γ t → Comp … pqAuthSigAndDdhIface Γ t`. -/
structure KiTNormBounds
    (N : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig},
      Comp pqAtomicOps pqSigAndDdhIface Γ t → Comp pqAtomicOps pqAuthSigAndDdhIface Γ t)
    (dN dL dW dO : Nat) : Prop where
  bounds : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqSigAndDdhIface Γ t),
    compNodes (N c) ≤ compNodes c + dN * compQueries c ∧
      pqTightCompLen (N c) ≤ pqTightCompLen c + dL * compQueries c ∧
      compSamps (N c) ≤ compSamps c ∧
      compQueries (N c) ≤ compQueries c ∧
      compLitW (N c) ≤ compLitW c + dW * compQueries c ∧
      compOpW pqOpW1954 (N c) ≤ compOpW pqOpW1954 c + dO * compQueries c

/-- Monotonicity of `KiTNormBounds` in the deltas. -/
theorem KiTNormBounds.mono
    {N : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig},
      Comp pqAtomicOps pqSigAndDdhIface Γ t → Comp pqAtomicOps pqAuthSigAndDdhIface Γ t}
    {dN dL dW dO dN' dL' dW' dO' : Nat} (h : KiTNormBounds N dN dL dW dO)
    (hN : dN ≤ dN') (hL : dL ≤ dL') (hW : dW ≤ dW') (hO : dO ≤ dO') :
    KiTNormBounds N dN' dL' dW' dO' := by
  refine ⟨fun c => ?_⟩
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.bounds c
  have m1 := Nat.mul_le_mul_right (compQueries c) hN
  have m2 := Nat.mul_le_mul_right (compQueries c) hL
  have m3 := Nat.mul_le_mul_right (compQueries c) hW
  have m4 := Nat.mul_le_mul_right (compQueries c) hO
  exact ⟨by omega, by omega, b3, b4, by omega, by omega⟩

section Phase

variable {ιW : Type} {Wspec : OracleSpec ιW}
  [BitCodec Wspec.Domain] [BitCodec (Σ q : Wspec.Domain, Wspec.Range q)]
  {B : PqIfaceAnsBridge pqAuthSigAndDdhIface Wspec}

/-- Per-phase stats for `reSampC f (N c)` from a `KStats` certificate on `c`. -/
theorem kiT_phase_all
    {N : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig},
      Comp pqAtomicOps pqSigAndDdhIface Γ t → Comp pqAtomicOps pqAuthSigAndDdhIface Γ t}
    {dN dL dW dO : Nat} (hN : KiTNormBounds N dN dL dW dO)
    {w cap : Nat} (hw : 64 ≤ w) (f : SampFn pqAuthSigAndDdhIface)
    (hI : (reSampI pqAuthSigAndDdhIface f).smp = pqSampR w (by omega))
    (Sr : PqIfaceQuerySer B w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqSigAndDdhIface Γ t) {K : KStats} (hc : compKSB K c = true) :
    let cm := reSampC f (N c)
    let EC := pqECNatReSamp w (by omega) f hI Sr cap
    compLen (pqEMF w) EC cm ≤ K.len + (dL + 420) * K.qrys ∧
      compReq (pqEMF w) EC cm ≤ 7 * (K.nodes + dN * K.qrys) ∧
      compLitW cm ≤ 2 * c.size + 2 * K.nodes + dW * K.qrys ∧
      compOpW pqOpW1954 cm ≤ K.opW + dO * K.qrys ∧
      compSamps cm ≤ K.samps ∧
      compQueries cm ≤ K.qrys := by
  intro cm EC
  obtain ⟨hNo, hL, hS, hQ, hO⟩ := compKS_bounds_of_ksb hc
  obtain ⟨cN, cL, cS, cQ, cW, cO⟩ := hN.bounds c
  have hl := compLen_pqECNatReSamp_le (cap := cap) hw f hI Sr cm
  have hr := compReq_pqECNatReSamp_le_nodes (cap := cap) hw f hI Sr cm
  have hlit := compLitW_le_two_size_nodes c
  have rN := compNodes_reSampC f (N c)
  have rL := pqTightCompLen_reSampC f (N c)
  have rS := compSamps_reSampC f (N c)
  have rQ := compQueries_reSampC f (N c)
  have rW := compLitW_reSampC f (N c)
  have rO := compOpW_reSampC pqOpW1954 f (N c)
  have hO' : compOpW pqOpW1954 c ≤ K.opW := hO
  have mN := Nat.mul_le_mul_left dN hQ
  have mL := Nat.mul_le_mul_left dL hQ
  have mW := Nat.mul_le_mul_left dW hQ
  have mO := Nat.mul_le_mul_left dO hQ
  have mQ : 420 * compQueries (N c) ≤ 420 * K.qrys :=
    Nat.mul_le_mul_left 420 (le_trans cQ hQ)
  dsimp only [cm, EC] at hl hr rN rL rS rQ rW rO ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.add_mul]; omega
  · omega
  · omega
  · omega
  · omega
  · omega

end Phase

/-! ## Bumped arithmetic closers -/

theorem add_req_le_20T {d r M : Nat} (hd : d ≤ 680000) (hr : r ≤ M) (hM : M ≤ 365000) :
    d + r ≤ 2 ^ 20 := by omega

theorem add_len_le_20T {cP l S : Nat} (hcP : cP ≤ 12000) (hl : l ≤ S) (hS : S ≤ 905000) :
    cP + l ≤ 2 ^ 20 := by omega

theorem sum3_leT {a1 a2 a3 b1 b2 b3 B : Nat}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (hB : b1 + b2 + b3 ≤ B) :
    a1 + a2 + a3 ≤ B := by omega

theorem lit3_leT {w1 w2 w3 s1 s2 s3 sz n1 n2 n3 a1 a2 a3 : Nat}
    (h1 : w1 ≤ 2 * s1 + 2 * n1 + a1) (h2 : w2 ≤ 2 * s2 + 2 * n2 + a2)
    (h3 : w3 ≤ 2 * s3 + 2 * n3 + a3)
    (hszEq : s1 + s2 + s3 = sz) (hsz : sz ≤ 18500000) (hn : n1 + n2 + n3 ≤ 25000)
    (ha : a1 + a2 + a3 ≤ 64 * 280) :
    w1 + w2 + w3 ≤ 2 * 18500000 + 2 * 25000 + 64 * 280 := by omega

/-- Bumped 1-stage closer: `L ≤ 900000`, `Op ≤ 10 ^ 7`, literal slack `+ 64 * 280`. Covers both
the `17563648` (`PqMFTightKeyInd`) and the `18500000` (`PqCanonSimHoles`) size envelopes. -/
theorem close_1stage_35T {d cP W L Lit Op Smp Qry : Nat}
    (hcP : cP ≤ 12000) (hW : W ≤ 1000000) (hL : L ≤ 900000)
    (hLit : Lit ≤ 2 * 18500000 + 2 * 25000 + 64 * 280) (hOp : Op ≤ 10000000)
    (hSmp : Smp ≤ 85) (hQry : Qry ≤ 280)
    (hd : d ≤ 3 * (12 + 44 + (cP + 1) * 88) + W + L * 88 + Lit + Op +
      Smp * (47 * 386) + Qry * (5 * 386)) :
    d ≤ 2 ^ 27 ∧ 256 * d ≤ 2 ^ 35 := by omega

/-- Phase-wise application of a normalizer `N` to a sig / gdh reduction (state type unchanged). The
`canonKi` reduction `canonKiAuthSigDdhR W (pqSigDdhToAuthR R0)` is intended to unfold to
`kiTMapRed (fun c => canonKiAuthSigDdhC W (pqSigDdhToAuthC c)) R0`. -/
@[expose] def kiTMapRed {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig}
    (N : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig},
      Comp pqAtomicOps pqSigAndDdhIface Γ t → Comp pqAtomicOps pqAuthSigAndDdhIface Γ t)
    (R0 : CostedReduction pqAtomicOps pqSigAndDdhIface G Cd rIn aIn aOut out) :
    CostedReduction pqAtomicOps pqAuthSigAndDdhIface G Cd rIn aIn aOut out where
  σ := R0.σ
  init := N R0.init
  handle := N R0.handle
  finish := N R0.finish

/-- Generic 1-stage `descBits` closer for `reSampR f (kiTMapRed N R0)`, under the
bumped `KeyInd` envelope. -/
theorem kiT_descBits_keyInd_35 {ιW κ : Type} {Wspec : OracleSpec ιW}
    [BitCodec Wspec.Domain] [BitCodec (Σ q : Wspec.Domain, Wspec.Range q)]
    {B : PqIfaceAnsBridge pqAuthSigAndDdhIface Wspec}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    {N : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig},
      Comp pqAtomicOps pqSigAndDdhIface Γ t → Comp pqAtomicOps pqAuthSigAndDdhIface Γ t}
    {dN dL dW dO : Nat} (hN : KiTNormBounds N dN dL dW dO)
    (B_mult : Nat) {w cap cP WpcI WpcS WpcF dstMax : Nat}
    (hw : 64 ≤ w) (hw192 : w ≤ 192) (hcap : Fits w cap)
    (hcP : cP ≤ 12000) (hWpc : WpcI + WpcS + WpcF ≤ 1000000) (hdst : dstMax ≤ 680000)
    (f : SampFn pqAuthSigAndDdhIface)
    (hI : (reSampI pqAuthSigAndDdhIface f).smp = pqSampR w (by omega))
    (Sr : PqIfaceQuerySer B w)
    (R0 : CostedReduction pqAtomicOps pqSigAndDdhIface G Cd rIn aIn aOut out)
    (rc : RedCode) (ks : List Nat)
    (hpcI : NatPhaseOK (2 ^ 20) cP WpcI dstMax rc.init)
    (hpcS : NatPhaseOK (2 ^ 20) cP WpcS dstMax rc.step)
    (hpcF : NatPhaseOK (2 ^ 20) cP WpcF dstMax rc.fin)
    {K1 K2 K3 : KStats}
    (hk1 : compKSB K1 R0.init = true)
    (hk2 : compKSB K2 R0.handle = true)
    (hk3 : compKSB K3 R0.finish = true)
    (hSz : R0.size ≤ 18500000)
    (hReq1 : 7 * (K1.nodes + dN * K1.qrys) ≤ 365000)
    (hReq2 : 7 * (K2.nodes + dN * K2.qrys) ≤ 365000)
    (hReq3 : 7 * (K3.nodes + dN * K3.qrys) ≤ 365000)
    (hLenTot : (K1.len + (dL + 420) * K1.qrys) + (K2.len + (dL + 420) * K2.qrys) +
      (K3.len + (dL + 420) * K3.qrys) ≤ 900000)
    (hNodTot : K1.nodes + K2.nodes + K3.nodes ≤ 25000)
    (hLitTot : dW * K1.qrys + dW * K2.qrys + dW * K3.qrys ≤ 64 * 280)
    (hOpTot : (K1.opW + dO * K1.qrys) + (K2.opW + dO * K2.qrys) +
      (K3.opW + dO * K3.qrys) ≤ 10000000)
    (hSmpTot : K1.samps + K2.samps + K3.samps ≤ 85)
    (hQryTot : K1.qrys + K2.qrys + K3.qrys ≤ 280) :
    let EC := pqECNatReSamp w (by omega) f hI Sr cap
    let R := reSampR f (kiTMapRed @N R0)
    (withKindFuels (compileRedB B_mult w (pqEMF w) EC R rc) ks).descBits ≤ 2 ^ 27 ∧
      256 * (withKindFuels (compileRedB B_mult w (pqEMF w) EC R rc) ks).descBits ≤ 2 ^ 35 := by
  intro EC R
  obtain ⟨l1, r1, w1, o1, s1, q1⟩ := kiT_phase_all (cap := cap) hN hw f hI Sr R0.init hk1
  obtain ⟨l2, r2, w2, o2, s2, q2⟩ := kiT_phase_all (cap := cap) hN hw f hI Sr R0.handle hk2
  obtain ⟨l3, r3, w3, o3, s3, q3⟩ := kiT_phase_all (cap := cap) hN hw f hI Sr R0.finish hk3
  have hlSum : compLen (pqEMF w) EC R.init + compLen (pqEMF w) EC R.handle +
      compLen (pqEMF w) EC R.finish ≤ 900000 := sum3_leT l1 l2 l3 hLenTot
  have h12 : compLen (pqEMF w) EC R.init + compLen (pqEMF w) EC R.handle ≤
      compLen (pqEMF w) EC R.init + compLen (pqEMF w) EC R.handle +
        compLen (pqEMF w) EC R.finish := Nat.le_add_right _ _
  have hMain := compileRedB_pqECNat_descBits_le B_mult hw hw192 hcap hcP f hI Sr R rc ks
    hpcI hpcS hpcF
    (add_req_le_20T hdst r1 hReq1)
    (add_req_le_20T hdst r2 hReq2)
    (add_req_le_20T hdst r3 hReq3)
    (add_len_le_20T hcP (le_trans (Nat.le_add_right _ _) (le_trans h12 hlSum)) (by decide))
    (add_len_le_20T hcP (le_trans (Nat.le_add_left _ _) (le_trans h12 hlSum)) (by decide))
    (add_len_le_20T hcP (le_trans (Nat.le_add_left _ _) hlSum) (by decide))
  exact close_1stage_35T hcP hWpc hlSum
    (lit3_leT w1 w2 w3 rfl hSz hNodTot hLitTot)
    (sum3_leT o1 o2 o3 hOpTot) (sum3_leT s1 s2 s3 hSmpTot) (sum3_leT q1 q2 q3 hQryTot) hMain

/-! ## Concrete `KStats` witnesses (sig / gdh `KeyInd` programs), `dN ≤ 108`, `dL ≤ 1100`,
`dW ≤ 64`, `dO ≤ 16 * 1954` (measured `27 / 602 / 0 / 7816`) -/

section Witness

/-- `sigKeyInd1KeyKindAtomicProgH` envelope: `K1 = ⟨200,2500,5,0,20000⟩`,
`K2 = ⟨22500,440000,60,270,1040000⟩`, `K3 = ⟨50,500,0,0,5000⟩`. -/
theorem kiT_sig_envelope_ok {dN dL dW dO : Nat} (hdN : dN ≤ 108) (hdL : dL ≤ 1100) (hdW : dW ≤ 64)
    (hdO : dO ≤ 31264) :
    7 * (200 + dN * 0) ≤ 365000 ∧ 7 * (22500 + dN * 270) ≤ 365000 ∧ 7 * (50 + dN * 0) ≤ 365000 ∧
      (2500 + (dL + 420) * 0) + (440000 + (dL + 420) * 270) + (500 + (dL + 420) * 0) ≤ 900000 ∧
      200 + 22500 + 50 ≤ 25000 ∧
      dW * 0 + dW * 270 + dW * 0 ≤ 64 * 280 ∧
      (20000 + dO * 0) + (1040000 + dO * 270) + (5000 + dO * 0) ≤ 10000000 ∧
      5 + 60 + 0 ≤ 85 ∧ 0 + 270 + 0 ≤ 280 := by
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega⟩

/-- `fgKeyInd1KeyGapDhKindAtomicProgH` envelope: `K1 = ⟨1900,10000,25,0,80000⟩`,
`K2 = ⟨22500,440000,60,270,1040000⟩`, `K3 = ⟨450,13000,0,10,35000⟩`. -/
theorem kiT_gdh_envelope_ok {dN dL dW dO : Nat} (hdN : dN ≤ 108) (hdL : dL ≤ 1100) (hdW : dW ≤ 64)
    (hdO : dO ≤ 31264) :
    7 * (1900 + dN * 0) ≤ 365000 ∧ 7 * (22500 + dN * 270) ≤ 365000 ∧
      7 * (450 + dN * 10) ≤ 365000 ∧
      (10000 + (dL + 420) * 0) + (440000 + (dL + 420) * 270) + (13000 + (dL + 420) * 10) ≤
        900000 ∧
      1900 + 22500 + 450 ≤ 25000 ∧
      dW * 0 + dW * 270 + dW * 10 ≤ 64 * 280 ∧
      (80000 + dO * 0) + (1040000 + dO * 270) + (35000 + dO * 10) ≤ 10000000 ∧
      25 + 60 + 0 ≤ 85 ∧ 0 + 270 + 10 ≤ 280 := by
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega⟩

end Witness

/-- Regime A / B word-width side conditions of the generic closer: `w = 64` and `w = 192` both
satisfy `64 ≤ w ≤ 192`. -/
theorem kiT_regime_widths : (64 ≤ 64 ∧ 64 ≤ 192) ∧ (64 ≤ 192 ∧ 192 ≤ 192) := by decide

end Computational.Proofs.WordRAM.Compile.PqMFTightKeyIndT
